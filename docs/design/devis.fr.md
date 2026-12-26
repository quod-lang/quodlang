# Le devis : les règles, avant le code

*Note du 26 décembre 2026. Règles validées, moteur écrit et prouvé le même jour : [examples/quote](../../examples/quote/). Les taux et les seuils sont inventés pour la démonstration.*

Un devis professionnel : des lignes, des remises, la TVA, le port. Le moteur calcule tout et dit pourquoi ; la page web affiche et ne calcule rien.

Tous les montants sont des nombres entiers de centimes, hors taxes sauf mention contraire. « Arrondi » veut dire au centime le plus proche, et le demi-centime monte.

## Les règles

### 1. Les lignes

Une ligne a une quantité (de 1 à 10 000), un prix unitaire (de 0 à 10 000 €) et un taux de TVA : 20 %, 10 % ou 5,5 %. Un devis a au plus 100 lignes. Une ligne hors de ces bornes est refusée, et le moteur dit laquelle.

*Ajouté en écrivant le moteur :* un devis dont le sous-total dépasse dix millions d'euros est refusé, pour que les calculs tiennent dans les entiers de C# et de Rust. Un code promo mal formé (pourcentage hors de 0 à 100, montant ou minimum négatif) est refusé aussi.

### 2. Les paliers de quantité

| Unités | Remise sur ces unités |
|---|---|
| de la 1re à la 9e | 0 % |
| de la 10e à la 49e | 5 % |
| de la 50e à la 99e | 10 % |
| à partir de la 100e | 15 % |

**Chaque palier ne porte que sur ses propres unités**, comme les tranches de l'impôt. Le montant de la ligne est arrondi une seule fois, à la fin.

*Pourquoi ce choix.* Si la remise du palier portait sur toute la ligne, à 10 € pièce, 49 unités coûteraient 465,50 € et 50 unités 450,00 € : en commander plus coûterait moins. Par tranches, on obtient 470,00 € puis 479,00 €.

La somme des lignes ainsi calculées est le **sous-total**.

### 3. La remise du client

Standard 0 %, fidèle 3 %, partenaire 8 %. Elle porte sur le sous-total, et elle est arrondie.

### 4. Le code promo

Un seul par devis. Il a un minimum de commande, un dernier jour de validité, et il donne soit un pourcentage, soit un montant fixe.

- Il porte sur ce qui reste après la remise du client.
- Le minimum se compare au sous-total. L'atteindre exactement suffit.
- Le dernier jour est inclus.
- Un montant fixe ne dépasse jamais ce qui reste à payer.
- Un code expiré, ou dont le minimum n'est pas atteint, ne bloque pas le devis : il est ignoré, et le moteur dit pourquoi. Si les deux sont vrais, il répond « expiré ».

### 5. Le plafond

La remise du client et le code promo ne dépassent pas, ensemble, **20 % du sous-total**, arrondi au centime inférieur. Au-delà, c'est le code promo qui est réduit. Les paliers de quantité ne comptent pas dans ce plafond : ils font partie du prix.

### 6. La répartition de la remise

La TVA n'a pas le même taux sur chaque ligne : il faut donc dire quelle part de la remise revient à chacune. Elle est partagée en proportion des montants, et **la somme des parts est exactement la remise**, au centime près.

*Comment.* On calcule la part due par les premières lignes jusqu'à celle-ci, arrondie au centime inférieur, et on retire celle des lignes d'avant. Aucun centime ne se perd ni ne s'invente. En contrepartie, deux lignes identiques peuvent différer d'un centime.

### 7. Le port

15 €, offert à partir de 300 € de marchandises, remises déduites. 300 € exactement suffisent. Un devis sans ligne n'a pas de port. Le port est taxé à 20 %.

### 8. La TVA et le total

La TVA est calculée **par taux**, sur la somme des lignes de ce taux, et arrondie une fois par taux. L'arrondir ligne par ligne donnerait un autre total.

Total à payer = marchandises remisées + port + TVA.

## Un exemple complet

Un client partenaire, avec un code de 15 % valable dès 200 € et dont c'est le dernier jour.

| Ligne | Quantité | Prix unitaire | TVA | Montant | Part de remise | Net |
|---|---|---|---|---|---|---|
| A | 60 | 2,50 € | 20 % | 142,25 € | 28,44 € | 113,81 € |
| B | 12 | 19,90 € | 5,5 % | 235,82 € | 47,17 € | 188,65 € |
| C | 1 | 49,99 € | 20 % | 49,99 € | 10,00 € | 39,99 € |
| **Somme** | | | | **428,06 €** | **85,61 €** | **342,45 €** |

| Étape | Montant |
|---|---|
| Remise partenaire, 8 % de 428,06 € | 34,24 € |
| Code promo, 15 % de 393,82 € | 59,07 € |
| Plafond, 20 % de 428,06 € | 85,61 € |
| Code promo réduit par le plafond | 51,37 € |
| Port, offert car 342,45 € dépasse 300 € | 0,00 € |
| TVA à 20 % sur 153,80 € | 30,76 € |
| TVA à 5,5 % sur 188,65 € | 10,38 € |
| **Total à payer** | **383,59 €** |

## Ce que Quod prouve, pour tous les devis possibles

1. La somme des lignes nettes est exactement le sous-total moins la remise.
2. La remise ne dépasse jamais le plafond, et aucune ligne ne devient négative.
3. La part de chaque ligne est à moins d'un centime de la proportion exacte.
4. Sur une ligne, commander une unité de plus ne coûte jamais moins.
5. Un code ignoré ne change aucun montant.
6. Chaque montant est déterminé par les règles : un seul résultat possible pour un devis donné.
7. Les raisons affichées sont les vraies : si le moteur dit « réduit par le plafond », c'est le cas.

Le résultat est promis par des `ensures`, dont Quod contrôle qu'ils ne laissent qu'un résultat ; les six autres promesses sont des lemmes sur les règles.

## Ce qui ne sera pas promis

- **Que le total ne baisse jamais quand on ajoute un article.** C'est faux avec ces règles, comme dans tous les commerces à seuils : passer de 299 € à 300 € fait gagner les 15 € de port, et atteindre le minimum d'un code le déclenche. La page peut le signaler au client.
- **Que ces règles soient les bonnes.** Quod prouve qu'elles sont appliquées ; c'est à une personne de dire si elles sont voulues. Mesuré : avec un port offert à partir de 310 € au lieu de 300 €, tout reste prouvé.
- **La conformité fiscale.** Taxer le port à 20 % dans tous les cas est une simplification, et l'export, l'autoliquidation et les avoirs sont laissés de côté.

Le moteur en Python, C# et Rust donne les mêmes réponses qu'un brouillon écrit à part, avant lui, sur 20 001 devis.
