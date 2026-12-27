# `quod diff` quand un type change : maquette

27 décembre 2026. **Maquette écrite à la main**, acceptée et codée le jour même, code de sortie 1 compris. Essais : `tests/diff/changed_types.py`.

Sur le vrai devis (`examples/quote`), un client ou un cadeau ajouté se prouve en 7 et 27 secondes. z3 n'y arrivait pas sur la règle entière ; il suffit de prouver les petites définitions réécrites, car une fonction dont le texte est le même leur pose les mêmes questions.

Deux écarts avec ce qui suit :

- Des champs **échangés** sont déjà comparés par leur nom (la section 9 le remettait à plus tard).
- Une fonction qui compare des valeurs entières (`a == b`) d'un type qui a gagné un champ n'est pas comparée : pour l'ancienne version, deux valeurs qui ne diffèrent que par ce champ étaient égales.

Suite de [diff.fr.md](diff.fr.md) et de [sceller-en-voyant.fr.md](sceller-en-voyant.fr.md).

L'exemple est le même petit devis : une remise selon le client, un code promo, un plafond de 20 % pour les deux ensemble, la livraison offerte à partir de 300.

## 1. La question

On ajoute un client Premium, avec 12 % de remise :

```
enum Client { Standard, Loyal, Partner, Premium }
```

Celui qui approuve veut savoir : **les autres clients paient-ils toujours le même prix ?** Aujourd'hui :

```
quod diff old.quod new.quod

error: the type Client is not the same in the two files: quod diff compares programs with the same types
```

Rien n'est comparé, même pas les fonctions qui n'utilisent pas `Client`.

## 2. Un cas ajouté

```
quod diff old.quod new.quod

the type Client has a new case: Premium

price: nothing changes for the inputs that the old version accepts (proved)
    new: Premium has no old result to compare with

client_rate: nothing changes for the inputs that the old version accepts (proved)
    new: Premium has no old result to compare with
```

Ce que paie un Premium n'est pas un changement, c'est une règle nouvelle. `quod examples` la montre déjà.

## 3. Le même ajout, avec une faute

Un agent écrit la même chose autrement, et utilise `_` pour le dernier cas :

```
fn client_rate(c: Client) -> nat { match c { Standard => 0, Loyal => 3, _ => 12 } }
```

Le programme est vérifié : le contrat et le code disent la même chose. Mais `_` prend aussi les partenaires, qui passent de 8 à 12 %.

```
the type Client has a new case: Premium

price: the result changes only when o.client is Partner (proved)
    o = Order(client: Partner, code: NoCode, goods: 333, day: 2)
        client_off  26   ->  39
        left        307  ->  294
        shipping    0    ->  15
        total       307  ->  309
    total is lower for some inputs and higher for others
    new: Premium has no old result to compare with
```

Un partenaire a une plus grosse remise et paie plus cher : il repasse sous le seuil de la livraison offerte. Personne n'a parlé des partenaires.

## 4. Un champ ajouté

Une commande peut être urgente, pour 10 de plus :

```
struct Order { client: Client, code: Code, goods: nat, day: int, express: bool }
```

L'ancienne version ne connaît pas `express`. Son résultat est donc le même quelle que soit la valeur du nouveau champ, et on peut comparer sur toutes les commandes :

```
the type Order has a new field: express

price: the result changes when o.express, and only then (proved)
    o = Order(client: Standard, code: NoCode, goods: 2, day: 3, express: true)
        shipping  15  ->  25
        total     17  ->  27
    shipping is 10 higher there, always (proved)
    total is 10 higher there, always (proved)
```

Donc une commande non urgente coûte ce qu'elle coûtait.

## 5. Un champ ajouté au résultat

`Sums` gagne un champ `points`. Il n'y a rien à quoi le comparer, le reste l'est :

```
the type Sums has a new field: points

price: nothing changes in the fields that the old version has (proved)
    new: points has no old value to compare with
```

## 6. Les fonctions qui n'utilisent pas le type

Elles sont comparées comme si de rien n'était. `cap` et `shipping_on` ne connaissent pas `Client` : elles n'ont pas à attendre.

## 7. Contre la règle scellée

La même chose, puisque le sceau garde maintenant les types. Quand on scelle de nouveau, l'ajout de Premium ne donnerait plus « What changes is not known », mais la réponse de la section 2 ou 3 juste avant la question. Ne changent pas :

- **`quod check` refuse toujours** le programme tant qu'une personne n'a pas scellé de nouveau.
- Un sceau d'avant, sans types, est comparé avec ceux du programme, comme aujourd'hui.

## 8. À décider : le code de sortie

`quod diff` sort avec 0 quand rien ne change, et 1 sinon. Pour la section 2, les anciens clients ne voient rien changer, mais le programme accepte des entrées nouvelles.

**Mon conseil : 1.** Un script qui lit 0 comprend « rien à relire ». Or la règle de Premium n'a été lue par personne.

## 9. Ce qui resterait « not compared »

Seules les fonctions qui utilisent le type, plus jamais le fichier entier.

- Un cas ou un champ **supprimé**, ou **renommé** : un renommage ne se distingue pas d'une suppression et d'un ajout.
- Un champ dont **le type a changé** (`int` devenu `nat`).
- Des champs **échangés** (`left` et `shipping`) : on pourrait comparer champ par champ, par leur nom. Ce serait une belle réponse au trou que le sceau vient de fermer, mais pour plus tard.
- Un nouveau champ de résultat **au fond d'une liste** (`seq<Row>` où `Row` gagne un champ).
- Les programmes avec des interfaces.

## 10. Ce que cela demande

- **Un seul programme avec les nouveaux types.** Les anciennes règles y sont réécrites : elles ne sont jamais interrogées sur un cas nouveau, et un champ qu'elles ne connaissent pas n'est jamais lu ni comparé. C'est le cœur du travail, et l'endroit où une erreur donnerait une réponse fausse : c'est là que je mettrais le plus d'essais.
- **Une condition qui nomme un cas** : `o.client is Partner`, ou `o.express`. Aujourd'hui, `quod diff` trouve les exemples de la section 3 mais pas cette condition, car il ne cherche que parmi les comparaisons. Cela servira aussi quand les types ne changent pas.

## Ce qui est vérifié

- Le message de la section 1 est celui d'aujourd'hui.
- Les réponses des sections 2, 3 et 4 ont été simulées avec le `quod diff` actuel : les deux fichiers ont reçu le nouveau type, et `price` ne s'appliquait pas à Premium dans les sections 2 et 3. Le « nothing changes » de la section 2 est donc bien prouvé par z3, pour `price`. Les entrées et les résultats des sections 3 et 4 sont ceux qu'il a trouvés (un exemple sur quatre pour la section 3).
- Les programmes des sections 2, 3 et 4 sont vérifiés par `quod check`. Celui de la section 3 l'est donc, malgré la faute.
- Écrits à la main : les lignes `the type ...` et `new: ...`, les conditions et les `always` des sections 3 et 4, et toute la section 5.
