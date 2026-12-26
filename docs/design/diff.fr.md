# `quod diff`, ce qui change vraiment entre deux versions d'une règle : maquette

26 décembre 2026. **Maquette écrite à la main**, jugée claire le jour même. Les valeurs sont vraies (dernière section).

**Première version écrite le 26 décembre 2026** : deux fichiers, mêmes types et mêmes signatures, des exemples avant/après dans les deux sens, « nothing changes » prouvé. Elle montre aussi les définitions réécrites. Pas encore : la condition (« when 250 <= left < 300 »), les « always » et « elsewhere », la comparaison avec la règle scellée. Limite connue : sur le vrai devis (`examples/quote`), un changement de seuil est trouvé dans la définition, pas dans son effet sur le devis entier.

L'exemple est le petit devis de `tests/examples/steps.quod` : une remise selon le client, un code promo, un plafond de 20 % pour les deux ensemble, la livraison offerte à partir de 300.

## 1. La question

On change une ligne d'une règle. Le diff de texte montre la ligne. Celui qui approuve la règle veut savoir autre chose : **qui paiera un autre prix, et de combien ?**

## 2. Un changement simple

La livraison devient offerte à partir de 250 au lieu de 300.

```
quod diff old.quod new.quod

price: the result changes when 250 <= left < 300
    o = Order(client: Standard, code: NoCode, goods: 250, day: 1)
        shipping    15  ->  0
        total      265  ->  250
    there       total is 15 lower, always              proved
    elsewhere   nothing changes                        proved
```

Trois choses : où, un exemple, et ce qui est vrai pour tous les cas, pas seulement pour l'exemple.

## 3. Un changement qui surprend

Le plafond des remises passe de 20 % à 25 %. C'est un cadeau fait aux clients. Pourtant :

```
quod diff old.quod new.quod

price: the result changes only when the old cap was met           proved

    total is lower
    o = Order(client: Partner, code: Coded(Amount(100), 15), goods: 100, day: 1)
        code_off    12  ->  17
        total       95  ->  90

    total is HIGHER, by 14 at most                                proved
    o = Order(client: Standard, code: Coded(Amount(76), 15), goods: 375, day: 1)
        code_off    75  ->  76
        left       300  ->  299
        shipping     0  ->  15
        total      300  ->  314
    only when left goes under 300                                 proved
```

Une unité de remise en plus, et la livraison n'est plus offerte. Personne n'a écrit cela : c'est la rencontre de deux règles. Un diff de texte montre `goods / 5` devenu `goods / 4`, et rien de plus. Une relecture attentive peut passer à côté.

## 4. Une réécriture

Un agent réécrit `code_part` autrement, sans rien vouloir changer.

```
price: nothing changes, for every order                           proved
```

S'il a glissé une erreur (`day > last` devenu `day >= last`) :

```
price: the result changes when day == last
    o = Order(client: Partner, code: Coded(Percent(10), 15), goods: 100, day: 15)
        fate     Applied  ->  Expired
        code_off       9  ->  0
        total         98  ->  107
    elsewhere   nothing changes                                   proved
```

## 5. Quand Quod ne sait pas

La réponse le dit, et ne laisse pas croire que la liste est complète.

```
price: the result changes; other changes than these: not decided
```

## 6. Comparer à quoi ?

- **Deux fichiers** : `quod diff old.quod new.quod`. C'est le cœur ; il ne connaît pas Git.
- **La règle scellée** : `quod diff rules.quod`, sans autre fichier. C'est la question de celui qui approuve : en quoi ceci s'écarte-t-il de ce que j'ai scellé ? Aujourd'hui, `quod check` refuse un contrat scellé qui a changé et dit quelle clause ; il ne dit pas qui est touché. `contracts.lock` garde le contrat et les fonctions qu'il appelle, mais pas les types (lu dans `selfhost/seal.quod`) : il faudra les prendre dans le programme actuel, ou les ajouter au sceau.
- **Une version de Git** : un confort, plus tard. `git show v1.9.0:rules.quod > old.quod` suffit en attendant.

## 7. Pourquoi Quod s'y prête

On compare les **contrats**, pas les programmes. Un contrat de Quod détermine son résultat : comparer les deux contrats, c'est comparer les deux résultats, dans tous les cas. Les boucles n'entrent pas dans la question, puisque chaque programme est déjà prouvé conforme au sien. Là où un contrat ne dit pas tout (`loose`), la commande le dit.

## 8. Ce qui existe ailleurs

L'idée de comparer deux versions par le sens n'est pas neuve, il ne faut pas l'annoncer comme telle.

- [SymDiff](https://www.microsoft.com/en-us/research/project/symdiff-differential-program-verifier/) (Microsoft Research, avec Shuvendu Lahiri) compare deux versions d'un programme, boucles et procédures comprises, pour des développeurs.
- [Cedar](https://aws.amazon.com/blogs/opensource/introducing-cedar-analysis-open-source-tools-for-verifying-authorization-policies) (AWS) dit si deux politiques d'accès autorisent les mêmes demandes, avec un contre-exemple. La réponse y est oui ou non, pas un montant.
- [Un moteur d'AWS](https://aws.amazon.com/blogs/machine-learning/semantic-diffing-of-formal-policies-with-anti-unification/) (novembre 2026) montre ce que deux formules ont en commun et où elles diffèrent, sans calculer d'effet.

Ce que je n'ai trouvé chez aucun d'eux, après une recherche courte : une réponse écrite pour la personne qui approuve la règle, avec qui est touché, de combien, un exemple, et la preuve que rien d'autre ne change.

## 9. Ce qui est difficile

1. **Trouver la condition.** « 250 <= left < 300 » doit être deviné, puis prouvé. Piste : les comparaisons des deux contrats donnent les morceaux, comme pour `quod examples` ; on cherche ceux qui séparent les entrées changées des autres, et le solveur tranche. **Fait** le 26 décembre 2026 : la condition est dite et prouvée sur les trois petits devis. Sur le grand, elle l'est pour la fonction qui change (`goods == free_from() and count != 0`), pas encore pour le devis entier.
2. **Trouver le cas rare.** Le cas « plus cher » touche 432 commandes sur 189 060 essayées. Une recherche au hasard peut le manquer ; il faut viser les bords des deux versions, et demander au solveur « le total peut-il monter ? ».
3. **Dire dans quel sens.** Plus haut, plus bas, d'au plus combien : utile pour un nombre. Pour les autres champs, avant et après.
4. **Les signatures.** Un champ ajouté, un cas d'enum en plus : la première version compare seulement les fonctions de même signature et liste les autres.

## 10. Par quoi commencer

Une première version : deux fichiers, mêmes signatures, « nothing changes: proved » ou des exemples avant/après, choisis aux bords et dans les deux sens. La condition et les « always » viennent ensuite, puis la règle scellée.

## Les valeurs

Les deux versions ont été mises dans un même fichier et les questions posées à la main à `quod` 1.10.0 : « elsewhere », « always », « by 14 at most » et « only when left goes under 300 » sont prouvés, en 0,2 à 0,6 s chacun. Les montants viennent du code généré. Les 189 060 commandes sont celles d'un balayage des montants de 0 à 459, avec 136 codes ou sans code, pour les trois clients.

Sans la condition, la question « le total ne monte jamais » (fausse) est restée sans réponse : ni preuve, ni contre-exemple. C'est la difficulté 2, et elle est réelle.
