# `quod diff rules.quod`, ce qui s'écarte de la règle scellée : maquette

27 décembre 2026. **Maquette écrite à la main**, acceptée le jour même. Suite de [diff.fr.md](diff.fr.md).

**Écrit le même jour** : la commande, et les types dans le sceau. En plus de la maquette, la commande dit aussi le changement de chaque définition réécrite (`cap: the result changes`). Essayé sur un vrai sceau, posé par une personne (`tests/diff/sealed`) : avec un sceau d'avant, `quod check` accepte les deux champs échangés ; avec les types, il les refuse.

L'exemple est le même petit devis. `price` est scellé avec un plafond de remise de 20 %.

## 1. La question

Tu as scellé une règle. Un agent propose autre chose. Aujourd'hui, `quod check` refuse et dit **quel texte** a changé :

```
the definition of `cap`, which the contract calls, changed: the contract says something else
```

Il ne dit pas **qui est touché**. C'est pourtant ce qu'il faut savoir pour accepter ou refuser.

## 2. Ce que tu verrais

La même commande que pour deux fichiers, sans l'ancien :

```
quod diff rules.quod

price: sealed, and the result changes when is_over(o) in the sealed rule and cap(o.goods) is not the same, and only then (proved)
    the definition of `cap`, which the contract calls, changed
    o = Order(client: Loyal, code: Coded(Amount(66), 11), goods: 375, day: 2)
        fate      Capped  ->  Applied
        code_off  64      ->  66
        left      300     ->  298
        shipping  0       ->  15
        total     300     ->  313
    total is lower for some inputs and higher for others

1 of 1 sealed contract(s) would not be kept (lock: contracts.lock)
```

À gauche de la flèche, ce que tu as scellé. À droite, ce qui est proposé.

## 3. Une réécriture sans effet

Un agent réécrit `code_part` autrement. `quod check` refuse, car le texte d'une définition a changé. Ici :

```
price: sealed, and nothing changes (proved for every input)
    the definition of `code_part`, which the contract calls, changed
```

Tu peux sceller de nouveau en sachant qu'aucun prix ne change.

## 4. Rien à dire

```
price: as sealed
```

## 5. Ce qui ne bouge pas

- **`quod diff` ne scelle rien et n'accepte rien.** Il informe, c'est toujours toi qui lances `quod seal`.
- **`quod check` refuse comme avant**, même quand « nothing changes » est prouvé.
- Son message dit pourtant « the contract says something else », ce qui est faux pour une réécriture sans effet. `may say something else` serait juste.
- Il pourrait finir par : `quod diff rules.quod says whose result changes`.

## 6. Ce qui manque au sceau : les types

`contracts.lock` garde le contrat et les définitions qu'il appelle, pas les types. La référence le dit déjà : un sceau ne couvre pas les types. Pour cette commande, il y a deux façons de faire.

- **Prendre les types du programme actuel.** Le sceau ne change pas, et les sceaux existants marchent tout de suite. Mais si un type a changé, la commande ne le voit pas.
- **Écrire aussi dans le sceau les types que le contrat utilise.** La commande peut alors dire « le type `Sums` a changé ». Et le sceau ferme un trou.

Le trou, dans `struct Sums` :

```
struct Sums { ..., left: int, shipping: int, total: int }     scellé
struct Sums { ..., shipping: int, left: int, total: int }     proposé
```

Le contrat écrit `Sums(client_part(o), ..., left_of(o), shipping_on(...), ...)`, sans nommer les champs. Son texte ne change donc pas, mais `left` contient maintenant les frais de port, et `shipping` le montant. `quod check` vérifie ce programme.

**Mon conseil : la seconde façon**, en deux temps.

1. La commande, avec les types du programme actuel, et une ligne qui le dit : `(the types are those of the program: this lock does not hold them)`.
2. Les types dans le sceau. Un sceau d'avant reste valable : il est lu comme aujourd'hui, et les types s'ajoutent quand tu scelles de nouveau.

## 7. Limites de la première version

- Une fonction scellée dont la signature a changé : `not compared`, comme entre deux fichiers.
- Les interfaces : pas comparées.
- Les réponses scellées (les lemmes sans paramètre) : `quod check` les prouve déjà, cette commande ne les reprend pas.

## Ce qui est vérifié

- Les réponses des sections 2 et 3 sont celles de `quod diff` aujourd'hui, entre deux fichiers (la section 2 ne montre qu'un des deux exemples). Les lignes sur le sceau sont écrites à la main.
- Le sceau contient assez pour comparer. L'ancienne règle a été reconstruite avec ce qu'une entrée garde (le contrat et les définitions), les types et le corps venant du nouveau fichier. Sur les quatre changements de `tests/diff`, la réponse est la même, au caractère près, qu'avec le vrai fichier d'avant.
- `quod check` vérifie le programme aux champs échangés. Que le sceau l'accepte est déduit de `selfhost/seal.quod` et de la référence, pas essayé : sceller revient à une personne.
