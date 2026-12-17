# Des exemples au moment de sceller : note de conception

État au 17 décembre 2026 : **les cinq décisions sont prises** (les choix proposés, à la fin), **l'étape 1 est codée** (`quod examples`, `quod_examples`), le sceau n'a pas changé. Le but : aider la personne qui scelle à voir qu'un contrat ne dit pas ce qu'elle voulait, sans lui demander de lire une formule.

## Le problème

Un contrat complet peut décrire exactement la mauvaise règle. Voici un remboursement : on voulait tout rembourser **à partir de** 48 heures avant.

```rust
fn refund(paid: nat, hours: nat) -> nat
  ensures hours > 48 ==> result == paid
  ensures 24 <= hours <= 48 ==> result == paid / 2
  ensures hours < 24 ==> result == 0
```

`quod check` répond `verified`, et il a raison : le code tient ce contrat, qui détermine son résultat. L'erreur est `>` au lieu de `>=`. Seule une personne peut la voir, et elle la voit mieux ainsi :

```
refund(paid = 100, hours = 48) = 50
```

## Ce que l'on verrait

```
$ quod seal booking.quod

refund(paid: nat, hours: nat) -> nat
  ensures hours > 48 ==> result == paid
  ensures 24 <= hours <= 48 ==> result == paid / 2
  ensures hours < 24 ==> result == 0

  paid = 100, hours = 48   ->  50     at the edge of hours > 48
  paid = 100, hours = 24   ->  50     at the edge of 24 <= hours
  paid = 100, hours = 1    ->  0
  paid = 100, hours = 100  ->  100

Seal this contract? [y/N]
```

Quand le programme est vérifié et le contrat complet, chaque ligne est **le seul résultat que le contrat accepte** pour cette entrée. Ce n'est ni une reformulation ni l'avis d'un modèle : c'est la règle, calculée.

## Choisir les exemples

C'est le cœur du sujet : cinq exemples mal choisis rassurent à tort. Essai à la main sur trois règles de réservation, dont deux ne disent pas ce qu'on voulait (`refund` ci-dessus, et `clash`, où un séjour ne peut pas commencer le jour où un autre finit) :

| Choix des exemples (cinq au plus) | `refund` | `clash` |
|---|---|---|
| Les premières entrées que Quod essaie aujourd'hui | erreur invisible | visible, par chance |
| Un exemple de chaque côté des comparaisons | erreur invisible | erreur invisible |
| **Les égalités de chaque comparaison** | **visible** | **visible** |

Deux règles proposées, dans cet ordre :

1. **Viser les bords.** Pour chaque comparaison du contrat, une entrée où les deux côtés sont égaux, puis une de chaque côté. C'est là que deux lectures d'une règle diffèrent. Les bords entre deux paramètres (`a_from <= b_to`) comptent autant que les constantes.
2. **Rester parlant.** Les entrées actuelles mettent à zéro les autres paramètres : rembourser 0 donne toujours 0. Préférer 100 à 0, et un résultat qui n'est pas nul.

Une clause `A ==> B` dont aucun exemple ne rend `A` vrai est signalée : `no example for ensures #2`. Un contrat qui n'a pas de comparaison reçoit quelques entrées ordinaires.

Cet essai porte sur trois fonctions que j'ai écrites moi-même, avec des erreurs de bord. Il montre que le choix compte, pas que la méthode trouve toutes les erreurs.

## Quand un contrat scellé change

Trois cas, et ils ne montrent pas la même chose.

- **La personne change la règle** (elle scelle de nouveau, avec `>=`). On montre les entrées où les deux contrats divergent :

  ```
  paid = 100, hours = 48   ->  100    the sealed contract refuses this result
  ```

  Les clauses scellées sont dans `contracts.lock`, et Quod sait déjà les relire pour les propositions. Donner aussi l'ancien résultat (50) demande de le chercher parmi les petites valeurs : possible souvent, pas toujours.
- **Une proposition resserre un contrat qui laissait une liberté.** On montre un résultat accepté hier et refusé demain.
- **Une proposition accepte plus d'entrées.** On montre une entrée nouvelle, avec son résultat.

Une proposition sur un contrat déjà complet ne peut changer aucun résultat, puisqu'elle doit le raffiner. Autant le dire : `same results, for every input the sealed contract accepts`.

## Les cas particuliers

- **`loose` :** deux résultats admis pour la même entrée. Quod a déjà ce témoin.
- **`open fn` d'une interface :** le témoin déjà montré par `quod check`.
- **Fonctions à capacité** (fichiers, réseau, console) : pas d'exemple dans un premier temps, et c'est dit.
- **Listes, textes, structures :** les générateurs existent ; on garde les valeurs courtes.

## Ce que cela ne fait pas

- Une règle oubliée par tout le monde reste oubliée : un exemple montre ce que le contrat dit, pas ce qu'il aurait dû dire.
- Des exemples justes peuvent endormir. D'où le contrat affiché au-dessus, et la question qui attend une réponse.

## Les étapes

1. **Choisir et afficher (fait) :** `quod examples FILE [--function NAME]`, et le même outil pour les agents. Utile seul, par exemple dans la conversation avant le sceau.
2. **Au sceau :** les exemples, puis la question.
3. **Au changement :** les trois cas ci-dessus.
4. **Le plugin et la référence :** l'agent présente chaque contrat avec ses exemples.

L'évaluateur, les générateurs d'entrées et la relecture des clauses scellées existent déjà en Quod. Le neuf est le choix des bords, et l'affichage.

Puis **mesurer**, car nous ne l'avons jamais fait : donner à quelques développeurs des contrats justes et des contrats faux, avec et sans exemples, et compter les erreurs trouvées.

## Décidé le 17 décembre 2026

Les cinq propositions ci-dessous sont acceptées.

1. **Sceller demande-t-il un programme vérifié ?** Aujourd'hui, `quod seal` enregistre le contrat sans rien prouver. Or un exemple n'est sûr que si le code tient le contrat. *Proposé : oui, avec une option pour passer outre, qui n'affiche alors aucun exemple.*
2. **Le sceau pose-t-il une question ?** *Proposé : oui, `[y/N]`, avec `--yes` pour les scripts.* La personne lit, puis répond.
3. **L'agent peut-il demander les exemples ?** *Proposé : oui.* Ils sont calculés par Quod, et le sceau les montre de nouveau : un exemple embelli dans la conversation se verrait.
4. **Les garder dans `contracts.lock` ?** Pour : une revue sur GitHub les verrait. Contre : le fichier grossit, et un meilleur choix d'exemples le ferait changer sans que la règle change. *Proposé : non, à revoir après usage.*
5. **Combien ?** *Proposé : cinq au plus par fonction, les bords d'abord, et le nombre de bords non montrés.*
