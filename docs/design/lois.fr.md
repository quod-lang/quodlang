# Lois d'interface : note de conception

État : **décidé le 2026-12-18** (les cinq décisions ci-dessous sont validées) ; essai à la main fait, rien n'est écrit dans le compilateur. Étape 3 de la note sur les interfaces (`interfaces.fr.md`).

## Le besoin

Une `property` d'interface parle d'**un** appel : `result <= base`. Beaucoup de règles parlent de **plusieurs** appels :

- une remise garde l'ordre des prix : si `a <= b`, alors `price(a) <= price(b)` ;
- une comparaison est transitive : si `a` avant `b` et `b` avant `c`, alors `a` avant `c` ;
- appliquer deux fois une normalisation ne change rien de plus : `norm(norm(x)) == norm(x)`.

Sans elles, une fonction écrite pour toutes les implémentations ne peut pas prouver ce qui en dépend : un tri prouvé une fois pour toutes les comparaisons, un total qui garde l'ordre pour toutes les remises.

## La forme proposée

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base

  law ordered(self, a: nat, b: nat)
    requires a <= b
    ensures self.price(a) <= self.price(b)
}
```

Une loi a la forme d'un lemme sans corps : des paramètres, un `requires`, un `ensures`. Elle ne parle que des fonctions de sa propre interface, sur un même `self`.

## Qui la prouve

- **Chaque implémentation**, comme une promesse de l'interface. Le compilateur en fait un lemme par implémentation, où `self.price` est la fonction de l'implémentation. Le plus souvent, le solveur la prouve seul à partir de la définition.
- **Quand il n'y arrive pas** (une récurrence, par exemple), l'implémentation écrit la preuve, comme le corps d'un lemme :

  ```rust
  implement Rate for Reduced {
    fn price(self, base: nat) -> nat { ... }
    law ordered(self, a: nat, b: nat) { /* assert, appels de lemmes */ }
  }
  ```
- **La loi de l'interface n'a pas de preuve à elle.** Elle tient par construction : l'appel `rate.ordered(a, b);` va à l'implémentation choisie, dont la loi est prouvée. C'est déjà ainsi qu'un appelant se fie à ce que promet `Rate.price`. Une loi sur des fonctions fermées seulement est, pour l'instant, prouvée aussi par chaque implémentation : c'est un peu de travail en plus pour le solveur, rien de faux.

Une implémentation qui ne tient pas la loi est refusée, avec les valeurs qui la cassent. Par exemple, une remise de 20 au-delà de 100 : `Bonus does not keep the law Rate.ordered: a = 100, b = 101` (100 coûte 100, 101 coûte 81).

## Comment un appelant s'en sert

**Proposé : en l'appelant, comme un lemme.** `rate.ordered(x, y);` donne le fait pour `x` et `y`. C'est déjà ainsi que Quod se sert d'un lemme, et cela évite une loi « toujours vraie » que le solveur appliquerait partout : avec des quantificateurs, c'est la première cause de preuves qui tournent sans fin.

Quand une preuve échoue et qu'une loi de l'interface parle de ce qui manque, le message le dit : `the law Rate.ordered may give it: call rate.ordered(a, b)`.

## Le reste

- **Le sceau** : une loi fait partie du contrat de l'interface. Une interface scellée ne perd pas une loi, et ne l'affaiblit pas, sans une personne.
- **Le code généré** : rien, comme pour un lemme. Une loi est prouvée, pas vérifiée à l'exécution.
- **`quod examples`** : plus tard. Montrer une loi sur des exemples demande de choisir plusieurs appels à la fois.
- **Le C# écrit à la main** (étape 4) : ses lois ne seront pas prouvées ; il faudra dire comment elles sont vérifiées.

## Les décisions à prendre

1. **Le mot `law`**, réservé seulement à sa place dans une interface, comme `open` et `implement`.
2. **Une loi s'appelle comme un lemme** (`rate.ordered(a, b);`), plutôt que d'être connue partout sans appel. Recommandé : l'appel, avec le message qui l'indique.
3. **Une loi ne parle que d'un `self`.** Une loi entre deux valeurs (« deux remises appliquées dans un ordre ou dans l'autre donnent le même prix ») attendra un besoin réel.
4. **L'implémentation peut écrire la preuve** d'une loi quand le solveur n'y arrive pas seul.
5. **Les exemples d'essai** : la remise qui garde l'ordre, et une comparaison transitive avec un tri prouvé une fois pour toutes. Un cas tiré de ton travail serait meilleur, s'il en existe un.

## L'essai à la main (2026-12-18, quod 1.4.1)

Dans le dossier de travail `law/` :

- **`impl.quod`** : la loi `ordered` pour `Reduced` et pour `Capped`, écrite comme un lemme sans corps. Le solveur prouve les deux seul, y compris le calcul non linéaire de `Reduced` (8 obligations).
- **`caller.quod`** : l'interface telle que le compilateur la traduit (un `enum`, une fonction qui choisit), la loi de l'interface prouvée en appelant le lemme de chaque implémentation, et un appelant : une liste de prix triée reste triée après la remise. **Avec l'appel `ordered(r, xs[i], xs[j]);`, prouvé (23 obligations) ; sans lui, non prouvé**, alors même que la définition de la fonction qui choisit était visible. La loi est bien ce qui manquait, et l'appel explicite suffit.

## Les étapes

| Étape | Contenu |
|---|---|
| a | Essai à la main avec quod 1.4.1 : la traduction en lemmes, écrite sans `law`, prouvée (fait) |
| b | Analyseur, types, traduction dans `interfaces.quod`, preuve, messages (fait le 2026-12-18 : six programmes dans `tests/interfaces`, `law_*.quod`) |
| c | Sceau, référence, compétence du plugin, tests dans `tests/interfaces` |
