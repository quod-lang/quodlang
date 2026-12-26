# Une remise qui en contient d'autres : note de conception

26 décembre 2026. Rien n'est écrit dans le compilateur. Suite de `interfaces.fr.md`, « Le reste ».

## Le besoin

Une remise de client, puis une remise de code : le résultat est encore une remise. On voudrait l'écrire comme les autres :

```rust
struct Then { first: Rate, second: Rate }

implement Rate for Then {
  fn price(self, base: nat) -> nat { self.second.price(self.first.price(base)) }
}
```

Même forme pour « toutes les règles d'une liste », « l'une ou l'autre de deux conditions », « le contraire d'une condition ».
Aujourd'hui, Quod refuse : `'Then.price' calls 'Rate.price', directly or not, which may run it again`. Le refus est juste tant
que rien ne prouve que cela s'arrête.

## La règle proposée

1. **Un type peut contenir sa propre interface**, dans un champ ou dans une liste. L'ensemble des implémentations est connu à la
   compilation : c'est un type récursif comme un autre, que Quod sait déjà traiter.
2. **Une implémentation n'appelle sa propre interface que sur ce qu'elle contient** (`self.first`, `self.rates[k]`). Ce que `self`
   contient est plus petit que `self` : cela s'arrête, sans rien écrire. Un appel sur un paramètre reste refusé, avec ce
   message : « appelez-la sur un champ de self ».
3. **La promesse se prouve comme aujourd'hui** : `Then.price` ne connaît de `first` et de `second` que ce que promet `Rate`.
4. **Une loi aussi** : `Then.ordered` appelle `self.first.ordered(a, b)`, sous la même règle.

Pour qui appelle, rien ne change, et une nouvelle implémentation ne casse toujours aucune preuve.

## Ce qui a été essayé

Une traduction à la main, en un `enum` récursif et une fonction qui choisit, prouvée avec la 1.9 :

| | résultat |
|---|---|
| la fin des appels, avec deux remises (`Then`) | prouvée, sans rien ajouter |
| la loi « garde l'ordre des prix » pour `Then` | prouvée, en l'appelant pour `first`, puis pour `second` |
| `result <= base` pour `Then` | **non tranché** en une seule fonction : le solveur développe la définition au lieu de se contenter de la promesse |
| la fin des appels, avec une liste | la mesure de l'exemple était fausse, et le compilateur l'a montré ; non repris |

Le troisième point est le plus instructif : traduire l'interface en une seule grande fonction ne convient pas. Il faut garder ce que
fait le compilateur aujourd'hui, où chaque implémentation est prouvée à part et ne connaît que la promesse.

## À vérifier avant d'écrire

- **L'appel à la promesse sur une valeur plus petite doit rester opaque** : c'est ce qui évite le cas non tranché ci-dessus.
- **Une liste vide, une remise qui se contient elle-même** : la seconde est impossible, une valeur de Quod se construit de bas en haut.
- **Le code généré** : en Rust, l'`enum` de l'interface doit partager ce champ (`Rc`), comme pour tout type récursif. En Python et en C#,
  rien de nouveau, sinon la profondeur des appels.
- **Les valeurs venues d'un appelant** : en Python et en C#, vérifier que la remise contenue vient, elle aussi, de Quod.

## Découpage

1. Accepter le type, appliquer la règle 2, prouver ; Python. 2. C# et Rust. 3. Les lois. 4. Les listes. Chaque étape sert seule.

**Mon avis :** utile, et c'est la dernière grande limite des interfaces. À lancer quand un vrai programme la demande : le devis s'en est passé.
