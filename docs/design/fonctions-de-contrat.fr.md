# Nommer une règle qui dit « pour tout » : note de conception

État : **décidé et écrit le 26 décembre 2026** dans le compilateur en Quod (`selfhost/specs.quod`), pour la 1.8. Les quatre décisions sont à la fin.

## Le besoin

`forall` et `exists` ne sont permis que dans les contrats et les assertions. Une fonction ne peut donc pas en contenir, et une règle comme « toutes les lignes sont valides » ne peut pas recevoir de nom.

```rust
fn all_valid(lines: seq<Line>) -> bool { forall i in 0..len(lines): is_line(lines[i]) }
// error: quantifiers can only be used in contracts and assertions
```

Il reste deux détours, et les deux coûtent.

**Recopier la formule.** Dans le devis (`examples/quote/quote.quod`), « toutes les lignes sont valides » est écrite sept fois. Dans les 458 programmes suivis du dépôt, 123 des 787 lignes de `forall` sont répétées à l'identique dans le même fichier. Les plus fréquentes chez les agents disent « la liste est triée ». Une personne qui relit doit vérifier que les copies disent bien la même chose.

**L'écrire par récurrence**, ce qui a un nom mais aide moins le solveur. Essai avec Quod 1.7.0, sur une fonction qui répond « non » quand `x` est plus petit que le premier élément d'une liste triée :

| « La liste est triée » | Résultat |
|---|---|
| fonction récursive `up_to(xs, len(xs))` | preuve non trouvée |
| `forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]` | prouvé |

## La forme proposée

```rust
spec fn all_valid(lines: seq<Line>) -> bool {
  forall i in 0..len(lines): is_line(lines[i])
}

fn add_up(lines: seq<Line>) -> int
  requires all_valid(lines)
  ensures result == gross(lines, len(lines))
```

Une `spec fn` est une fonction d'expression qui n'existe que pour les contrats :

- elle peut contenir `forall` et `exists`, et appeler d'autres `spec fn` ;
- on l'appelle dans un `requires`, un `ensures`, un `property`, un invariant, un `assert`, un lemme ou une autre `spec fn` ;
- **l'appeler depuis du code est une erreur**, qui le dit : `'all_valid' is a spec fn: it can be used in contracts and assertions only` ;
- rien n'est généré pour elle, comme pour un lemme.

Pour commencer, elle rend un `bool` et n'est pas récursive.

## Ce que voit le solveur

**Proposé : le texte de la règle, comme si on l'avait écrit en clair.** Avant la preuve, chaque appel est remplacé par le corps de la `spec fn`. Le nom sert à la personne, pas au solveur.

Ce n'est pas un détail. Aujourd'hui, une fonction ordinaire est donnée au solveur sous son nom, avec sa définition à côté, et un nom sous un `forall` peut lui cacher ce qu'il cherche. Essai avec Quod 1.7.0, sur une fonction qui rend une liste de deux champs, le même contrat écrit de deux façons :

| Le `ensures` | Le contrat ne laisse qu'un résultat ? |
|---|---|
| `forall k in 0..len(xs): row_ok(xs, result, k)` | **non décidé** |
| le corps de `row_ok`, écrit à la place | oui |

Avec le remplacement, nommer une règle ne coûte rien à la preuve. En contrepartie, une règle nommée ne la rend pas plus rapide.

Dans le compilateur, c'est la traduction pour z3 qui écrit le corps à la place de l'appel : elle connaît ainsi la clause d'origine et le `requires` à prouver. Les générateurs et la recherche d'un second résultat lisent les contrats déjà réécrits ; les variables d'une règle y sont renommées (`i__1`), et ces noms se voient dans les commentaires du code généré.

## Ce qui ne change pas

- **Les générateurs, l'évaluateur, la recherche de contre-exemples** savent déjà traiter `forall` : ils reçoivent la formule remplacée.
- **Le sceau** enregistre déjà la définition des fonctions qu'un contrat appelle. Changer le corps d'une `spec fn` sous un contrat scellé est donc refusé. Il devra écrire `spec fn` dans `contracts.lock`, qu'un Quod plus ancien ne saura pas lire : à dire dans les notes de version.

## Ce qui demande du soin

- **Les noms.** Remplacer un appel ne doit pas mélanger les variables : `all_valid(xs)` sous un `forall i` contient lui aussi un `i`.
- **Les messages.** Une promesse non prouvée doit citer la clause telle qu'elle est écrite, avec son nom, et non la formule dépliée. La position des erreurs reste celle du source.
- **Les conditions d'appel.** Si une `spec fn` a un `requires` (`k <= len(xs)`), il est à prouver à chaque appel, comme pour une fonction ordinaire. Le remplacement ne doit pas le perdre.
- **Le compilateur F#** est gelé à la 1.3 : il ne connaît pas `spec fn`, et les programmes qui s'en servent sont comparés à des réponses enregistrées.
- **Le compilateur lui-même** est compilé par la version publiée. Ses propres sources ne pourront donc employer `spec fn` qu'après la version qui l'apporte.

## Ce que cela ne règle pas

- **Plusieurs listes dans un même résultat.** C'est l'autre limite trouvée avec le devis : chaque liste est déterminée seule, mais Quod ne conclut plus sur l'ensemble. À traiter à part.
- **Les fonctions ordinaires sous un `forall`**, comme `row_ok` ci-dessus : elles gardent leur comportement actuel, sauf si on les écrit en `spec fn`. Les remplacer aussi, au moins pour la recherche d'un second résultat, est une piste qui ne demande aucune syntaxe. Elle changerait les preuves de programmes existants : à mesurer avant d'y penser.
- **Les règles récursives qui ne servent qu'aux contrats**, comme `weight` et `gross` dans le devis : elles restent des fonctions ordinaires, et sont générées sans jamais servir. Une `spec fn` récursive ne peut pas être remplacée par son corps, il lui faudrait un autre traitement. Plus tard, si le besoin se confirme.

## Les décisions

1. **Le mot.** `spec fn`. Verus, un vérificateur pour Rust, emploie ces mêmes mots pour la même idée : les agents ont des chances de les connaître. Comme `open` et `law`, `spec` ne serait réservé qu'à cette place. Écarté : ne rien écrire, et déduire du `forall` que la fonction est réservée aux contrats ; mais elle changerait alors de nature selon une ligne de son corps.
2. **Le remplacement avant la preuve**, plutôt qu'un nom avec sa définition. Oui, d'après les mesures ci-dessus.
3. **`bool` seulement, et sans récursion**, pour commencer. Oui.
4. **L'interdiction dans le code**, même quand un `forall` sur des bornes finies pourrait s'exécuter. Oui. Une boucle cachée dans une condition surprendrait, et la règle reste simple : une `spec fn` ne tourne jamais.

## Comment on saura que c'est réussi

- Le devis réécrit avec `all_valid` se prouve en un temps comparable, et chacun de ses contrats reste déterminé.
- Les deux essais des tableaux ci-dessus deviennent des tests : la règle nommée par une `spec fn` donne le même verdict que la règle écrite en clair.
- Les programmes existants gardent exactement leurs réponses (`tools/compare.py`).
- Changer le corps d'une `spec fn` sous un contrat scellé est refusé, et l'appeler depuis du code aussi.
