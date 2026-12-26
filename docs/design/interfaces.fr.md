# Interfaces à contrats : note de conception

État : **les étapes 1 et 2 sont faites dans le compilateur écrit en Quod** : vérification, exécution, Python, C#, Rust et scellé. Rien n'est publié. Décidé le 2026-12-17 : une interface est **fermée par défaut**, et une liberté s'écrit (`open`). Le but : écrire une fonction qui marche pour toutes les implémentations d'une règle, et la prouver une seule fois. Pas d'héritage.

## La règle : fermée par défaut

Quod refuse un contrat qui accepte deux résultats différents. Une interface suit la même règle, fonction par fonction :

- **`fn`, fermée :** ses `ensures` déterminent le résultat. Deux implémentations sont interchangeables.
- **`open fn`, ouverte :** chaque implémentation choisit, dans le cadre fixé par des `property`. La liberté est écrite, donc visible à la relecture.

Une promesse trop faible ne passe pas inaperçue : sans `open`, elle est refusée ; avec `open`, elle est montrée (voir « Une promesse trop faible »).

## Premier cas : deux composants qui doivent faire pareil

Deux accès aux mêmes données, un par plateforme. Toute différence de comportement est un bogue.

```rust
interface Gateway {
  // ce que l'implémentation contient : libre, chacune a le sien
  open fn rows(self) -> seq<Row>

  // ce qu'elle en fait : le même résultat pour toutes
  fn find(self, id: nat) -> Option<Row>
    ensures id < len(self.rows()) ==> result == Some(self.rows()[id])
    ensures id >= len(self.rows()) ==> result == None
}
```

`find` est fermée : son résultat est déterminé par `self.rows()`. Une fonction ouverte sert ici de **modèle** : elle dit de quoi l'on parle, et les fonctions fermées se définissent par rapport à elle. Sans `rows`, l'interface ne pourrait pas dire ce que `find` doit trouver.

## Second cas : des règles différentes dans un même cadre

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base            // ce que toute remise promet
}

struct Reduced { percent: nat }
struct Capped { off: nat, floor: nat }

implement Rate for Reduced {
  fn price(self, base: nat) -> nat {
    if self.percent >= 100 { 0 } else { base - base * self.percent / 100 }
  }
}

implement Rate for Capped { ... }

// prouvée une fois, pour toutes les remises, celles d'aujourd'hui et celles qu'on ajoutera
fn total(rate: Rate, prices: seq<nat>) -> nat
  property result <= sum(prices)
  decreases len(prices)
{
  if len(prices) == 0 { 0 } else { rate.price(prices[0]) + total(rate, prices[1..]) }
}
```

Une remise qui augmente un prix est refusée, avec un exemple chiffré. `total` n'est ni relue ni reprouvée. Chaque implémentation reste entièrement déterminée, comme toute fonction de Quod : seule l'interface laisse une liberté.

## Une promesse trop faible

1. **Montrer deux résultats admis.** Pour chaque `open fn`, le rapport montre un témoin : `loose: Rate.price (self = Reduced(1), base = 4: 4 or 0)`. C'est le contrôle des contrats incomplets ; ici il informe au lieu de refuser.
2. **Partir des appelants.** Quand une preuve échoue faute de promesse, le message désigne l'interface : « Of 'Rate', this function knows only what the interface promises: if the fact is true of every implementation, promise it there ».
3. **Plus tard : écrire ce qu'on refuse**, un mauvais exemple que la promesse doit exclure.

Aucun outil ne devine une exigence à laquelle personne n'a pensé : le compilateur montre ce qui passe, une personne dit « ça, non ».

## Les autres décisions proposées

1. **Le choix se fait à l'exécution, dès la première version.** `seq<Rate>` peut mêler des remises. Le compilateur connaît toutes les implémentations du programme : il traduit l'interface en un `enum` caché, et l'appel en un `match`, que l'évaluateur et les générateurs savent déjà traiter.
2. **L'appelant ne voit que l'interface.** Sa preuve ignore la liste des implémentations, et un `match` sur une interface est refusé. Sans cela, ajouter une remise pourrait casser une preuve ailleurs.
3. **Seulement des fonctions, pas de données.** Les données vivent dans les `struct` ; une interface les expose par une fonction, comme `rows`.
4. **Fonctions pures au départ.** Pas de capacité (console, fichiers, réseau) avant d'en avoir le besoin. La passerelle ci-dessus travaille donc sur des lignes déjà lues.
5. **`requires` : l'implémentation ne demande pas plus que l'interface.**
6. **L'écriture `rate.price(base)`.** Si un module importé porte le nom de la variable, le module l'emporte. `interface`, `implement` et `open` ne sont des mots réservés qu'à leur place, comme `struct` et `with`.
7. **Un sceau sur l'interface engage tout le monde** : sa promesse ne s'affaiblit pas, et `open` ne s'ajoute pas sans une personne.
8. **En C#**, une vraie `interface IRate` et une classe par `struct`. En Rust, l'`enum`. En Python, des classes avec la méthode.

## Comment c'est fait

`selfhost/interfaces.quod` traduit l'interface avant la vérification des types : un `enum` caché, une fonction qui choisit l'implémentation, et une fonction par implémentation, qui porte les clauses de l'interface et où elles sont prouvées. Les messages disent `Rate.price`, `Reduced.price`, `Reduced`, jamais ces noms cachés.

- **L'appelant ne voit que l'interface** : le solveur ne reçoit pas la définition de la fonction qui choisit.
- **La complétude est demandée une fois**, à l'interface pour une fonction fermée, à chaque implémentation pour une fonction ouverte.
- **En Python**, l'interface est une classe dont héritent les types, et une table par fonction associe chaque classe à son implémentation prouvée. En C#, la fonction qui choisit teste les classes connues. En Rust, l'`enum` reste, avec un `From` par type. Une classe écrite à la main en Python ou en C# est refusée à l'appel.
- **Le scellé** garde les fonctions de l'interface avec leurs `property`, pas les implémentations : une promesse plus forte est une proposition prouvée, une plus faible est refusée.
- **Un type n'implémente pas deux interfaces de même nom** venues de deux modules : leurs implémentations porteraient le même nom.
- **Les programmes d'essai** sont dans `tests/interfaces`, leurs réponses dans `tools/answers.json` (`python tools/compare.py`).

## Ce que ça touche

| Partie | Changement |
|---|---|
| Analyseur, arbre, affichage | `interface`, `open`, `implement` ; `x.f(...)` |
| Types | l'interface comme type, la conversion d'un `struct` vers elle, le refus du `match` |
| Preuve | cacher aux appelants la définition d'une fonction d'interface ; complétude de l'interface ; témoin d'un `open` |
| Évaluateur, générateurs | peu pour la vérification (un `enum`), davantage pour une vraie interface C# |
| Sceau, MCP, référence | l'interface comme contrat |

## Les étapes

| Étape | Contenu | Ce qu'on peut faire ensuite |
|---|---|---|
| 1 | Analyse, types, traduction en `enum`, preuve, évaluateur | `quod check` et `quod run` sur des interfaces |
| 2 | Python, C#, Rust ; sceau ; plugin et référence | une version publiée |
| 3 | Lois ; interface dans une implémentation | les règles composées |
| 4 | Une classe C# existante derrière une interface Quod | le code déjà en place |

## Ce qui attend, et pourquoi

- **Les lois** : une promesse entre plusieurs appels, par exemple « une remise garde l'ordre des prix ». Chaque implémentation devra la prouver par un lemme.

  ```rust
  law ordered(self, a: nat, b: nat)
    requires a <= b
    ensures self.price(a) <= self.price(b)
  ```
- **Une remise qui contient d'autres remises** ([note](interfaces-imbriquees.fr.md), `struct Both { first: Rate, second: Rate }`) : un type récursif à travers l'interface, avec une terminaison à prouver. Jusque-là, une implémentation qui contient ou appelle sa propre interface est refusée.
- **Le C# écrit à la main** : il n'est pas prouvé. Ses promesses devraient être contrôlées à chaque appel, et le code généré doit le dire clairement.
