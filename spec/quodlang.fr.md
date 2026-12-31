# Référence de Quod

*[English](quodlang.md) · Français*

> Ceci est la référence de Quod tel qu'il est aujourd'hui (1.9, et ce qui a été ajouté depuis,
> signalé comme tel). `quod reference` affiche sa partie « langage » (en anglais), du
> [Langage](#le-langage) aux backends, et `quod mcp` sert ce même texte aux agents. Les principes sont dans le
> [brouillon du noyau](kernel.fr.md).

## Ce qu'est Quod

Un langage de programmation fait pour être **écrit par des agents d'IA et vérifié par des
machines**. Chaque fonction porte un contrat (`requires`, `ensures`) ; le compilateur prouve avec Z3
que le code le tient, et refuse un contrat qui laisse le résultat ouvert (deux résultats différents
admis pour une même entrée), sauf si cette liberté est déclarée avec `loose`. Les fonctions sont
pures sauf si elles reçoivent une capacité (console, fichiers, horloge, hasard, réseau, autres
programmes). Les contrats peuvent être scellés par une personne, pour qu'un agent puisse changer le
code mais pas les promesses.

## Choix techniques

- Le compilateur est **écrit en Quod** ([selfhost/](../selfhost/)) et compilé en code natif par son
  propre générateur Rust : le `quod` que vous téléchargez est un binaire unique, z3 à côté. Le
  premier compilateur, en F#, est toujours testé et donne les mêmes résultats.
- Solveur : **Z3**, interrogé en **SMT-LIB** via **un processus `z3` persistant** (`push` / `pop`).
  Dans le navigateur, le [bac à sable](https://quod-lang.github.io/quodlang/playground/) exécute le
  même compilateur et Z3 en WebAssembly.
- Cibles : **Python**, **C#** (avec un paquet MSBuild pour les projets .NET) et **Rust**. Chacune
  traduit le programme vérifié ; rien n'est généré d'un programme non prouvé (sauf demande : `--runtime-checks`,
  ou `--skip-proofs` en développement).

## Le langage

### Types

| Type | Sens |
|---|---|
| `int` | entier mathématique, non borné (aucun débordement n'existe en 0.1) |
| `nat` | `int` dont on sait qu'il est `>= 0` ; seul type raffiné de la 0.1 |
| `bool` | `true`, `false` |
| `seq<T>` | séquence finie immuable |
| `map<K, V>`, `set<T>` | dictionnaire et ensemble finis immuables, à clés d'un type ordonné (voir [Dictionnaires et ensembles](#dictionnaires-et-ensembles)) |
| `(T1, T2, ...)` | tuple, composantes `t.0`, `t.1`, ... |

Affecter une expression `int` à un `nat` crée une obligation de preuve.

### Fonctions

```rust
fn nom(p1: T1, p2: T2) -> T
  requires P          // zéro ou plus
  ensures Q           // zéro ou plus ; `result` désigne la valeur renvoyée
  property F          // zéro ou plus, fonctions-expressions seulement : un fait sur la définition
  loose (r1, r2) => L // facultatif : liberté déclarée (pilier 5)
  decreases D         // obligatoire pour les fonctions récursives : un int, un arbre (sa taille), ou `a, b` dans l'ordre
{ corps }
```

Toutes les fonctions sont pures (pas d'entrée-sortie, pas de modification de leurs arguments), sauf celles qui reçoivent une capacité : voir [Capacités](#capacités--la-console).
Plusieurs résultats forment un tuple (`-> (int, int)`, `result.0`).

Deux sortes de corps, distinguées par leur contenu :

- **Fonctions-expressions** : le corps est une seule expression (éventuellement
  `if c { a } else { b }`). Elles sont utilisables dans les contrats, et le vérificateur connaît
  leur définition.
- **Fonctions à instructions** : le corps contient des instructions. Elles ne sont appelables que
  depuis le code, et leurs appelants ne les connaissent que par leur contrat (vérification
  modulaire).

**`property`** (depuis 0.15.1), sur une fonction-expression seulement, énonce un fait sur sa
définition : il est prouvé comme un `ensures`, et les appelants le connaissent, mais il n'a pas à
déterminer le résultat, puisque la définition le fait. C'est la place d'un fait dont un appelant a
besoin et que le solveur ne voit pas seul, typiquement sur une fonction récursive : où s'arrête un
parcours, ou qu'un pas d'une boucle écrite en récursion avance.

```rust
fn skip(s: seq<int>, i: nat) -> nat
  requires i <= len(s)
  property i <= result && result <= len(s)
  decreases len(s) - i
{
  if i < len(s) && s[i] == 0 { skip(s, i + 1) } else { i }
}
```

La même clause écrite `ensures` est un contrat, qui doit déterminer le résultat : elle serait
refusée comme sous-spécifiée. Une fonction à instructions, ou un lemme, n'a pas de `property` : on
ne la connaît que par son contrat. `property` est un mot, pas un mot-clé : une variable peut
s'appeler ainsi.

Un **lemme** est une preuve, pas une fonction : il n'a pas de résultat, son `ensures` est ce qu'il
prouve, et son corps, les étapes de la preuve. Il se vérifie comme une fonction à instructions, et
il est **effacé** du code généré.

```rust
lemma nom(p1: T1, p2: T2)
  requires P          // zéro ou plus
  ensures Q           // ce qu'il prouve (pas de `result`)
  decreases D         // obligatoire pour les lemmes récursifs
{ étapes }            // assert, appels de lemmes, `if` pour séparer les cas ; pas de `return`
```

Une **`spec fn`** (*nouveau en 1.8*) donne un nom à une règle qui dit « pour tout », pour les contrats seulement :

```rust
spec fn all_valid(lines: seq<Line>) -> bool {
  forall i in 0..len(lines): is_line(lines[i])
}

fn add_up(lines: seq<Line>) -> int
  requires all_valid(lines)
  ensures result == gross(lines, len(lines))
```

- Son corps est une seule expression, un `bool`, et peut contenir `forall` et `exists`, et appeler d'autres `spec fn`. Elle
  n'est pas récursive.
- On l'appelle dans un contrat, un invariant, un `assert`, un lemme ou une autre `spec fn`. L'appeler depuis du code est une
  erreur, et rien n'est généré pour elle.
- Chaque appel se prouve comme si son corps était écrit à la place : nommer une règle ne change rien pour le solveur. Une
  fonction ordinaire sous un `forall` peut lui cacher que le contrat détermine le résultat.
- Elle peut avoir un `requires`, prouvé à chaque appel, et un `property` ; pas d'`ensures`.
- Un contrat scellé enregistre les `spec fn` qu'il appelle, comme les autres fonctions. `spec` est un mot, pas un mot-clé.

### Instructions

```rust
let x: T = e;          // liaison immuable (type facultatif s'il se déduit)
let mut y = e;         // variable locale mutable
y = e;                 // affectation d'une variable mutable
if c { ... } else { ... }
while c
  invariant I          // un ou plusieurs
  decreases D          // obligatoire
{ ... }
assert P;              // indication de preuve, vérifiée
nom_lemme(a, b);       // appel de lemme : une étape de preuve, effacée du code généré
return e;              // ou une expression finale à la fin du corps
```

### Expressions

- Littéraux : entiers, `true`, `false`, `[a, b, c]`, `[]` (typé par le contexte), tuples `(a, b)`.
- Arithmétique : `+ - *`, et `/`, `%` avec preuve que le diviseur est non nul. **La division est
  euclidienne** (le reste est toujours `>= 0`), comme en SMT-LIB ; le backend Python émet une
  fonction d'aide, car le `//` de Python arrondit différemment pour les diviseurs négatifs.
- Comparaisons `== != < <= > >=`, qui s'enchaînent (`0 <= i < n`), logique `&& || !`, implications
  `==>` `<==>`, conditionnelle `if c { a } else { b }` (une expression, `else if` permis).
- Séquences : `s[i]` (avec preuve que `0 <= i < len(s)`), `len(s)`, tranches `s[a..b]`, `s[a..]`,
  `s[..b]` (de `a` inclus à `b` exclu, avec preuve des bornes), concaténation `s + t`, égalité
  `s == t` (même longueur, mêmes éléments).
- Appels d'autres fonctions (avec preuve de leurs `requires`).
- Dans les contrats et assertions : `result`, et des quantificateurs bornés
  `forall i in a..b: P`, `exists i in a..b: P` (`a` inclus, `b` exclu).

### Structures, énumérations et génériques

Depuis la 0.3, un programme peut nommer ses données.

```rust
enum Decision {
  Accepted(int),
  Rejected(string),
  ToReview,
}

struct Field {
  name: string,
  confidence: i32,
}

fn decide(f: Field, threshold: i32) -> Decision
  ensures match result {
    Accepted(c) => c == f.confidence && c >= threshold && c >= 0,
    Rejected(_) => f.confidence < 0,
    ToReview => 0 <= f.confidence && f.confidence < threshold,
  }
{
  if f.confidence < 0 {
    Rejected("invalid: " + f.name)
  } else {
    if f.confidence >= threshold { Accepted(f.confidence) } else { ToReview }
  }
}
```

- Les champs d'un cas peuvent être nommés, `Accepted(value: int)`, pour qui les lit hors de Quod ; dans un `match`, ils se donnent dans l'ordre. Une valeur se construit comme un appel, dans l'ordre de ses champs : `Field("total", 80)`, `Accepted(3)`. Un cas sans champ est son nom : `ToReview`. Les champs d'un `struct` se lisent avec `f.name`, ceux d'un `enum` avec `match`.
- **`f with { nom: v, ... }` est `f` avec ces champs changés** (depuis 1.0) : `p with { x: p.x + 1 }` est `Point(p.x + 1, p.y)`, les autres champs gardés. Il nomme au moins un champ, chacun une fois ; la valeur a le type de `f`, et `f` est calculé une fois. Il marche aussi dans les contrats : `ensures result == st with { count: st.count + 1 }`. `with` n'est un mot qu'ici : une variable peut encore porter ce nom.
- **`match` couvre tous les cas :** un cas oublié est une erreur de compilation qui le nomme. `_` couvre ceux qui ne sont pas nommés avant lui, et vient en dernier. Un nouveau cas y tombe alors sans bruit : dans un contrat, nommez-les plutôt.
- **`match` est une expression, ou une instruction** (depuis 0.15) : quand les cas sont des blocs, `match` est une instruction, dans une fonction à instructions ou un lemme. Un bloc peut contenir des `let`, des affectations, des appels de lemmes et des `return`, et finir par la valeur de la fonction quand le `match` termine le corps. Dès que le premier cas est un bloc, tous le sont ; un bloc peut être vide, `Leaf => {}`. La valeur filtrée est calculée une fois.

  ```rust
  match t {
    Leaf => {}
    Node(l, _, r) => {
      mirror_sum(l);
      mirror_sum(r);
    }
  }
  ```
- `==` compare par valeur.
- **Types récursifs** (depuis la 0.14) : un type peut se contenir, ou contenir un autre type qui le contient en retour : `enum Tree { Leaf, Node(Tree, int, Tree) }`, `struct Rose { value: int, kids: seq<Rose> }`, un `Expr` et un `Stmt` qui se contiennent l'un l'autre, un générique `enum List<T> { Nil, Cons(T, List<T>) }`. Un type doit avoir une valeur qui se termine : un cas sans lui-même, ou une séquence de lui-même, qui peut être vide (`enum E { A(E) }` est refusé, et le message le dit). Un générique se contient avec les mêmes arguments de type (`Deep<seq<T>>` dans `Deep<T>` demanderait des copies sans fin, et est refusé).
- **Une récursion sur un arbre fait décroître l'arbre :** `decreases t`, où `t` est une struct ou un enum, mesure sa taille ; une valeur que `t` contient (un champ atteint par `match`, un élément d'une séquence qu'il contient) est plus petite. Une valeur reconstruite (`f(Node(l, v, r))` dans `f(Node(l, v, r))`) ne l'est pas.
- **Une mesure en plusieurs parties**, `decreases a, b`, se compare dans l'ordre, comme les mots d'un dictionnaire : un appel la fait décroître s'il rend `a` plus petit, ou garde `a` et rend `b` plus petit. Une fonction qui a moins de parties compte comme plus grande quand les parties communes sont égales. C'est ainsi qu'on parcourt un arbre dont les enfants sont une séquence : `total(r)` décroît sur `r` et appelle `forest(r, 0)`, qui décroît sur `r, len(r.kids) - i` et appelle `total(r.kids[i])` et `forest(r, i + 1)`. Une boucle a une seule mesure.
- **Un lemme par induction sur un arbre** sépare les cas avec une instruction `match`, et s'appelle sur les parties que chaque cas nomme : `match t { Leaf => {} Node(l, _, r) => { mirror_sum(l); mirror_sum(r); } }` (voir `examples/trees.quod`). Ce qu'un type promet (un champ `nat` est `>= 0`) est connu un niveau plus bas, et de nouveau à chaque niveau qu'un `match` atteint.
- **Génériques :** `enum Option<T>`, `fn first<T>(xs: seq<T>) -> option.Option<T>`. Chaque usage fait une copie pour ses types, vérifiée et prouvée comme toute fonction : **une fonction générique n'est prouvée que pour les types où elle sert.** Les types viennent des arguments ou de ce qui est attendu ; si rien ne les dit, donnez son type à une variable. `T` n'a pas de contrainte.
- `import option` donne `Option<T>` (`None`, `Some`) et `Result<T, E>` (`Ok`, `Err`), `is_some`, `value_or`, `is_ok`.
- **Entre modules :** `fields.Candidate`, `fields.Candidate("a", 1)`, `option.None`. Dans un `match`, le type est connu, donc un cas s'écrit par son nom court : `Some(x)`.
- **En Python,** des `dataclass` figées, qui contrôlent ce que les types de leurs champs promettent à leur construction ; une copie de générique a ses propres noms, comme `Option__int_Some`.
- **En C#,** des classes immuables égales par valeur (`IEquatable<T>`, `==`, et un hachage sur ce qu'elles contiennent), qui copient les listes reçues et exposent des vues non convertibles. Un `enum` a une méthode `Match` avec une fonction par cas, qui donne à l'appelant l'exhaustivité de `match`. Imbriquées dans la classe du module : `Rules.Field`, et pour un `enum` une classe abstraite avec une classe `sealed` par cas : `Rules.Decision.Accepted`, dont les champs sont `Value`, ou `F0`, `F1` s'ils n'ont pas de nom. Deux soulignés de suite sont réservés au compilateur. Une copie de générique est une classe à part, `Option.Option_int`, et non un générique C#. Une fonction dont le nom serait celui d'un type reçoit `Of` : `level` à côté de `Level` donne `LevelOf`.
- **En Rust,** des structs et des enums qui dérivent `Clone`, `Eq`, `Ord` et `Hash` (l'ordre d'un enum est celui de Quod : par les noms de ses cas) ; un champ qui contient son propre type est partagé (un `Rc`). Un paramètre est emprunté (`&T`), et une valeur que rien d'autre ne tient est modifiée sur place : une variable locale que Quod reconstruit (`r = r + [x]`) n'est pas recopiée.

### Interfaces

Depuis la 1.4, une interface est un contrat que plusieurs types tiennent.

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base
}

struct Reduced { percent: nat }
struct Capped { off: nat, floor: nat }

implement Rate for Reduced {
  fn price(self, base: nat) -> nat {
    if self.percent >= 100 { 0 } else { base - base * self.percent / 100 }
  }
}

implement Rate for Capped {
  fn price(self, base: nat) -> nat {
    if base <= self.floor { base } else if base - self.off < self.floor { self.floor } else { base - self.off }
  }
}

fn saved(rate: Rate, base: nat) -> nat
  ensures result + rate.price(base) == base
{
  base - rate.price(base)
}
```

- **L'interface promet, l'implémentation prouve.** Chaque fonction de `implement Rate for Reduced` est prouvée contre les clauses de l'interface ; elle peut en ajouter. Une remise qui augmenterait un prix serait refusée, avec le prix qui le montre : `Reduced.price` ne tient pas `property #1`, promise par l'interface `Rate`.
- **L'appelant connaît la promesse, et rien d'autre.** `saved` est prouvée à partir de `result <= base`, quelle que soit la remise : son résultat est un `nat` parce qu'aucune remise n'augmente le prix. La preuve ne regarde pas les implémentations, et un `match` sur une interface est refusé : une nouvelle implémentation ne casse aucune preuve ailleurs.
- **Fermée, sauf si elle dit `open`.** Le contrat d'une fonction d'interface doit déterminer son résultat, comme tout contrat : toutes les implémentations donnent alors la même réponse, chacune à sa façon. `open fn` laisse le résultat à chaque implémentation, dans ce que l'interface promet, qui s'écrit avec `property`. `quod check` montre deux résultats que la promesse accepte, pour qu'une personne juge si elle en dit assez.
- `self` est la valeur ; les fonctions s'appellent `rate.price(base)`, sur une interface ou sur un type qui l'implémente. Elles sont pures. Une implémentation ne demande pas plus à l'appelant que l'interface : les `requires` sont ceux de l'interface.
- Une structure ou une énumération non générique implémente une interface, dans son module, dans celui de l'interface ou dans un autre. Elle peut en implémenter plusieurs. Là où une interface est attendue, sa valeur se donne telle quelle : `saved(Reduced(10), 100)`. Une interface est un type comme un autre : `seq<Rate>` contient des remises de plusieurs sortes, et celle qui répond est choisie à l'exécution.
- **Les types se composent, ils n'héritent pas** : un type n'a pas de parent, et ce qu'il partage avec un autre est une promesse.
- **En Python,** une interface est une classe dont les fonctions sont les méthodes, et dont héritent les types qui l'implémentent : `Reduced(10).price(100)`, `isinstance(r, Rate)`. Une classe écrite en Python qui en hérite est refusée à l'usage (`TypeError`) : rien n'a prouvé ses promesses.
- **En C#,** une interface C#, `IRate`, que les classes implémentent : `IRate r = new Reduced(10); r.Price(100)`. Une méthode dont le nom est déjà celui d'un champ ou d'une autre interface s'atteint par l'interface. Une classe écrite en C# est refusée quand le code de Quod l'appelle (`ArgumentException`).
- **En Rust,** une énumération avec un cas par implémentation, ses fonctions comme méthodes, et un `From` par type : `Rate::from(reduced).price(100)`.

**Lois** (depuis la 1.5). Une `property` parle d'un appel ; une loi en relie plusieurs : une remise garde l'ordre des prix, une comparaison est transitive. Elle s'écrit dans l'interface comme un lemme sans corps :

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base

  law ordered(self, a: nat, b: nat)
    requires a <= b
    ensures self.price(a) <= self.price(b)
}

lemma kept_order(r: Rate, xs: seq<nat>, i: nat, j: nat)
  requires (forall p in 0..len(xs): forall q in 0..len(xs): p <= q ==> xs[p] <= xs[q]) && i <= j && j < len(xs)
  ensures r.price(xs[i]) <= r.price(xs[j])
{
  r.ordered(xs[i], xs[j]);
}
```

- **Chaque implémentation prouve la loi**, le plus souvent sans rien écrire : le solveur prouve `Reduced.ordered` à partir de la définition de `Reduced.price`. Quand il n'y arrive pas, l'implémentation écrit la preuve, comme le corps d'un lemme : `law ordered(self, a: nat, b: nat) { ... }`, sans clause à elle. Une implémentation qui casse la loi est refusée, avec les entrées qui le montrent.
- **Un appelant appelle la loi** comme une étape de preuve, `r.ordered(x, y);`, et connaît son `ensures` pour ces arguments. Une loi ne s'applique pas sans appel : un fait vrai partout fait chercher un solveur sans fin. Quand une preuve échoue faute d'un fait sur une interface, le message nomme les lois qui peuvent le donner.
- **Personne ne prouve une loi par elle-même** (*depuis la 1.13*). Une implémentation d'une interface qui n'a que des lois en nomme au moins une, comme `law ordered(self, a: nat, b: nat) { }` : vide, elle est refusée. La preuve d'une loi n'appelle pas la loi à travers l'interface, directement ou non.
- Une loi n'a que des `requires` et des `ensures`, et parle d'un seul `self`. C'est une preuve : aucun code n'est généré pour elle. Une interface scellée garde ses lois : une loi est enregistrée dans `contracts.lock` avec les fonctions de l'interface, et la changer demande une personne.

### Entiers bornés

Depuis la 0.3, `i32` et `i64` contiennent ce qui tient sur 32 et 64 bits. `int` reste le défaut : c'est un entier mathématique, et rien ne peut y déborder.

```rust
fn midpoint(lo: i32, hi: i32) -> i32
  requires 0 <= lo && lo <= hi
  ensures result == lo + (hi - lo) / 2
{
  lo + (hi - lo) / 2   // lo + hi serait refusé : la somme peut sortir de i32
}
```

- **Dans le code,** chaque `+ - * / %` et `-` unaire sur des opérandes bornés a une obligation : le résultat tient. Ce n'est ni un débordement silencieux ni une exception, mais une preuve non tenue, avec son contre-exemple.
- **Dans les contrats, les invariants et les assertions, le calcul est mathématique :** `ensures result == a + b` dit ce qu'il dit, sans débordement possible.
- **Ce qui élargit est implicite et exact :** `i32` vers `i64`, vers `int`. Ce qui rétrécit s'écrit, et doit être prouvé : `to_i32(x)`, `to_i64(x)`. Un littéral prend le type que son contexte attend, s'il tient.
- Sous une séquence ou un tuple, il n'y a pas de conversion : une `seq<i32>` n'est pas une `seq<int>`.
- Une opération entre un entier borné et un `int` ou un `nat` se fait en `int`. `len(xs)` reste un `nat`, sans borne : `to_i32(len(xs))` demande `requires len(xs) <= 2147483647`, contrôlé à la frontière publique.
- **Pour C#, préférez `i32` et `i64`.** Le `int` et le `nat` de Quod sont des entiers mathématiques ; en C# ce sont un `long`, calculé en `checked` : au-delà d'environ 9,2e18 une opération lève `OverflowException`, jamais un résultat faux, mais la preuve ne l'avait pas prévu. Avec `i32` et `i64`, le vérificateur prouve qu'aucune opération ne sort des bornes (`discount * net` est refusé tant que `net` n'est pas borné). `i32` est le `int` de C#, et `i64` son `long`.
- **En Rust,** `int` et `nat` sont un `i64` calculé avec des opérations vérifiées (un dépassement provoque une panique), ou avec `--int big` un `Int` exact du runtime généré ; `i32` et `i64` sont natifs, leurs bornes prouvées (vérifiées avec `--runtime-checks` dans ce qui n'a pas été prouvé, car Rust boucle en release).
- `/` et `%` sont euclidiens, comme pour `int`, dans tous les backends.
- En Python, un paramètre est contrôlé contre ses bornes à la frontière publique ; les éléments d'une liste seulement avec `--check-requires all`, ce que dit la docstring. En C#, ce sont des `int` et des `long`. Un `struct` ou un cas contrôle tout ce qu'il contient à sa construction, en profondeur.

### Caractères et chaînes

Depuis la 0.3, `char` est une valeur scalaire Unicode, et `string` est `seq<char>` : `len`, l'indice, les tranches, `+`, `==` et les quantificateurs s'y appliquent comme à toute séquence.

- Un littéral s'écrit `'a'` ou `"texte"`, avec les échappements `\n \t \r \0 \\ \' \" \u{1F600}`.
- `len(s)` compte les valeurs scalaires : un emoji vaut 1, une lettre avec un accent combinant vaut 2. Rien n'est normalisé et rien ne dépend d'une locale : normalisez avant la frontière.
- `char` n'est pas un entier. `'a' + 1` est une erreur de type. `code(c)` donne son numéro, et `char_of(n)` le caractère, avec l'obligation que `n` soit une valeur scalaire (0 à 10FFFF, hors D800 à DFFF). Deux `char` se comparent avec `<` par leurs valeurs scalaires.
- `import strings` donne la bibliothèque standard, écrite en Quod et prouvée avec votre programme : `is_digit`, `is_space`, `is_letter` (ASCII), `starts_with`, `ends_with`, `occurs_at`, `find`, `trim`, `split`, `join`, `all_digits`, `is_int`, `parse_int`, `int_to_string`. Un fichier local `strings.quod` la masque, avec un avertissement. Aux bords : `all_digits("")` est vrai (aucun caractère qui ne soit pas un chiffre), donc un champ qui doit tenir un nombre demande aussi `len(s) > 0` (`is_int("")` est faux) ; `split("a;b;", ';')` vaut `["a", "b", ""]`, avec une dernière partie vide, et `split("", ';')` vaut `[""]` ; `trim` retire aussi un `
`, donc les lignes d'un fichier écrit sous Windows, coupées à `'
'`, se lisent une fois rognées. `quod run` calcule `split` et `join` par des boucles (leur `run_by`) : ils prennent un texte de toute longueur.
- En Python, une chaîne est un `str` et un `char` un `str` d'un caractère. En C#, une chaîne est un `string` et un `char` un `int`, sa valeur scalaire. Les deux refusent un surrogate isolé à la frontière.
- En Rust, une chaîne est une suite de caractères (`quod_rt::Seq<char>`) et un `char` un `char`. Les capacités existent aussi en Rust (`console::Console::new()`, `files::Files::new(racine)`, `clock::Clock::new()`, `rand::Rand::new()`, `net::Net::new(&["api.example.com"])`, chacune avec un moyen de lui donner ce dont un test a besoin) ; le réseau demande `ureq = "2"` dans le `Cargo.toml` de la crate.

- **Une longue entrée :** une fonction qui finit par s'appeler elle-même s'exécute en boucle, quelle que soit la longueur. Sinon, la profondeur d'une récursion suit son entrée. Pour ce cas, `run_by` : les contrats lisent une définition par récursion, et le code exécute une boucle prouvée égale. La boucle ne peut pas exiger plus que la fonction qu'elle exécute, ni la rappeler.

```rust
fn total(xs: seq<int>) -> int
  run_by total_loop
{
  total_upto(xs, len(xs))
}

fn total_loop(xs: seq<int>) -> int
  ensures result == total(xs)
{
  ...
}
```

### Dictionnaires et ensembles

`map<K, V>` et `set<T>` sont finis et immuables, égaux quand ils contiennent les mêmes entrées, quel que soit l'ordre de construction. **Les clés et les éléments sont d'un type ordonné** : `int`, `nat`, `i32`, `i64`, `char`, `bool`, `string`, et les tuples, structures et énumérations faits de ceux-là. Les valeurs sont de n'importe quel type.

```rust
fn price(tariffs: map<string, i64>, code: string) -> i64
  requires code in tariffs
  ensures result == tariffs[code]
{ tariffs[code] }
```

- **Construire :** `map_of([(k1, v1), (k2, v2)])` et `set_of([a, b])` prennent une liste écrite sur place (une paire plus tardive l'emporte sur une plus ancienne de même clé). Les vides sont `map_of([])` et `set_of([])`, dont le type vient de l'endroit où ils servent (`let mut m: map<string, nat> = map_of([]);`). Un plus grand se construit avec `put` et `add`.
- **Lire :** `m[k]` exige `k in m`, une obligation comme un indice dans les bornes. `k in m` et `x in s` sont des booléens. `len(m)` et `len(s)` donnent le nombre d'entrées.
- **Changer** (une valeur nouvelle, jamais un changement sur place pour ce que voit un programme) : `put(m, k, v)`, `remove(m, k)`, `add(s, x)`, `remove(s, x)`, `keys(m)` (un `set<K>`), et `union`, `inter`, `diff` et `subset` pour deux ensembles.
- **Parcourir :** `sorted(s)` et `sorted_keys(m)` donnent une `seq` par ordre croissant, chaque élément une fois ; une boucle la parcourt avec un indice. L'ordre est celui des valeurs pour les nombres et les `char`, `false` avant `true`, pour les chaînes celui des valeurs scalaires l'une après l'autre, et pour les tuples et structures champ par champ. Une énumération peut être une clé mais n'est pas triée. Il n'y a pas d'autre parcours : aucun résultat ne dépend de l'ordre d'insertion ou d'un hachage. Pour les nombres et les caractères le solveur connaît l'ordre ; pour les chaînes et les booléens un programme ne peut pas les comparer, un contrat ne peut donc pas s'y appuyer.
- **Quantifier** sur les éléments d'un ensemble dans un contrat : `forall x in s: ...`, `exists x in s: ...` (pour un dictionnaire, `keys(m)`).
- **Preuve :** le solveur connaît un dictionnaire par `has`, `get` et sa taille, comme il connaît une séquence par `len` et `nth`. La taille d'un `put` et d'un `remove` est exacte, et `len(union(a, b)) + len(inter(a, b)) == len(a) + len(b)` et `len(diff(a, b)) == len(a) - len(inter(a, b))` valent.
- **Complétude :** deux dictionnaires diffèrent par une clé ou par la valeur d'une clé ; un contrat sur un résultat dictionnaire se contrôle comme les autres.
- **Coût :** `m = put(m, k, v)` et `s = add(s, x)` sur une locale que rien d'autre ne voit la changent sur place, de sorte qu'une boucle qui construit un dictionnaire est linéaire.
- **Bibliothèque :** `import maps` donne `maps.get_or(m, k, other)`, `maps.count_up(m, k)` (un de plus pour une clé, 1 si elle n'y était pas) et `maps.merge(a, b)` (les entrées des deux, `b` l'emportant), écrites en Quod et prouvées avec le programme, comme `strings` et `option`.
- **Python :** un `dict` et un `frozenset` (un ensemble local construit dans une boucle est un `set` entre-temps) ; un appelant Python passe un `dict`, et n'importe quel itérable pour un ensemble.
- **C# :** `IReadOnlyDictionary<K, V>` et `HashSet<T>` ; une clé chaîne est un `string` C#. Pour l'instant clés et éléments sont des entiers, booléens, chaînes, tuples de nombres et de booléens, structures et énumérations ; les valeurs des entiers, booléens, chaînes (un `string` C# dans le dictionnaire, comme une clé), listes de nombres ou de booléens, tuples de nombres et de booléens, structures, énumérations, dictionnaires ou ensembles. `sorted` est généré pour les nombres, booléens, chaînes et tuples de nombres et de booléens, pas encore pour les structures. Tout le reste (un `char`, une liste de chaînes ou de listes), et une structure ou énumération qui contient un dictionnaire ou un ensemble, est refusé par Quod quand il génère le C#. Un appelant ne doit pas modifier un dictionnaire ou un ensemble qu'il a passé.

### Capacités : la console

*Nouveau en 0.6 (étapes 1 et 2 de [la note de conception](../docs/design/capacites.fr.md)) : écrire et lire des lignes.* Une fonction est pure tant qu'elle ne reçoit pas de capacité. `import console` donne le type `console.Console` et deux opérations : `console.say(c, ligne)` écrit la ligne et rend la `Console` suivante ; `console.read_line(c)` rend une paire, la `Console` suivante et une `option.Option<string>` (`None` quand il n'y a plus rien à lire).

```
import console

fn greet(c: console.Console, name: string) -> console.Console
  ensures console.written(result) == console.written(c) + ["hello, " + name]
  ensures console.pending(result) == console.pending(c)
{
  console.say(c, "hello, " + name)
}
```

- **Le modèle.** Dans un contrat, `console.written(c)` est la `seq<string>` des lignes écrites jusqu'ici et `console.pending(c)` celles qui restent à lire (ce que donne celui qui exécute le programme n'est pas connu : c'est une séquence quelconque). `console.say(c, ligne)` a pour contrat `written(result) == written(c) + [ligne]` et ne touche pas `pending` ; `console.read_line(c)` rend `None` et ne change rien quand `pending(c)` est vide, et sinon `Some(pending(c)[0])` avec `pending(result) == pending(c)[1..]`. Les preuves reposent sur ce modèle ; la vraie console (un flux) n'est pas vérifiée, pas plus que l'hôte. **Un contrat doit aussi dire ce qu'il fait de `pending`** : celui qui ne le dit pas laisse deux résultats possibles, et le contrôle de complétude le signale.
- **La sortie d'erreur.** *Nouveau dans la 1.3.* `console.say_error(c, ligne)` écrit la ligne sur la sortie d'erreur (des messages pour celui qui exécute le programme : un mode d'emploi, un avertissement) et rend la `Console` suivante. Cette sortie **n'est pas dans le modèle** : `written` et `pending` restent tels quels, et un contrat ne peut rien en dire.
- **Sans attendre.** *Nouveau dans la 1.3.* `console.ready(c)` rend la paire de la `Console` suivante et d'un `bool` : `read_line` répondrait-il tout de suite, parce qu'une ligne est là ou que l'entrée est finie ? Il n'attend pas et ne lit rien, pour un programme qui a autre chose à faire pendant ce temps. `written` et `pending` restent tels quels ; les preuves ne savent rien de la réponse, donc une fonction qui la rend déclare sa liberté avec `loose`.
- **Une `Console` s'utilise une fois.** `let d = console.say(c, "a")` consomme `c` ; nommer `c` de nouveau est une erreur. Chaque branche d'un `if` ou d'un `match` peut l'utiliser ; une boucle qui utilise une console termine chaque tour en affectant celle qu'elle a obtenue (`d = console.say(d, ...)`).
- **Un programme ne peut ni construire une `Console`, ni lire son modèle (`written`, `pending`) dans le code, ni en garder une dans une séquence, un dictionnaire, un ensemble, un champ ou un argument de type.** Il en reçoit une, et la transmet ou la rend (seule ou dans un tuple). Une fonction qui n'a pas de `Console` parmi ses paramètres ne peut pas écrire.
- **`quod run fichier.quod [--function NOM]`** vérifie le fichier, puis exécute `main(c: console.Console) -> console.Console` avec l'évaluateur et affiche chaque ligne au moment où elle est écrite (une exécution qui s'arrête, ou qui attend le réseau, a montré ce qu'elle avait écrit). Comme `quod build`, il prouve tout le programme à chaque fois, sans lire les preuves retenues par un `quod check` précédent : ce qui s'exécute vient d'une preuve faite maintenant. Si la preuve ne finit pas dans le budget (300 s par défaut), le programme n'est pas exécuté : `quod run fichier.quod --budget 0` lève la limite. Ce que le programme lit est l'entrée standard, prise en entier avant le début de l'exécution (rien si c'est un terminal). *Nouveau dans la 1.3 :* `main` peut prendre les arguments de la ligne de commande en premier paramètre, `args: seq<string>` (`quod run fichier.quod -- a b` : ce qui suit `--` appartient au programme, options comprises), et peut rendre un `int` en dernier, le code de sortie (`fn main(args: seq<string>, c: console.Console) -> (console.Console, int)` ; `fn main(args: seq<string>) -> int` aussi) ; sans lui, le code de sortie est 0. `quod_run` du serveur MCP prend une console sous forme du tableau des lignes déjà écrites (`[]`), ou de `{"written": [...], "input": [...]}` pour donner des lignes à lire, et rend les lignes écrites.
- **`quod run fichier.quod --function NOM -- VALEURS`** (*nouveau en 1.6*) appelle une fonction qui ne prend aucune capacité, avec une valeur par paramètre, et affiche ce qu'elle rend : `quod run delivery.quod --function delivery_fee -- 3000` affiche `490`. Les valeurs s'écrivent comme en Quod, c'est-à-dire comme un contre-exemple les montre : `-5`, `true`, `[1, 2]`, `(1, true)`, `Gold`, `User("Ana", Gold)`, `option.Some(3)`, `map_of([(1, 2)])`, `set_of([1, 2])`. Un paramètre de type `string` prend l'argument tel quel, sans guillemets. Le programme est d'abord prouvé, comme pour toute exécution ; des valeurs qui rompent un `requires`, ou qui ne sont pas de leur type, sont refusées avec la raison (code de sortie 2). Une valeur avec des guillemets doubles se met entre apostrophes dans le terminal ; Windows PowerShell 5 veut en plus chaque guillemet double écrit `\"`. Un `main` qui s'exécute comme un programme le reste.
- **Python :** `console.Console()` utilise la sortie, l'entrée et la sortie d'erreur standard, `console.Console(flux, source, erreurs)` n'importe quels flux texte ; `console.say`, `console.say_error`, `console.ready` et `console.read_line` rendent le même objet (et les deux derniers la paire). **C# :** `new ConsoleModule.Console()`, ou `new ConsoleModule.Console(textWriter, textReader)`, ou `new ConsoleModule.Console(textWriter, textReader, errorWriter)` ; `ConsoleModule.Say`, `ConsoleModule.SayError`, `ConsoleModule.Ready` et `ConsoleModule.ReadLine` rendent le même objet (les deux derniers la paire, avec une `Option.Option_string`). **Rust :** `console::Console::new()`, `Console::with(out, input)` ou `Console::with_error(out, input, err)`.

### Capacités : les fichiers

*Nouveau après la 0.6 (étape 3 de [la note de conception](../docs/design/capacites.fr.md)).* `import files` donne le type `files.Files` et trois opérations, dont chacune rend le `Files` suivant, comme `console.say` :

```
import files
import option

fn copy(f: files.Files, from: string, to: string) -> files.Files
  requires from != to
  ensures from in files.contents(f) ==> files.contents(result) == put(files.contents(f), to, files.contents(f)[from])
  ensures !(from in files.contents(f)) ==> files.contents(result) == files.contents(f)
{
  let r = files.read_file(f, from);
  let g = r.0;
  match r.1 {
    None => g,
    Some(text) => files.write_file(g, to, text),
  }
}
```

- **Le modèle.** Dans un contrat, `files.contents(f)` est une `map<string, string>` du chemin vers le texte. `files.read_file(f, chemin)` rend le `Files` suivant et une `option.Option<string>` : `Some(contents(f)[chemin])` si le chemin est dans la table, `None` sinon, et les fichiers ne changent pas. `files.write_file(f, chemin, texte)` a pour contrat `contents(result) == put(contents(f), chemin, texte)`. `files.delete_file(f, chemin)` a pour contrat `contents(result) == remove(contents(f), chemin)`. Pour un fichier dont le programme peut se passer, comme un cache, `files.try_read`, `files.try_write` et `files.try_delete` font la même chose sans arrêter le programme quand le disque refuse : `try_read(f, chemin)` rend `None` aussi pour un fichier illisible, et `try_write(f, chemin, texte)` et `try_delete(f, chemin)` rendent `(Files, bool)` : `true` et le changement fait, ou `false` et les fichiers tels qu'ils étaient. `files.list_files(f, dossier)` rend les noms des fichiers qui sont directement dans `dossier` (`""` pour la racine, sans `/` à la fin), dans l'ordre croissant : le chemin de chacun est `dossier + "/" + nom`. Ce que les fichiers contiennent au début du programme n'est pas connu : c'est une table quelconque.
- **Les mêmes règles que pour la console.** Un `Files` s'utilise une fois, un programme ne peut pas en construire, ni le lire dans le code (`files.contents` est pour les contrats), ni en garder dans une séquence, un dictionnaire, un ensemble, un champ ou un argument de type. Une fonction qui n'a pas de `Files` parmi ses paramètres ne peut toucher aucun fichier. Un contrat doit dire ce que deviennent les fichiers, sinon le contrôle de complétude signale deux résultats possibles.
- **Enraciné.** Le vrai `Files` est enraciné dans un dossier choisi par celui qui exécute le programme (Python : `files.Files(racine)` ; C# : `new FilesModule.Files(racine)` ; `quod run --files DOSSIER`). Un chemin vide, absolu ou qui sort de la racine (`..`) est refusé : `ValueError` en Python, `ArgumentException` en C#. Un hôte qui confie tout le disque au programme (un compilateur reçoit des chemins absolus) en fait un sans racine : `files.Files.unrooted()` en Python, `FilesModule.Files.Unrooted()` en C#, `files::Files::unrooted()` en Rust. Ce choix est celui de l'hôte : un programme ne peut pas le faire, et `quod run` ne le fait pas. Le texte est de l'UTF-8, lu et écrit sans changer ses fins de ligne.
- **Ce que le modèle laisse de côté.** Lire ou écrire un fichier peut échouer là où le modèle ne le peut pas (droits, disque plein, chemin qui est un dossier, fichier qui n'est pas de l'UTF-8) : le code généré lève alors une erreur, qui est hors de ce qui est prouvé. Le modèle n'a ni dossiers, ni droits, ni autre programme qui change les fichiers en même temps. Il prend aussi deux écritures d'un chemin (`a/b` et `a/./b`) pour deux fichiers : un programme doit s'en tenir à une.
- **`quod run fichier.quod --files DOSSIER`** charge les fichiers de `DOSSIER` (au plus 1000 fichiers de 1 Mo, tous en UTF-8) dans le modèle, exécute `main(c: console.Console, f: files.Files) -> (console.Console, files.Files)` (des capacités quelconques en entrée, les mêmes en sortie, en tuple quand il y en a plusieurs), puis écrit dans `DOSSIER` ce que le programme a changé ou supprimé, à la fin. `quod_run` du serveur MCP prend un `Files` sous forme d'un objet du chemin vers le texte (`{}` pour aucun) et rend les fichiers obtenus.
- **C# :** `FilesModule.ReadFile`, `WriteFile` et `DeleteFile` rendent le même objet (`ReadFile` la paire, avec une `Option.Option_string`).

### Capacités : l'horloge et le hasard

*Nouveau en 0.8.* `import clock` donne le type `clock.Clock`, `import rand` le type `rand.Rand`. Ce sont des capacités comme la console : une fonction qui n'en a aucune parmi ses paramètres ne peut ni lire l'heure ni tirer un nombre, et chacune s'utilise une fois, ne peut pas être construite par un programme, ni gardée dans une séquence, une table, un ensemble, un champ ou un argument de type.

```rust
import clock
import rand

fn roll(r: rand.Rand) -> (rand.Rand, int)
  ensures 1 <= result.1 <= 6
  loose (a, b) => true
{
  let d = rand.below(r, 6);
  (d.0, d.1 + 1)
}

fn elapsed(k: clock.Clock) -> (clock.Clock, int)
  ensures result.1 >= 0          // prouvé : l'horloge ne recule pas
  loose (a, b) => true
{
  let a = clock.ticks(k);
  let b = clock.ticks(a.0);
  (b.0, b.1 - a.1)
}
```

- **Ce qu'un contrat peut supposer.** `rand.below(r, n)` exige `n > 0` et rend le même `Rand` et un entier de `0` à `n - 1` : on ne sait rien d'autre du tirage. `clock.ticks(c)` rend une lecture d'une horloge monotone, en millisecondes depuis une origine que personne ne connaît, et la `Clock` suivante ; dans un contrat, `clock.last(c)` est la dernière lecture, et `ticks` rend une lecture qui n'est pas inférieure : la différence de deux lectures n'est jamais négative, et c'est tout. `clock.unix(c)` rend la date et l'heure en secondes depuis le 1er janvier 1970 (UTC), dont on ne sait rien (une horloge murale peut être remise en arrière), et laisse `clock.last` inchangé. Les preuves n'utilisent que ces contrats, pas les corps du modèle.
- **Chaque appel a son résultat** (*depuis la 1.13*). Deux tirages sont deux nombres, même à partir du même `Rand` : une preuve ne les prend jamais pour un seul. Il en va de même pour une fonction à vous qui reçoit une capacité et dont le contrat est `loose`. Jusqu'à la 1.12, un programme pouvait être vérifié parce que deux tirages, ou deux lectures, étaient tenus pour égaux.
- **La liberté se déclare.** Ce qu'un tirage ou une lecture donne n'est pas déterminé par les entrées : une fonction qui le rend, ou qui en dépend, a un contrat que deux résultats satisfont, et le contrôle de complétude le refuse sauf si elle est déclarée `loose`. Pour une fonction qui reçoit une `Clock` ou un `Rand`, `loose (a, b) => true` est la bonne déclaration, et l'avertissement qu'elle accepte tous les résultats n'est pas donné.
- **Ce que le modèle laisse de côté.** L'hypothèse que l'horloge ne recule pas est celle que les preuves ajoutent à celles de l'hôte : le code généré la garantit (une lecture n'est jamais inférieure à la précédente, quoi que rende la fonction donnée à la `Clock`). Un tirage est aussi aléatoire que le générateur de l'hôte.
- **Python :** `clock.Clock()` et `rand.Rand()` utilisent l'hôte ; `clock.Clock(ticks=f, unix=g)` et `rand.Rand(seed)` donnent à un test ses propres lectures et un générateur fixé. **C# :** `new ClockModule.Clock()`, `new ClockModule.Clock(ticks, unix)` (deux `Func<long>`), `new RandModule.Rand()`, `new RandModule.Rand(seed)` ; `ClockModule.Ticks` et `Unix`, `RandModule.Below`, rendent le même objet (la paire, avec le long).
- **`quod run`** donne au programme l'horloge et le générateur de l'hôte. `quod_run` du serveur MCP prend une `Clock` et un `Rand` sous la forme d'un nombre chacun (la dernière lecture, l'état) et rejoue le modèle, le même à chaque fois : une lecture vaut la précédente plus un, un tirage vaut `state % n`.

### Capacités : le réseau

*Nouveau en 0.10.* `import net` donne le type `net.Net` et deux opérations, qui envoient une requête HTTP et rendent la `Net` suivante, le statut et le corps, en texte :

```rust
import console
import net

fn fetch(n: net.Net, url: string) -> (net.Net, int, string)
  ensures net.sent(result.0) == net.sent(n) + [("GET", url, "")]
  loose (a, b) => true
{
  net.get(n, url, ["Accept: text/plain"])
}

fn announce(n: net.Net) -> net.Net
  ensures net.sent(result) == net.sent(n) + [("POST", "https://hooks.example.com/done", "finished")]
  loose (a, b) => true
{
  net.post(n, "https://hooks.example.com/done", ["Content-Type: text/plain"], "finished").0
}
```

- **Les opérations.** `net.get(n, url, headers)` et `net.post(n, url, headers, body)` ; `headers` est une séquence de lignes `Nom: valeur`. Le statut vaut `0` si la requête a échoué (hôte inconnu, délai dépassé, certificat refusé, réponse qui n'est pas du HTTP) : le corps est alors la raison. Sinon il va de 100 à 599, et un 404 ou un 500 est une réponse comme une autre, pas un échec. Seul du texte entre et sort (UTF-8).
- **Ce qu'un contrat peut dire.** Dans un contrat, `net.sent(n)` est la liste des requêtes envoyées jusque-là, chacune sous la forme `(méthode, url, corps)` (le corps d'un GET est `""`) : `get` ajoute `("GET", url, "")`, `post` ajoute `("POST", url, body)`, et rien d'autre n'est envoyé. Un contrat peut donc dire qu'une fonction envoie exactement une requête, à cette adresse, ou aucune. De la réponse, les preuves connaissent le statut (0, ou 100 à 599) et rien d'autre : le corps, et le statut lui-même, sont ceux du serveur. Une fonction qui les rend ou qui en dépend déclare sa liberté avec `loose`, comme pour un tirage ; pour une fonction qui reçoit une `Net`, `loose (a, b) => true` est la bonne déclaration, et l'avertissement qu'elle accepte tous les résultats n'est pas donné.
- **Les mêmes règles que pour la console.** Une `Net` s'utilise une fois, ne peut pas être construite par un programme, ni lue dans le code (`net.sent` est pour les contrats), ni gardée dans une séquence, une table, un ensemble, un champ ou un argument de type. Une fonction sans `Net` parmi ses paramètres ne peut rien envoyer.
- **Écrire une adresse une seule fois.** La même URL écrite dans le code et dans le contrat (`net.sent(result) == net.sent(n) + [("GET", "http://.../notes/" + name, "")]`) peut faire dépasser le délai au solveur, là où une autre adresse passe. Donnez-lui un nom, dans une fonction que le code et les contrats appellent tous deux : `fn url_for(name: string) -> string { "http://127.0.0.1:8765/notes/" + name }`. Il en va de même de tout long littéral de chaîne qu'un contrat compare à un autre que le code construit.
- **Aucune autorité ambiante.** La `Net` est faite par celui qui exécute le programme, avec les hôtes qu'elle peut contacter : une requête vers un autre hôte, ou vers une adresse qui n'est pas `http` ou `https`, est refusée (`ValueError` en Python, `ArgumentException` en C#). Une redirection n'est pas suivie : c'est une réponse (statut 301, par exemple) comme une autre, donc un serveur ne peut pas envoyer le programme vers un hôte qui n'était pas autorisé. Une requête a un délai de 30 s, et une réponse est lue jusqu'à 10 Mo en Python.
  - **`quod run fichier.quod --allow-host api.example.com`** (répéter l'option pour plusieurs hôtes) est ce qui permet à un programme lancé par `quod run` d'envoyer des requêtes à cet hôte ; **par défaut, il n'en contacte aucun**, et s'arrête en nommant l'hôte quand il essaie. `--allow-host localhost` sert pour un serveur de la machine.
  - **Les secrets restent à l'hôte.** `quod run fichier.quod --allow-host api.example.com --header api.example.com "Authorization: Bearer ${API_TOKEN}"` ajoute cet en-tête à chaque requête vers cet hôte, et vers aucun autre. Le programme ne le voit jamais : il appelle `net.get(n, url, [])`, et le jeton n'est ni dans son texte ni dans le code généré. `${NOM}` est lu dans l'environnement quand la requête part, donc la ligne de commande contient le nom de la variable, pas le secret ; une variable qui n'existe pas arrête la requête, en la nommant. L'hôte doit être autorisé. Un en-tête posé par l'hôte remplace un en-tête de même nom donné par le programme. Parce qu'il porte un secret, il ne part qu'en `https`, ou vers un serveur de la machine (`localhost`, `127.0.0.1`, `::1`) : une requête en `http` simple vers un autre hôte s'arrête. **Python :** `net.Net(hosts, headers={'api.example.com': ['Authorization: Bearer ...']})` ; **C# :** `new NetModule.Net(hosts, null, new Dictionary<string, IReadOnlyList<string>> { ... })`, le projet y mettant ce qu'il lit dans sa propre configuration. Un secret que le programme reçoit par la console ou par une `Files` lui est visible : ceci vaut pour le réseau seulement. Les contrats ne disent rien de ces en-têtes (`net.sent` est `(méthode, url, corps)`), et n'en ont pas besoin : le programme ne peut pas les oublier.
  - **Python :** `net.Net(['api.example.com'])`, ou `net.Net(hosts, send=f)`, où `f(method, url, header_lines, body)` rend `(status, text)` : un test donne la sienne. **C# :** `new NetModule.Net(new[] { "api.example.com" })`, ou `new NetModule.Net(hosts, send)` avec une `Func<string, string, IReadOnlyList<string>, string, (long, string)>` ; sous .NET Framework le projet référence `System.Net.Http` (Quod.Build le fait). Le code généré garde ce sur quoi les preuves s'appuient : un statut qui n'est ni 0 ni un statut HTTP est lu comme un échec.
- **`quod_run` du serveur MCP n'envoie jamais de requête.** Il prend une `Net` sous la forme des réponses qu'elle recevra, dans l'ordre, `[[200, "hello"], [404, "no"]]` (`[]` pour aucune), et rend les requêtes que le programme a demandées : le modèle rejoue, donc un test est le même à chaque fois et n'a pas besoin de réseau. Sans réponse restante, une requête échoue avec le statut 0 et la raison `no reply to replay`.
- **Ce que le modèle laisse de côté.** Les preuves ne disent rien de ce que le serveur fait d'une requête, de ce qu'elle coûte, ni de deux requêtes qui se croisent ; et elles ne savent pas si une requête envoyée a été reçue : un statut 0 peut suivre une requête arrivée au serveur.

### Capacités : les autres programmes

*Nouveau dans la 1.3 (étapes 2 et 3 de [la note de conception](../docs/design/process.fr.md)).* `import process` donne le type `process.Process`. `process.run` lance un programme, lui donne un texte en entrée, attend sa fin, et rend le `Process` qui suit, le code de sortie, la sortie et la sortie d'erreur :

```rust
import process

fn version(p: process.Process) -> (process.Process, string)
  ensures process.ran(result.0) == process.ran(p) + [("z3", ["-version"], "")]
  loose (a, b) => true
{
  let r = process.run(p, "z3", ["-version"], "");
  (r.0, r.2)
}
```

- **Des sessions, pour un dialogue** (un solveur garde ce qu'on lui a dit d'une question à l'autre) : `process.start(p, nom, args) -> (Process, int)`, le numéro de la session (1 ou plus), ou -1 si le nom n'est pas autorisé ou si le programme ne démarre pas ; `process.write(p, id, texte) -> Process`, le texte tel quel (le finir par `"\n"` pour une ligne) ; `process.read_line(p, id, ms) -> (Process, option.Option<string>)`, la ligne suivante de la sortie sans sa fin de ligne, `None` à sa fin ou quand aucune ligne n'est venue dans les `ms` millisecondes, pour qu'un programme bloqué n'arrête pas celui qui l'appelle ; `process.stop(p, id) -> (Process, int)` ferme l'entrée, laisse 2 secondes au programme pour finir, puis l'arrête avec les programmes qu'il a lancés, et rend le code de sortie (-1 s'il a été arrêté). La sortie d'erreur d'une session n'est pas gardée. Un numéro qui n'est pas celui d'une session : `write` ne fait rien, `read_line` donne `None`, `stop` -1.
- **Les programmes sont des noms, pas des chemins.** Le programme demande `"z3"` ; celui qui l'exécute dit quel exécutable porte ce nom, et **un nom qui n'a pas été donné ne se lance pas** : le code de sortie est -1 et la sortie d'erreur dit pourquoi (-1 aussi quand le programme ne démarre pas). Les arguments passent tels quels, sans shell.
- **La capacité la plus puissante.** Un programme autorisé ici peut faire tout ce qu'il fait : ne donner que des programmes dont tout usage par le programme Quod est acceptable (z3 lit un fichier si on le lui demande ; un shell lance n'importe quoi). La liste des noms autorisés est la seule barrière.
- **Le modèle**, dans les contrats : `process.ran(p)`, les lancements, chacun sous la forme `(nom, arguments, entrée)` ; `process.started(p)`, les sessions démarrées, chacune sous la forme `(nom, arguments)` ; `process.sent(p)`, ce qui leur a été écrit, sous la forme `(session, texte)`. Ce que répond un programme lui appartient : les preuves ne savent rien du code de sortie, de la sortie, de la sortie d'erreur, du numéro d'une session ni de ses lignes, donc une fonction qui les rend déclare sa liberté avec `loose`. Utilisée une fois, pas construite, pas lue dans le code, comme les autres capacités.
- **`quod run fichier.quod --allow-program z3=/usr/bin/z3`** (répéter l'option pour plusieurs) permet au programme de lancer cet exécutable sous ce nom ; **par défaut, il n'en lance aucun**. `quod_run` du serveur MCP ne lance jamais de programme : il prend un `Process` sous la forme de ce qu'il recevra, dans l'ordre : `{"replies": [[0, "sat\n", ""]], "answers": [[1, ""], [1, "sat"], [0, ""]]}`, les deux facultatifs. Les réponses (`replies`) vont à `run` (plus aucune : -1 et "no reply to replay") ; les `answers` vont à `start` (le numéro), `read_line` (`[1, ligne]` pour une ligne, autre chose pour `None`) et `stop` (le code), dans l'ordre des appels (plus aucune : -1, `None`, -1). Il rend `{"runs": [...], "started": [...], "sent": [...]}`.
- **Python :** `process.Process({"z3": "/usr/bin/z3"})`, ou `process.Process(programmes, run=f, start=g)` avec `f(chemin, args, entrée)` qui rend `(code, sortie, sortie d'erreur)` et `g(chemin, args)` qui rend une session, un objet avec `write(texte)`, `read_line(ms)` (une `str` ou `None`) et `stop()` (le code) (un test donne les siennes). **C# :** `new ProcessModule.Process(new Dictionary<string, string> { ["z3"] = "/usr/bin/z3" }, null)`, ou avec une `Func<string, IReadOnlyList<string>, string, (long, string, string)>` et une `Func<string, IReadOnlyList<string>, ProcessModule.ISession>` ; `ProcessModule.Run`, `Start`, `Write`, `ReadLine`, `Stop`. **Rust :** `process::Process::new(&[("z3", "/usr/bin/z3")])`, `Process::with_run(programmes, run)`, `.with_start(open)` (un `Rc<dyn Fn(&str, &[String]) -> Option<Box<dyn process::Session>>>`). En WebAssembly, pas de processus : `Process::new` demande le programme à la page par son chemin, par quatre imports du module `quod_process` (`start`, `write`, `read_line`, `stop`) ; `playground/web/process.js` donne à une page le programme `z3`, qui est z3.wasm. Le texte est en UTF-8 ; l'entrée est écrite pendant que les sorties sont lues, si bien qu'un programme qui écrit beaucoup avant d'avoir tout lu ne bloque pas.

### Le hachage

`import hash` donne `hash.sha256(s) -> string` : le SHA-256 des octets UTF-8 de `s`, en 64 chiffres hexadécimaux majuscules. Son texte Quod est la définition, que lisent les preuves ; le code généré ne l'exécute pas (il calcule bit à bit) mais appelle celui de la cible : `hashlib` en Python, `System.Security.Cryptography` en C#, un SHA-256 écrit à la main en Rust, et `quod run` le calcule de même.

### Modules

Depuis la 0.3, un fichier est un module, qui porte le nom du fichier. `import nom`, en tête de fichier, trouve `nom.quod` à côté de lui.

```rust
// planning.quod
import intervals

fn free_slot(a: (int, int), b: (int, int)) -> bool
  ensures result == intervals.disjoint(a, b)
{
  intervals.disjoint(a, b)
}
```

- Une fonction d'un autre module s'appelle toujours par son nom complet, `intervals.disjoint`. Une fonction du même module s'appelle par son nom court. Il n'y a ni alias ni import partiel.
- `private fn` ou `private lemma` ne s'appelle que depuis son module, et n'a pas de nom public dans le code généré. Tout le reste est public. Un `ensures` public peut mentionner une fonction privée de son module. **Rendez privée une fonction auxiliaire**, sauf si un autre module ou un appelant en a besoin : ce qui est public est l'API du code généré, et c'est ce qu'un appelant voit.
- Une preuve voit une fonction importée comme une fonction locale : une fonction à corps d'expression par sa définition, une fonction à instructions par son contrat seul.
- `quod check` et `quod build` vérifient le fichier et tout ce qu'il importe, à chaque fois. Une erreur dans un module importé est rapportée dans ce fichier, et refuse le programme. Un cycle d'imports est une erreur.
- Dans le serveur MCP, un programme donné en `source` trouve ses imports dans le répertoire du serveur.

### Commentaires

`// ...` jusqu'à la fin de la ligne.

## Vérification

- Les conditions de vérification sont produites par plus faible précondition et envoyées à Z3 en
  SMT-LIB.
- Chaque obligation reçoit un statut : ✅ prouvée, ou ❌ réfutée **avec contre-exemple** ; un
  `unknown` ou un dépassement de délai du solveur est aussi une erreur.
- Obligations : `requires` de chaque appel, `ensures` à chaque retour, `invariant` de boucle (à
  l'entrée et préservé), `decreases` (boucles et récursion), bornes des séquences, diviseurs non
  nuls, affectations à un `nat`, `assert`.
- **Les obligations arithmétiques, à part.** Une obligation qui ne porte que sur des entiers et des
  booléens est aussi posée à un second processus z3, qui ne contient aucun axiome du programme
  (ceux des séquences sont quantifiés, et avec eux z3 n'emploie pas son solveur pour
  l'arithmétique non linéaire) : d'abord brièvement quand tous ses faits sont arithmétiques, et à
  nouveau quand le solveur partagé abandonne. Un bug comme `a == b * b * b` reçoit le même verdict,
  quoi que le fichier contienne d'autre.
- **Contre-exemples par exécution.** Avant de solliciter le solveur, le compilateur exécute chaque
  fonction sur de petites entrées qui satisfont son `requires` : les valeurs nulles, chaque
  constante entière du programme et ses voisines (`c - 1`, `c`, `c + 1`), puis des valeurs
  aléatoires (entiers dans -6..6 ou une constante, séquences de 0 à 5 éléments, ou aussi longues
  qu'une constante du programme, jusqu'à 50). Un paramètre que
  le `requires` définit à partir des autres, comme une table de sommes préfixes, est construit à
  partir d'eux. Quand peu d'entrées aléatoires satisfont le `requires` (un `requires` quantifié :
  quatre valeurs strictement croissantes à partir de 10), le solveur en trouve : pour chaque
  longueur de 0 à 6, une séquence est autant d'inconnues, les quantificateurs du `requires` se
  déplient sur l'intervalle connu, et la formule, sans quantificateurs, lui est facile ; des bornes
  aléatoires sur les inconnues varient les entrées, avec les cas limites d'un paramètre entier face aux
  éléments d'une séquence (égal à l'un d'eux, au-dessus de tous, en dessous de tous). Chaque obligation est vérifiée au passage, y compris que chaque appel récursif
  fait diminuer la mesure `decreases` (un appel qui ne la fait pas diminuer tournerait sans fin).
  Une obligation violée est signalée avec ces entrées : un contre-exemple confirmé, en quelques
  millisecondes. Quand le solveur échoue ensuite sur une obligation qu'aucune exécution n'a violée,
  le message donne les faits : combien d'exécutions, sur combien d'entrées essayées, qu'aucune ne
  l'a violée, et quelles branches de la fonction aucune exécution n'a prises
  (`no run took the 'if' at line 4 (condition true)`). Cela ne montre pas que la propriété est vraie (un bug peut demander d'autres
  entrées) ; si elle l'est, la preuve demande une indication. Quand aucune entrée essayée ne
  satisfait le `requires`, le message dit que la fonction n'a pas été exécutée.
- `--runtime-checks` : au lieu de refuser de compiler quand une obligation n'est pas prouvée,
  vérifier à l'exécution, dans le Python généré, les contrats des fonctions concernées, et les
  signaler dans le rapport (le statut ⚠️ du [principe 2](kernel.fr.md)).

### Indications et lemmes

Ce dont une preuve a besoin au-delà des contrats s'écrit dans le code, et se vérifie comme le reste :

- `assert P;` prouve P, puis le suppose. C'est la manière de nommer un fait que le solveur ne trouve
  pas seul, typiquement sur les tranches : `assert xs[..k + 1] == xs[..k] + [xs[k]];`.
- Un **lemme** énonce un fait dans son `ensures` et le prouve dans son corps. L'appeler, comme une
  instruction, donne le fait pour ses arguments : `sum_split(xs, i, j);`. Un lemme récursif est une
  preuve par récurrence : l'appel récursif est l'hypothèse de récurrence, et `decreases` la rend
  bien fondée.

  ```rust
  lemma sum_split(xs: seq<int>, i: nat, j: nat)
    requires i <= j <= len(xs)
    ensures sum(xs, 0, j) == sum(xs, 0, i) + sum(xs, i, j)
    decreases j - i
  {
    if i < j { sum_split(xs, i, j - 1); }
  }
  ```

  Les lemmes et leurs appels sont effacés du code généré : une preuve ne coûte rien à l'exécution.
  Un lemme n'a pas de valeur : il ne peut pas figurer dans une expression, et rien de ce qu'il
  prouve ne peut changer ce que le code calcule. Il n'est pas soumis au contrôle de complétude
  (il n'a pas de résultat à déterminer), et le résumé compte les lemmes à part.
- **Des contrats qui reposent l'un sur l'autre** (*depuis la 1.13*). Un contrat peut appeler une fonction dont le contrat appelle la première. La preuve de l'une ne sait alors rien de l'autre sur les mêmes arguments : seulement sur de plus petits, par `decreases`, comme dans une récursion. Jusqu'à la 1.12, chacun pouvait se prouver par l'autre, et les deux être faux.
- Un `exists` dans un invariant ou un `ensures` demande son témoin : garder, dans une variable,
  l'indice qui le rend vrai, et énoncer le fait pour cet indice ; le solveur n'invente pas de témoins.
- Les faits sur `a % n` pour un `n` que le solveur ne connaît pas dépassent le plus souvent Z3
  (arithmétique non linéaire) ; ceux où `a` est connu dans `0..2 * n` sont à sa portée.
## Complétude (pilier 5), intégrée

- Pour chaque fonction avec `ensures`, le compilateur demande à Z3 si deux résultats différents
  peuvent satisfaire le contrat pour une même entrée valide (ou si la relation `loose` déclarée est
  violée).
- `unsat` : ✅ déterminée. `sat` : ❌ sous-spécifiée, et **le modèle de Z3 est le témoin** (l'entrée et
  les deux résultats), sans avoir à exécuter la fonction. `unknown` : ⚠️ non conclu (un
  avertissement, pas une erreur).
- **Un résultat qui contient plusieurs valeurs** (*nouveau en 1.9*) : quand une struct, un tuple ou un enum contient des
  séquences, des dictionnaires ou des ensembles, la question est posée partie par partie, les collections d'abord, et
  chaque partie prouvée est un fait pour les suivantes (un total se dit souvent à partir d'une liste). Quand une partie
  reste non conclue, l'avertissement la nomme : `completeness not decided for result.running (the rest of the result is
  determined)`. Sous un `loose`, la relation est la seule question.
- Une fonction sous-spécifiée ne compile pas, sauf liberté déclarée avec `loose`.
- **Aucun résultat possible** (*nouveau en 1.6*) : quand le code rompt un `ensures` sur une entrée, le compilateur demande à
  Z3 si un résultat pourrait satisfaire le contrat pour cette entrée. Quand il est prouvé qu'aucun ne
  le peut, le contrat est `contradictory` : c'est dit à la place de l'échec, avec les clauses en
  conflit, car le code n'y est pour rien. Un tel contrat ne compile pas, même avec
  `--runtime-checks`. Rien n'est dit quand une entrée contient une map ou un set, ni quand le contrat
  repose sur une fonction non prouvée.
- Les clauses `property` ne font pas partie du contrat que ce contrôle examine : elles énoncent des
  faits sur une définition, qui détermine le résultat.
- Un `loose` qui déclare tout résultat acceptable est un **avertissement** (`loose-accepts-all`) :
  une relation vraie pour deux résultats quelconques (`loose (a, b) => true`), ou dont chaque
  partie ne concerne qu'un résultat (`a < len(xs) && b < len(xs)`, que l'ensures garantit déjà).
  Dans les deux cas, le contrôle de complétude ne prouve rien. Une relation dit ce que deux
  résultats acceptables ont en commun : `xs[a] == xs[b]` pour deux indices d'un maximum.
- Quand le résultat est un indice (`xs[result]`, `0..result`), les quantificateurs de l'`ensures`
  sont aussi donnés au solveur aux deux résultats : « le premier indice d'un maximum » est alors
  reconnu comme déterminé.

### Style des contrats

Un contrat déterminé peut encore dire peu : le plus court est `ensures result == <le corps>`, et les
agents l'écrivent. Chaque contrat est donc classé, dans le résumé de `quod check` et comme `note`
dans le JSON (`"kind": "contract"`) :

- **propriétés** (`properties`) : ce qu'est le résultat (bornes, ordre, appartenance...), pas
  comment le calculer ;
- **modèle** (`model`) : `result == f(...)`, avec `f` une fonction du programme (un modèle, ou une
  implémentation de référence) : la preuve montre que le code calcule ce que calcule le modèle,
  c'est donc le modèle que relit un relecteur ;
- **recopie** (`restated`) : `result == e` où `e` est, mot pour mot, une valeur que le corps
  renvoie. Un **avertissement** : la preuve ne montre alors guère plus que l'absence d'erreurs. Une
  petite formule qui est sa propre spécification peut rester telle quelle.
- **aucun** (`none`) : une fonction à instructions sans `ensures`. Un **avertissement** : rien n'est
  prouvé sur son résultat, et ses appelants, qui ne la connaissent que par son contrat, n'en savent
  rien. (Une fonction-expression sans `ensures` n'est pas classée, sauf si des lemmes parlent d'elle : le vérificateur connaît sa
  définition.) Avec
  `--require-contracts` (`check`, `build`, `mcp`), c'est une **erreur**, tout comme une
  fonction-expression sans `ensures` qu'aucune autre fonction n'appelle ou dont les lemmes acceptent, vu à l'exécution, un mauvais résultat, un `loose` qui accepte tout
  résultat, un lemme écrit comme une fonction, un `requires` qui fixe un paramètre à une valeur ou une séquence à une
  longueur de 0 ou 1, et un `requires` qui donne déjà l'`ensures` pour un argument renvoyé tel quel : `verified` signifie alors
  que quelque chose a été prouvé sur chaque résultat.
- **promise par des lemmes seulement** (`by-lemmas`, *nouveau en 1.8*) : une fonction-expression sans `ensures`, quand
  l'`ensures` d'un lemme parle d'elle. Chaque lemme est prouvé, mais le contrôle de complétude ne regarde pas les lemmes,
  donc rien ne dit qu'ensemble ils n'oublient aucun résultat. Le compilateur en cherche un : il exécute les lemmes avec une
  copie de la fonction fausse sur une seule entrée, faite de valeurs que le programme produit lui-même. Si tous les lemmes
  tiennent encore, c'est un **avertissement**, avec l'entrée et les deux résultats : dans un jeu dont les règles étaient
  prouvées ainsi, la touche gauche pouvait aller à droite, et `x` vaut 2 là où les lemmes tiendraient avec 4. Dire le
  résultat avec `ensures`, ou ajouter le lemme qui refuse le mauvais. N'en trouver aucun ne prouve rien, et n'est qu'une
  note : seul un `ensures` est prouvé déterminer le résultat. Rien n'est dit d'un prédicat, d'une fonction avec laquelle
  des contrats sont écrits (elle est citée parmi celles à relire), ni de celle que le corps d'une autre de ces fonctions
  appelle, sauf si cette autre est récursive.
- **lemme écrit comme une fonction** (`lemma-as-function`) : une fonction à instructions qui
  renvoie un `bool`, `true` sur tous les chemins, ou qui dit `ensures result`, ses autres `ensures`
  étant des faits, et dont le programme n'utilise jamais la valeur (`if feature_enabled() { ... }`
  l'utilise ; un lemme ne le pourrait pas). Un **avertissement** : elle se vérifie, mais le code
  généré l'exécute à chaque appel. L'écrire comme un `lemma`, qui est effacé.

Les lemmes ne sont pas classés : leur `ensures` est ce qu'ils prouvent.

## Ce qui change entre deux versions

*Nouveau en 1.11.* `quod diff ancien.quod nouveau.quod` compare les contrats de deux versions d'un programme, et dit quels résultats changent. Ici le plafond des remises passe de 20 % à 25 %, et une commande devient plus chère : avec deux de remise en plus, elle n'a plus la livraison gratuite.

```
quod diff old.quod new.quod

price: the result changes when is_over(o) in the old file and cap(o.goods) is not the same, and only then (proved)
    o = Order(client: Loyal, code: Coded(Amount(66), 11), goods: 375, day: 2)
        fate      Capped  ->  Applied
        code_off  64      ->  66
        left      300     ->  298
        shipping  0       ->  15
        total     300     ->  313
    ...
    total is lower for some inputs and higher for others
```

Quand la condition peut être trouvée, elle est dite. Ici la livraison était gratuite à partir de 300, elle l'est à partir de 250 :

```
price: the result changes when 250 <= left_of(o) < 300, and only then (proved)
    o = Order(client: Standard, code: NoCode, goods: 299, day: 2)
        shipping  15   ->  0
        total     314  ->  299
    shipping is 15 lower there, always (proved)
    total is 15 lower there, always (proved)
```

Chaque fonction qui a un `ensures` est dite, puis chaque définition réécrite. Une fonction a l'une de ces réponses :

- **the result changes** (ou les entrées qu'elle accepte), avec des entrées, et chaque partie des deux résultats qui n'est pas la même. Les entrées sont cherchées près des comparaisons des deux versions, et aux seuils des définitions réécrites, même quand `price` ne les atteint que par plusieurs autres. Ce sont des exemples : la liste de ce qui change n'est pas complète.
  - `only when C` : z3 a prouvé que le résultat est le même pour toute autre entrée que les deux versions acceptent. Il peut rester le même pour certaines entrées où C est vraie.
  - `when C, and only then` : il a prouvé aussi que le résultat change toujours là où C est vraie. Un montant suivi de `always` est prouvé de la même façon.
  - `(examples: other inputs may change in other ways)` : aucune condition n'a été trouvée, ou aucune n'a été prouvée.

  Une condition est faite de trois comparaisons au plus, prises dans les deux contrats. Quand aucune comparaison ne sépare les entrées, la définition réécrite est nommée : `cap(o.goods) is not the same`. `in the old file` et `in the new file` disent de quelle définition il s'agit quand elle n'est pas la même dans les deux.
  *Nouveau en 1.12.* Quand le texte de la fonction n'a pas bougé, la réponse dit d'où vient le changement : `this comes from left or shipping, or several of them: price itself is as before`. Ce sont les définitions réécrites dont elle dépend, sans celles dont il est prouvé qu'elles donnent le même résultat ; avec `--json`, `comes_from`. Une fonction dont le texte a lui-même changé n'a pas cette ligne, et il n'y en a pas non plus quand un type a changé.
- **nothing changes** : le contrat et les définitions qu'il utilise sont les mêmes, ou z3 a prouvé que les deux contrats donnent le même résultat pour toute entrée que les deux acceptent, et acceptent les mêmes entrées. Une fonction dont le texte est le même se déduit des définitions qu'elle utilise : quand chacune de celles qui ont été réécrites est prouvée donner le même résultat, la fonction aussi.
- **not decided** : aucune entrée trouvée, et rien n'est prouvé. *Nouveau en 1.14.* Une entrée que z3 propose sans en être sûr est d'abord exécutée sur les deux versions : elle est donnée comme un changement quand leurs résultats diffèrent.
- **not compared** : la signature n'est pas la même, le contrat est `loose`, ou la fonction utilise une capacité.

Quand le code d'une version ne tient pas son contrat, les résultats montrés sont lus dans les clauses (`result == ...`), pas dans le code. Ce sont les contrats qui sont comparés : une boucle écrite autrement n'est pas une difficulté. Que le code de chaque fichier respecte ses contrats, c'est à `quod check` de le dire : une réponse vaut pour deux fichiers qu'il vérifie. Les deux fichiers ne doivent avoir aucune interface. Le sceau n'est pas regardé : le nouveau fichier peut avoir un contrat que `quod check` refuse parce qu'il n'est plus celui qui est scellé.

**Quand un type change**, les deux versions sont comparées sur ce qu'elles ont en commun. Ici un client `Premium` est ajouté, et le taux est écrit `Loyal => 3, _ => 12`, qui prend aussi les partenaires :

```
the type Client has a new case: Premium

price: the result changes only when o.client is Partner (proved)
    o = Order(client: Partner, code: NoCode, goods: 333, day: 2)
        client_off  26   ->  39
        left        307  ->  294
        shipping    0    ->  15
        total       307  ->  309
    ...
    new: Premium has no old result to compare with
```

- **Un nouveau cas** d'un enum n'a pas d'ancien résultat : les entrées qui le contiennent sont laissées de côté, et nommées après `new:`. Pour les autres, la réponse est `nothing changes for the inputs that the old version accepts (proved)`. Le code de sortie est alors 1 : personne n'a encore lu la règle du nouveau cas.
- **Un nouveau champ** d'un paramètre prend n'importe quelle valeur : l'ancien résultat n'en dépend pas. Un nouveau champ du résultat n'est pas comparé, et il est nommé après `new:`.
- **Des champs dans un autre ordre** sont comparés par leur nom.
- **Un cas ou un champ supprimé, renommé ou d'un autre type** : les fonctions qui utilisent le type sont `not compared`, avec la raison ; les autres sont comparées. De même pour une fonction dont la réponse pourrait changer de sens avec le nouveau type : celle qui compare des valeurs entières (`a == b`) d'un type qui a un nouveau champ, ou les garde dans un ensemble ou une map ; celle qui prend un type qui a un nouveau cas dans une map, un ensemble ou un type récursif ; celle dont le résultat contient un type qui a un nouveau champ dans une séquence, une map ou un cas.

**Avec Git, `quod diff --git` trouve l'ancienne version tout seul.** Rien à configurer, et rien n'est écrit sur le disque :

```
quod diff --git                      # ce qui n'est pas encore commité
quod diff --git main                 # ce que cette branche change
quod diff --git main rules.quod      # la même chose, pour un programme (ou pour un dossier)
quod diff --git main..feature        # ce qu'une autre branche change, sans la récupérer
quod diff --git v1.9.0..v1.10.0      # ce qui a changé entre deux versions
```

Chaque programme modifié est comparé, et aussi chaque programme qui importe un module modifié, même si son propre texte n'a pas bougé : ici seul `shop.quod` a été édité, et `git diff` ne dit rien de `bill.quod`.

```
rules/bill.quod (the module shop changed)

f: the result changes
    c = shop.B
        result  2  ->  3
    (examples: other inputs may change in other ways)

rules/shop.quod

rate: the result changes when c is B, and only then (proved)
    c = B
        result  2  ->  3
    the result is 1 higher there, always (proved)

2 programs touched, 2 not; compared with b21f376, 5 minutes ago, where this branch left main
```

- **L'ancienne version d'une branche est le commit où elle a quitté `main`**, pas `main` tel qu'il est maintenant : ce que d'autres ont fait depuis n'est pas dit comme un changement de cette branche. `A...B` est lu comme `A..B`. La dernière ligne nomme le commit et, *nouveau en 1.13*, dit son âge : une comparaison avec une copie de `main` que personne n'a mise à jour se voit au premier coup d'œil. L'âge pose la question sans la trancher, car le dernier commit d'un dépôt calme est vieux aussi ; `git fetch`, puis `quod diff --git origin/main`, la tranche.
- **La nouvelle version est celle des fichiers du disque**, avec ce qui n'est pas commité. Avec `A..B`, c'est le commit B, et le disque n'est pas lu.
- Une fonction est dite dans son propre fichier, et celles dont le résultat ne bouge pas sont seulement comptées. Un fichier nouveau et un fichier supprimé sont nommés ; un fichier renommé est comparé avec ce qu'il était.
- Sans fichier ni dossier, les programmes du dossier courant et de ses sous-dossiers sont regardés.
- Un module que `.gitignore` écarte n'est pas vu, alors que `quod check` le lit : son changement n'est pas dit.
- Un programme qui ne se charge pas est `not compared`, et les autres sont comparés. Le code de sortie est 0 quand rien ne change, 1 quand quelque chose change ou est nouveau, 2 quand un programme n'est pas comparé ou que git ne répond pas.

**`quod diff rules.quod`, sans ancien fichier, compare le programme avec la règle qu'une personne a scellée** : les contrats et les définitions sont relus dans `contracts.lock` (ou `--lock FICHIER`). Chaque fonction scellée est dite, avec ce qui a changé dans le texte :

```
price: sealed, and the result changes when is_over(o) in the sealed rule and cap(o.goods) is not the same, and only then (proved)
    the definition of `cap`, which the contract calls, changed
    ...

1 of 1 sealed contract(s) changed (lock: contracts.lock)
```

`as sealed` veut dire que le texte est le même. `sealed, and nothing changes (proved for every input)` veut dire que le texte a été réécrit et qu'aucun résultat ne bouge. La commande ne scelle rien et n'accepte rien : `quod check` refuse le programme tant qu'une personne ne l'a pas scellé de nouveau, même quand rien ne change. Une fonction dont la signature n'est plus celle qui a été scellée n'est pas comparée. Les types sont relus dans le sceau aussi ; un sceau écrit par quod 1.10 ou avant n'en contient pas, et ceux du programme sont pris.

## Exemples d'un contrat

Un contrat peut être complet, prouvé, et dire quand même la mauvaise règle. `quod examples fichier.quod` (`quod_examples` par MCP) montre ce que dit chaque contrat sur quelques entrées, pour la personne qui l'approuve :

```
fn refund(paid: nat, hours: nat) -> nat
  ensures hours > 48 ==> result == paid
  ensures 24 <= hours <= 48 ==> result == paid / 2
  ensures hours < 24 ==> result == 0
    paid = 100, hours = 24  ->  50     at the edge of 24 <= hours
        rule   24 <= hours <= 48
        value  paid / 2 = 100 / 2 = 50
        near   hours = 23  ->  0    since hours < 24

    paid = 100, hours = 48  ->  50     at the edge of hours > 48
        rule   24 <= hours <= 48
        value  paid / 2 = 100 / 2 = 50
        near   hours = 49  ->  100    since hours > 48
    ...
    (other cases are not shown: --function refund shows up to 20 examples)
```

Un remboursement demandé 48 heures avant devait-il être total ? Le deuxième exemple répond.

- **Les entrées sont aux bords** des comparaisons du contrat, là où les deux côtés sont égaux (`hours == 48`, ou le dernier jour d'un séjour égal au premier d'un autre), puis de chaque côté, puis à 0 pour un paramètre `nat` (le premier indice, un prix nul), puis d'autres combinaisons de ce que le contrat teste, les chemins les plus rares dans ses définitions d'abord (*nouveau en 1.9*) : un code expiré, une remise qui atteint son plafond. Les définitions des fonctions du programme que le contrat appelle sont regardées aussi.
- **Les structs sont montrées avec leurs champs** (*nouveau dans la 1.7*) : `Line(price: 2, count: 10)`. Quand elles ne tiennent pas sur une ligne, chacune a la sienne : `team[0] = Person(trainee: true, this_week: 3, last_day: 1)`. Quand une règle est sous un quantificateur d'un `ensures` (`forall j in 0..len(team): !before(team[j], team[result])`), ce qui décide dans `before` est regardé aussi : un exemple pour les jours de la semaine, un autre pour deux personnes à égalité.
- **Chaque résultat dit d'où il vient** (*nouveau en 1.9*), et tout est calculé à partir du contrat et des définitions qu'il appelle :
  - `rule` est la condition de la clause qui s'applique, `value` son calcul, tel qu'il est écrit puis avec les valeurs ;
  - `since` donne les comparaisons qui ont décidé, jusque dans les définitions : `since 2 != 0 && 2 < 300` ;
  - un résultat à plusieurs champs a une ligne pour chacun : sa valeur, son calcul, ses conditions ;
  - pour un choix dans une liste (`forall j in 0..result: before(team[result], team[j])`), la comparaison avec un autre élément, critère par critère ;
  - `near` est une entrée qui diffère en un seul endroit (un nombre à un près, un autre cas d'un enum) et à laquelle une autre règle s'applique, avec ce qui change dans le résultat. Pas de telle ligne : aucune n'a été trouvée, ce qui ne prouve pas qu'il n'y en a pas ;
  - `same` (*nouveau en 1.10*) est un autre choix fait en un seul endroit (un autre cas d'un enum, un booléen) qui change un nombre en chemin et pas le dernier du résultat, son total : `same   o.client = Standard  ->  still total = 95    though client_off = 0, code_off = 20`. La remise de ce partenaire ne vaut rien ici, le plafond est atteint sans elle. Seulement pour un résultat à plusieurs nombres ; un écart d'un ou deux est pris pour un arrondi et n'est pas montré. Quand la recherche rencontre une telle entrée, elle fait partie des exemples.
  Un contrat qui énonce des propriétés de son résultat (une liste triée, un arrondi) n'a pas de calcul à montrer. Dans le JSON, ces lignes sont dans `from`.
- **Le programme est d'abord vérifié**, et un programme qui ne l'est pas n'a pas d'exemples : ce seraient les résultats du code, pas ceux du contrat. Un contrat complet n'accepte aucun autre résultat ; sous un `loose`, la page dit qu'il en accepte d'autres.
- **Cinq exemples au plus par fonction**, pour celles du fichier qui ont un `ensures` et ne sont pas privées ; `--function NOM` en montre jusqu'à 20 pour l'une d'elles. Ce qui manque est dit : des bords ou des cas non montrés, un `ensures` dont aucun exemple ne remplit la condition (`no example for ensures #1`), une fonction qui utilise une capacité.
- **Le choix est une recherche, pas une preuve :** les exemples montrent ce que dit le contrat sur ces entrées, et une règle que personne n'a écrite n'y apparaît pas.

## Contrats scellés

Quand un agent écrit une fonction et son contrat, le chemin le plus court vers un « verified » est d'affaiblir le contrat. Un contrat peut être **scellé** : l'agent peut le lire, et un programme dont le contrat diffère est refusé avant que rien ne soit prouvé.

- **`quod seal fichier.quod`** (une personne le lance) écrit `contracts.lock`, à côté du programme, avec le contrat de chaque fonction publique qui a un `ensures`, dans le fichier et dans les modules du programme qu'il importe (pas dans la bibliothèque standard). `--fn NOM` (répétable) scelle ces fonctions à la place, une privée comprise ; `--remove NOM` en retire une ; `--lock FICHIER` nomme un autre fichier de scellé. Le relancer garde les autres entrées.
- **Avant de remplacer une règle scellée, il dit ce qui change et demande** (*nouveau en 1.11*). La réponse est celle de `quod diff fichier.quod` (voir Ce qui change entre deux versions) :

  ```
  comparing with the sealed rule: price

  price: sealed, and the result changes when 250 <= left_of(o) < 300, and only then (proved)
      the definition of `shipping_on`, which the contract calls, changed
      o = Order(client: Standard, code: NoCode, goods: 299, day: 2)
          shipping  15   ->  0
          total     314  ->  299
      ...

  Seal this in place of the old rule? [y/N]
  ```

  Toute autre réponse que `y` ou `yes` ne scelle rien (code de sortie 1). Il y a une seule question pour tout le fichier, après toutes les différences ; `--fn NOM` ne prend qu'une règle. Un premier scellé, ou un scellé qui ne change aucune règle, ne demande rien. Quand une règle ne peut pas être comparée (sa signature ou un type a changé, ou elle est `loose`), il le dit avant la question. Quand des réponses scellées seraient autres, il montre les lignes qui partent et celles qui arrivent.

  - `--yes` répond d'avance. Les différences sont affichées quand même. C'est pour un script qu'une personne a écrit.
  - `--no-diff` ne compare pas : la comparaison peut prendre une minute sur un grand contrat, et vous venez peut-être de la lire. La question reste posée, sauf avec `--yes`.
  - Sans terminal pour répondre (un script, un tube) et sans `--yes`, rien n'est remplacé, et le code de sortie est 1.

  La question informe, elle ne protège rien : qui peut lancer la commande peut y répondre.
- **Ce qui est enregistré est le contrat sous forme de texte**, tel que `quod` l'imprime (les espaces et les commentaires n'y comptent pas) : la signature, chaque `requires`, chaque `ensures` et le `loose`, pas le `decreases`, qui aide la preuve. Un contrat veut dire ce que veulent dire les fonctions qu'il appelle ; donc **la définition de chaque fonction du programme qu'un contrat appelle**, directement ou par une autre, fait partie de l'entrée (pas la bibliothèque standard, qui vient avec le binaire). **Les types que le contrat utilise** en font partie aussi (*nouveau en 1.11*) : `Sums(a, b)` ne nomme pas ses champs, et en échanger deux changerait ce qui est promis sans changer le contrat. Un scellé écrit avant ne contient pas de type : il reste valable, et ses types ne sont pas regardés tant qu'une personne n'a pas scellé de nouveau. Le texte est dans le fichier pour qu'une revue et `git diff` le lisent, et pour que l'erreur dise ce qui a changé.
- **`quod check`, `build`, `run` et `quod mcp` refusent un programme qui rompt un scellé**, avant les types et les preuves, en nommant la fonction et ce qui a changé : `the signature changed`, `the definition of `f`, which the contract calls, changed`, ou `'f' was sealed in rules.quod and is no longer there` (retirer une fonction abandonne son contrat). Un changement des clauses (`requires`, `ensures`, `loose`) est une **proposition**, ci-dessous. Une fonction nouvelle, une fonction sans scellé, une aide privée qu'aucun contrat scellé n'appelle, les commentaires et les espaces n'y comptent pas. `contracts.lock` est cherché à côté du fichier ; `--lock FICHIER` (et `quod mcp --lock FICHIER`, que donne la personne qui démarre le serveur, hors de la portée de l'agent) le nomme. Quand un verrou s'applique, le résumé se termine par `N sealed contract(s) unchanged (lock: CHEMIN)`, et les propositions qui attendent un scellé : un programme sans cette ligne n'est pas scellé.
- **Une interface se scelle par ses fonctions**, `open fn Rate.price(...)`, avec leurs clauses `property`, qui sont ce que l'appelant connaît ; `--fn Rate` les nomme toutes. Une promesse ne s'affaiblit pas, et une fonction ne devient pas `open`, sans une personne. Les implémentations ne sont pas dans le fichier, l'interface les tient : en ajouter une ne change aucun contrat scellé.
- **Les réponses d'une personne sont scellées aussi** (*nouveau dans la 1.7*). Un lemme sans paramètre parle de cas particuliers, `lemma fee_answers() ensures fee(61, true) == 500 { }` : c'est là que l'on garde les résultats qu'une personne attend. `quod seal` l'enregistre avec les contrats (`--fn NOM` pour un lemme avec paramètres), et un programme qui change une de ses clauses, lui ajoute un `requires` ou le retire est refusé : `sealed answers changed in 'fee_answers'`. On corrige le contrat, pas la réponse. Une clause ajoutée au lemme est une proposition, que la personne accepte. Le lemme est prouvé de nouveau à chaque vérification : son entrée ne contient donc pas les fonctions publiques avec un `ensures` qu'il appelle, dont le code et le contrat peuvent changer tant que les réponses restent vraies. Elle contient la définition des autres, celles qui donnent leur sens aux réponses.
- **Le fichier liste des fichiers**, relatifs à son propre dossier, et un programme est comparé aux entrées des fichiers dont il est fait : un scellé ne concerne pas un programme qui ne contient pas le fichier scellé. Un appel MCP qui donne son programme en `source`, pas en `path`, est un brouillon, comparé au nom de fichier qu'il donne.
- **Un contrat plus fort se propose sur place.** Un agent peut écrire un autre contrat à la place d'un contrat scellé, avec la même signature et les mêmes définitions dessous. La façon ordinaire est de garder les clauses scellées telles quelles et d'en ajouter ; un contrat scellé qui ne fixe pas son résultat se complète ainsi, et l'erreur de complétude sur une fonction scellée le dit. `quod check` prouve alors qu'il **raffine** le contrat scellé : les `requires` scellés impliquent les nouveaux (on ne demande rien de plus aux appelants), et sous eux les nouveaux `ensures` impliquent les scellés (rien de ce qui était garanti n'est perdu). Le code est prouvé contre le nouveau contrat, et sa complétude est contrôlée comme pour toute fonction. Une proposition prouvée est un avertissement, `proposal: ... It is not sealed yet`, et le programme est vérifié ; une proposition qui ne l'est pas est une erreur qui nomme la clause scellée qui ne suit plus, avec un contre-exemple : `the proposed contract of 'clamp' does not refine the sealed one: sealed ensures #2 (`x > hi ==> result == hi`) does not follow from the proposed contract`, ou `the proposed requires #2 does not follow from the sealed requires`.
- **Une personne l'accepte** avec `quod seal --accept fichier.quod` : le programme est vérifié, et les propositions qu'il prouve sont scellées, rien d'autre (`--fn NOM` pour n'en accepter que certaines). Quand il remplace une règle scellée, il montre la différence et demande, comme plus haut ; `--accept` choisit ce qui est scellé, `--yes` répond à la question, et l'un ne remplace pas l'autre. Un agent qui trouve un contrat scellé trop dur fait respecter le contrat par le code, ou le dit ; il ne l'affaiblit pas, et un contrat plus faible est refusé.
- **Le programme se demande par le nom de son fichier** (*depuis la 1.13*) : `Rules.quod` pour un fichier nommé `rules.quod`, que Windows et macOS acceptent, est une erreur, puisque le scellé se trouve par ce nom.
- **Protéger un scellé.** Donnez à `contracts.lock` une règle CODEOWNERS, ou gardez-le dans un dossier que l'agent ne peut pas écrire : celui qui peut l'écrire peut le modifier, et le changement se voit, comme un fichier de plus dans une revue. Un scellé ne couvre pas les options d'une construction (le budget de temps, `--require-contracts`), ni la bibliothèque standard. L'outil qui vérifie le programme doit être celui qui lit le scellé : un agent qui peut lancer n'importe quel autre vérificateur n'est pas tenu par lui. **Un scellé tient le contrat, pas le code** : sous un contrat scellé qui laisse le résultat libre, le corps peut changer ce qu'il calcule et rester vérifié. C'est cette liberté qu'une proposition retire, et qui tient un scellé lâche lit aussi les changements du code.

## Diagnostics

Lisibles par un humain par défaut, en JSON avec `--json`. Une entrée par constat :

```json
{
  "file": "sums.quod", "fn": "sum_to", "line": 7, "col": 3, "endLine": 7, "endCol": 30,
  "kind": "proof | completeness | type | syntax | contract | loose | review",
  "status": "refuted | underspecified | contradictory | inconclusive | not-attempted | error | ...",
  "severity": "error | warning | note",
  "property": "invariant #2 is preserved by the loop body",
  "counterexample": { "n": "2" },
  "witness": { "x": "0", "result_a": "0", "result_b": "-1" },
  "evidence": "run | solver | unconfirmed",
  "reason": "timeout | incomplete quantifiers | ...",
  "message": "..."
}
```

- `counterexample` (une obligation de preuve) : les entrées qui la violent. `witness` (complétude) :
  l'entrée et les deux résultats différents que le contrat accepte (l'entrée seule quand il est `contradictory`).
- `story`, ou `noStory` (*nouveau en 1.12*) : comment le programme arrive lui-même à un tel contre-exemple, voir plus bas.
- `evidence`, avec un contre-exemple : `run` (la fonction a été exécutée sur ces entrées et
  l'obligation a été violée : c'est certain), `unconfirmed`, `solver`. Un modèle trouvé par le
  solveur est exécuté lui aussi : si l'obligation est violée, l'`evidence` est `run` ; si
  l'exécution ne viole rien, le modèle est un état que le code n'atteint pas (typiquement un
  invariant trop faible pour prouver l'obligation), et le diagnostic est `inconclusive` et
  `unconfirmed` ; `solver` quand le modèle ne peut pas être exécuté. Un modèle candidat d'un
  `unknown` est lui aussi `unconfirmed`.
- `reason`, quand le solveur n'a pas conclu : `timeout`, ou ce qu'il en dit (`incomplete
  quantifiers`, `incomplete (theory arithmetic)`...). En mode texte, affichée après `solver:`.
- Des notes (`severity: note`, non affichées en mode texte) disent à un relecteur ce dont les
  preuves ne répondent pas : le style de chaque contrat (`contract`), chaque `loose` et sa relation
  (`loose`), et chaque fonction avec laquelle les contrats sont énoncés, directement ou à travers
  les fonctions-expressions qu'ils appellent (`review`, avec `property: "used by the contracts of
  f, g"`) : un contrat déterminé peut encore décrire la mauvaise fonction. La ligne de résumé les
  liste : `...; loose: binary_search; to review with the contracts: sum (prefix_sums, range_sum)`.
- **Les comptes du résumé.** `2 of 2 contract(s) determine their result (1 of them up to a declared 'loose')` : l'un des
  deux permet encore plusieurs résultats, ceux que son `loose` accepte. `how the contracts are stated` range les contrats
  selon ce qu'ils disent : `by properties` (des faits sur le résultat), `by a model` (le résultat est celui d'une fonction
  plus simple), `restating the body` (l'`ensures` répète le code : la preuve montre peu), `missing (no ensures)`,
  `promised by lemmas only`. C'est un guide de relecture, pas un verdict.
- Une erreur de syntaxe ou de type montre sa ligne, avec une marque sous l'endroit, en mode texte (*nouveau en 1.9*).

### L'histoire d'un contre-exemple

*Nouveau en 1.12.* Une fonction qui reçoit un struct et en rend un peut être refusée sur une valeur que le programme ne fabrique peut-être jamais. `quod check` cherche alors les appels qui mènent à un échec :

```
card.quod(31,7): error: in pay: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: s = Shop(49, -5, 51, true, false), t = B, amount = 50
    it can happen, in 4 steps:
      new_card()     Shop(balance: 50, seen_a: 0, seen_b: 0, paid_a: false, paid_b: false)
      1. look(A)     seen_a: 0 -> 50
      2. look(B)     seen_b: 0 -> 50
      3. pay(A, 1)   balance: 50 -> 49, paid_a: false -> true
      4. pay(B, 50)  balance: 49 -> -1, paid_b: false -> true
```

- **Le départ et les événements se lisent dans le programme.** Une histoire commence par une fonction qui rend le struct sans en recevoir (`new_card`), continue avec des fonctions qui en reçoivent un et en rendent un (`look`, `pay`), et finit par la fonction refusée. Une seule fonction `fn step(s: Shop, e: Event) -> Shop`, avec un enum d'événements, convient aussi. Chaque appel respecte ses `requires`.
- **Une histoire veut dire que le code, ou un `requires` en chemin, est à corriger.** Elle finit là où la même clause est violée, peut-être sur d'autres valeurs que le contre-exemple du dessus.
- **`no story leads there` veut dire que le contrat est peut-être trop faible.** Si le programme ne fabrique jamais une telle valeur, il faut le dire : dans le `requires` de la fonction, et dans l'`ensures` de celles qui en rendent une. Ce n'est pas la preuve qu'il n'y a pas d'histoire : la recherche essaie les nombres écrits dans le programme, leurs voisins et les petits, les histoires les plus courtes d'abord, et s'arrête à une quantité de travail fixe. Le verdict ne change pas : la fonction est refusée tant qu'elle n'est pas prouvée.
- **Les fonctions qui comptent** ne prennent pas de capacité, ne sont ni des lemmes ni des `spec fn`, et rendent le struct lui-même, pas un `Option` ni un tuple. Une fonction expression sans contrat peut commencer une histoire, mais n'en est pas une étape. Une fonction qui rejoue toute une liste d'événements n'en est pas une non plus.
- **C'est l'ordre des événements qui est prouvé, pas la concurrence.** Chaque appel se fait d'un seul bloc : c'est au programme autour (une transaction, un verrou) de le garantir.
- Avec `--json`, `story` donne les appels : `{ "call": "new_card()", "state": "..." }`, puis `{ "call": "look(A)", "change": "seen_a: 0 -> 50" }`.

## Ligne de commande

```
quod start   # écrit un petit exemple dans le dossier quod-start, et dit quoi en faire
quod check fichier.quod [--json] [--z3 CHEMIN] [--timeout SECONDES] [--budget SECONDES] [--require-contracts]
quod build fichier.quod [--target python|csharp|rust] [--int 64|big] [--namespace NOM] [--check-requires all] [-o DOSSIER] [--runtime-checks] [--require-contracts] [--skip-proofs] [--json]
quod run fichier.quod [--function NOM] [--files DOSSIER] [--allow-program NOM=CHEMIN] [-- ARGS]   # vérifie, puis exécute main(c: console.Console) (--allow-program : un programme qu'il peut lancer sous NOM, aucun par défaut ; ARGS : donnés à un main qui prend args: seq<string> ; un int rendu en dernier est le code de sortie) et affiche ce qu'il écrit
quod run fichier.quod --function NOM -- VALEURS   # vérifie, puis appelle NOM avec une valeur par paramètre, et affiche ce qu'elle rend
quod seal fichier.quod [--fn NOM]... [--remove NOM]... [--lock FICHIER] [--accept] [--yes] [--no-diff]   # une personne enregistre les contrats dans contracts.lock (voir Contrats scellés) ; check, build, run et mcp refusent alors un contrat qui n'est ni le contrat scellé ni un raffinement prouvé ; --accept ne scelle que les propositions prouvées ; --yes répond d'avance à la question posée avant de remplacer une règle scellée ; --no-diff ne les compare pas avant ; --lock FICHIER nomme le fichier de scellé
quod examples fichier.quod [--function NOM] [--json]   # vérifie, puis montre ce que dit chaque contrat, sur des entrées aux bords de ses comparaisons
quod diff ancien.quod nouveau.quod [--function NOM] [--json]   # dit quels résultats changent entre deux versions d'un programme (voir Ce qui change entre deux versions) ; code de sortie 0 quand rien ne change, 1 quand quelque chose change, est nouveau ou n'est pas décidé, 2 quand les fichiers ne peuvent pas être comparés
quod diff --git [VERSION] [FICHIER] [--json]   # la même chose, pour chaque programme modifié depuis cette version dans Git (HEAD par défaut), ou qui importe un module modifié ; A..B compare deux versions
quod mcp [--require-contracts] [--lock FICHIER]  # vérification, compilation, exécution, exemples et référence, servies à un agent IA (MCP, stdio)
quod reference [SECTION]   # la référence du langage, ou l'une de ses sections
quod contract fichier.quod cas.json --function NOM   # évalue un contrat sur des arguments et des résultats donnés
```

Un programme dont aucune fonction ne dit rien de son résultat (ni `ensures`, ni `property`, bibliothèque standard mise à part)
n'est pas dit `verified` : `quod check` répond `nothing is promised` (rien n'est promis), avec le nombre d'obligations prouvées
(indices, divisions, appels). Ce n'est pas une erreur : le code de sortie est 0, et `quod build` le construit.

`z3` est cherché à côté de `quod`, puis dans `QUOD_Z3`, puis dans le `PATH`.

`--timeout` limite chaque essai du solveur sur une obligation de preuve (10 s par défaut). La limite est un nombre d'opérations du solveur, 4000 par milliseconde, et non un temps : une machine chargée ou plus lente donne le même verdict, seulement plus tard. Les opérations sur de grands produits ou des restes sont plus lentes : un essai peut durer jusqu'à 16 fois les secondes demandées, 160 s par défaut, et il est alors coupé (une
obligation n'a droit à un second essai, sur un solveur neuf, que si le premier a abandonné vite,
pas après un dépassement de temps) ; `--budget` limite la
vérification entière (300 s par défaut, 0 pour aucune limite), car un agent l'attend en entier
avant de continuer. Les fonctions sont vérifiées dans l'ordre du fichier. Les obligations qui
restent quand le budget est épuisé ne sont pas envoyées au solveur : un diagnostic par fonction
dit combien, avec le statut `not-attempted` (et `reason: budget`), distinct d'un dépassement de
temps du solveur ; un contrôle de complétude laissé faute de temps est un avertissement de même
statut. Une preuve de terminaison laissée faute de temps n'est pas acquise : la définition de la
fonction reste inconnue du solveur.

## Backend Python

- Un module Python par fichier Quod. Chaque fonction est une `def nom` publique, qui met ses
  arguments en forme une fois, et une implémentation `_quod_f_nom`, qu'appelle le code Quod
  (récursion comprise), avec annotations de type. Les lemmes ne sont pas générés.
- `seq<T>` devient une `list` Python (n'importe quelle séquence est acceptée en entrée), les tuples
  restent des tuples, `int`/`nat` deviennent `int`, `bool` reste `bool`.
- `quod build` ne génère du code que pour un programme vérifié. Avec `--runtime-checks`, une
  fonction dont des preuves échouent est tout de même compilée, et ses contrats (requires, ensures,
  invariants avant chaque itération et après la dernière, assert) sont vérifiés à l'exécution, ainsi
  que ce qu'un type promet : le résultat `i32` ou `i64` d'une opération, le `nat` que devient un `int`,
  une conversion. Ils lèvent `AssertionError` ; ce ne sont pas des `assert` Python, donc `python -O`
  les conserve. Il en va de même des fonctions qui reposent sur une telle fonction, et de celles
  qu'elle appelle. Un contrat reconnu sous-spécifié bloque la compilation : aucune vérification à
  l'exécution ne peut dire qu'un résultat est celui voulu. Quand le solveur ne peut pas trancher,
  c'est un avertissement.
- Dans une telle fonction, l'indexation et les tranches vérifient leurs bornes (Python ferait boucler
  un indice négatif et tronquerait une tranche), et une division par zéro lève `ZeroDivisionError`.
  Un `nat` qui deviendrait négatif n'est pas vérifié.
- Les contrats prouvés ne produisent aucun code à l'exécution, seulement la docstring de la fonction.
- La sémantique de Quod là où Python diffère : `/` et `%` euclidiens (`_quod_div`, `_quod_mod`), et
  des séquences qui ne changent jamais. Une liste reçue en argument n'est pas copiée (le code
  généré ne modifie jamais un argument) : O(1) à l'entrée, et une recherche dichotomique reste en
  O(log n). Un tuple est converti en liste ; une séquence de tuples ou de séquences est reconstruite
  à la frontière publique (O(n)), car ses éléments peuvent arriver sous forme de listes. Une
  variable locale mutable étendue par `x = x + [e]` devient `x.append(e)` quand aucune autre
  variable, aucun argument, tuple ou séquence ne peut partager sa liste : une boucle qui construit
  une séquence reste en O(n), pas en O(n²). Les arguments n'étant pas copiés, une fonction qui
  renvoie un argument tel quel (`fn id(xs: seq<int>) -> seq<int> { xs }`) rend à l'appelant Python
  sa propre liste : la modifier ensuite modifie aussi son entrée, comme avec toute fonction Python.
  Les fonctions natives
  sont aliasées (`_quod_len`...), donc une fonction Quod nommée `len` ou `list` ne masque rien dont le
  code généré a besoin. Un nom qui est un mot-clé Python reçoit un `_` final.
- Limite connue : la récursion est celle de Python (profondeur 1000 par défaut). Une entrée valide peut donc donner une réponse différente selon la cible : une récursion trop profonde lève en Python vers 1000 appels, dans `quod run` à 10000 appels imbriqués, dans `quod_run` (qui vérifie chaque contrat en chemin) à 400 (le message nomme la fonction), et en C# bien plus loin. Une boucle `run_by` n'a cette limite nulle part.

Backend Python, depuis la 0.1.5 : **un appelant Python ne prouve rien.** Une fonction publique vérifie ses `requires`
sans quantificateur ni appel, et qu'un paramètre `nat` est `>= 0` (`ValueError`). Une liste de `nat` compte comme quantifiée. Les autres restent à la charge de l'appelant, et sa docstring le dit ;
`--check-requires all` les vérifie aussi, à leur coût. Chaque `loose` est montré avec deux résultats différents qu'il
accepte sur une entrée, dans le JSON et dans le résumé. Un modèle dont la définition se lit comme le corps, une fois
déplié, est classé `restated`.

## Backend C#

- Une classe par fichier Quod (`--namespace`, `Quod.Generated` par défaut), dans `Nom.g.cs`. Le code reste
  dans la bibliothèque standard, et se compile avec C# 7.3, donc avec .NET Framework 4.7.2 comme avec .NET Core et suivants.
  Un projet .NET Framework n'a pas de référence de plus pour les entiers.
- **La version de C#** est `--csharp-version V` (`7.3`, `8` à `14`, ou `latest` ; `latest`, la plus récente que le
  générateur connaît, est le défaut ; `quod_build` a `csharp_version`). Elle change la façon dont le fichier se lit, pas
  ce qu'il fait : dès la 8, `#nullable enable`, pour que le compilateur d'un appelant voie une `string` comme jamais nulle
  (elle ne l'est jamais) ; dès la 10, un espace de noms de fichier (`namespace N;`). Le comportement est le même dans
  toutes les versions, ce que les tests vérifient en exécutant les mêmes programmes compilés avec C# 7.3, 8 et 14.
  **Le code d'un projet ancien** (.NET Framework 4.7.2) se demande avec `--csharp-version 7.3`. Quod.Build donne à
  chaque projet son propre `LangVersion` (7.3 pour un projet à l'ancienne, qui n'en dit aucun) ; `QuodCSharpVersion` le remplace.
- Chaque fonction donne une méthode publique en PascalCase et une implémentation privée `_quod_f_nom`, que le
  code Quod appelle. Les lemmes ne sont pas générés. Deux fonctions de même nom public sont refusées.
- `int` et `nat` sont `long`, calculés en `checked` (un dépassement lève `OverflowException` ; `i64` le fait prouver impossible), `bool` est `bool`, `seq<T>` est `IReadOnlyList<T>` (sans copie à l'entrée),
  les tuples sont des `ValueTuple`. L'égalité est structurelle ; `/` et `%` sont euclidiens.
- **Un appelant C# ne prouve rien.** Une méthode publique vérifie `null` pour ses séquences, ses `requires`
  sans quantificateur ni appel, et qu'un paramètre `nat` est `>= 0` (`ArgumentException`). Une liste de `nat` compte comme quantifiée. Les autres restent à la charge de l'appelant, et son
  commentaire le dit ; `--check-requires all` les vérifie aussi, à leur coût. Les appels entre fonctions Quod ne
  vérifient rien.
- Une méthode avec une liste d'entiers a deux formes de plus, pour `int` et `long` : la liste est vue comme celle de
  Quod, sans copie. Définir `QUOD_CHECK_REQUIRES` dans le projet appelant vérifie
  aussi les `requires` quantifiés.
- Une fonction récursive appelle `EnsureSufficientExecutionStack` : une récursion trop profonde lève une
  exception au lieu de mettre fin au processus.
- Avec `--runtime-checks`, les contrats non prouvés et ce qu'un type promet lèvent `QuodContractException` (une opération sur `i32` ou `i64` est calculée sans borne, puis vérifiée), et les bornes d'une liste lèvent toujours.
- Le générateur n'est pas prouvé. Le code généré est testé contre l'évaluateur sur les programmes du dépôt, pour
  les deux cibles, et contre les tests cachés de VerifBench.

## Backend Rust

- Un fichier par module (`app.rs`, `option.rs`...), à déclarer côte à côte dans une crate (`mod app; mod option;`). Le petit
  moteur d'exécution, `quod_rt`, est dans le fichier du module racine. Seule la bibliothèque standard de Rust est nécessaire, sauf
  pour le réseau : un programme qui importe `net` demande `ureq = "2"`, et `quod build` le dit.
- Chaque fonction donne une `pub fn nom` publique, qui vérifie ce qu'elle peut de ses `requires`, et une implémentation
  `quod_f_nom`, que le code Quod appelle. Les lemmes ne sont pas générés. Un nom qui est un mot-clé de Rust s'écrit `r#type`.
- `int` et `nat` sont des `i64`, calculés par des opérations vérifiées (un dépassement panique ; `i64` le fait prouver
  impossible) ; `--int big` en fait un `Int` exact du moteur. `i32`, `i64` et `bool` sont natifs, `/` et `%` sont
  euclidiens, les tuples sont des tuples.
- `seq<T>`, `map<K, V>` et `set<T>` sont `Seq<T>`, `Map<K, V>` et `Set<T>` du moteur, et `string` est un `Seq<char>`
  (`quod_rt::text("abc")`). Ils se lisent comme un `Vec`, une `BTreeMap` et un `BTreeSet`, et s'obtiennent à partir d'eux avec
  `into()`. Ils sont partagés tant qu'aucun n'est modifié : une copie coûte un pointeur. Le compteur est un `Rc` : ils ne passent
  donc pas d'un thread à un autre.
- Les structs et les enums dérivent `Clone`, `Debug`, `Eq`, `Ord` et `Hash` ; un champ qui contient son propre type est partagé lui aussi. Un
  paramètre qui n'est pas un nombre est emprunté (`&T`).
- **Un appelant Rust ne prouve rien.** Une fonction publique vérifie ses `requires` sans quantificateur ni appel, et qu'un
  `nat` est `>= 0` : sinon, elle panique. Les autres restent à la charge de l'appelant : le commentaire de la fonction le dit, et
  `quod build` nomme ces fonctions dans un avertissement. `--check-requires all` ne les ajoute pas en Rust.
- Avec `--runtime-checks`, les contrats non prouvés et ce qu'un type promet paniquent, avec les valeurs.
- La récursion est celle de Rust : trop profonde pour la pile, elle met fin au processus. Donnez à une récursion profonde une
  grande pile (`std::thread::Builder::stack_size`), ou une boucle `run_by`.
- Une valeur d'un type récursif est libérée par récursion elle aussi : une chaîne de quelques centaines de milliers de valeurs demande la même
  grande pile.
- Un `requires` vérifié à l'entrée d'une fonction publique est calculé sur 64 bits, sans `--int big` : `a + b >= 0` sur deux grands `i64`
  panique avant que la fonction ne tourne. C# fait de même, avec une `OverflowException`.
- Il n'est pas prouvé que le générateur garde le sens d'un programme : il est testé contre l'évaluateur, comme les deux autres. Son plus
  grand test est le compilateur, qu'il génère.

## Exemple

```rust
fn binary_search(xs: seq<int>, target: int) -> int
  requires forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]   // triée
  ensures -1 <= result && result < len(xs)
  ensures result >= 0 ==> xs[result] == target
  ensures result == -1 ==> forall i in 0..len(xs): xs[i] != target
  loose (r1, r2) => (r1 == -1) == (r2 == -1)   // n'importe quel indice d'un doublon convient
{
  let mut lo = 0;
  let mut hi = len(xs);
  while lo < hi
    invariant 0 <= lo && lo <= hi && hi <= len(xs)
    invariant forall i in 0..lo: xs[i] < target
    invariant forall i in hi..len(xs): xs[i] > target
    decreases hi - lo
  {
    let mid = lo + (hi - lo) / 2;
    if xs[mid] < target { lo = mid + 1; }
    else if xs[mid] > target { hi = mid; }
    else { return mid; }
  }
  return -1;
}
```
