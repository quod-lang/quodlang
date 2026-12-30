# Le langage plus en détail

Le [README](../README.fr.md) dit à quoi sert Quod ; cette page dit comment il est fait. Pour en écrire, commencez par [votre première règle](first-rule.fr.md). Tout est dans la [référence](../spec/quodlang.fr.md).

## Thèse

Le goulot d'étranglement n'est plus l'écriture du code mais la **confiance** qu'on peut lui
accorder. Tout ce qui coûte cher à un humain (contrats exhaustifs, invariants, effets déclarés)
est quasi gratuit pour un agent. Quod exige donc ce que les humains refusent d'écrire, en échange
de code vérifié plutôt que simplement plausible.

Quod est indépendant de tout LLM : le juge est un solveur (SMT), le compilateur n'appelle jamais
de modèle, et un humain peut écrire du Quod, simplement plus laborieusement.

## Ce que Quod apporte

Les langages vérifiés comme Dafny, F\*, Lean ou Verus prouvent que le code tient son contrat.
Quod le fait aussi (avec Z3, comme Dafny), et ajoute ce qui compte quand **un agent écrit à la fois
le code et le contrat**, et qu'une personne doit pouvoir se fier au résultat sans lire chaque ligne :

- **Un contrat doit en dire assez.** Un contrat qui se prouve mais laisse le résultat ouvert est
  refusé, avec un témoin : une entrée et deux résultats différents qui le respectent tous les deux
  (`witness: s = [5, 5], x = 5, result_a = 1, result_b = 0`). Une liberté n'est admise que déclarée
  (`loose`), et elle est alors signalée. `quod check` indique aussi le
  [style de chaque contrat](../spec/quodlang.fr.md#style-des-contrats) et avertit quand l'un ne fait que
  recopier le corps.
- **Une personne scelle les promesses.** `quod seal` écrit `contracts.lock`, un fichier texte à côté
  du programme, à committer avec lui. Dès lors `check`, `build`, `run` et le serveur MCP refusent un
  programme qui rompt un sceau, avant toute preuve. Un agent peut réécrire les corps librement ; un
  contrat différent est une **proposition** : `quod check` prouve qu'il raffine le contrat scellé, et
  seule une personne l'accepte (`quod seal --accept`). Une ligne de CODEOWNERS sur `contracts.lock` (ou
  l'équivalent de votre forge) le réserve aux personnes qui approuvent les promesses.
- **Ce que le code peut toucher est dans sa signature.** Une fonction n'atteint la console, les
  fichiers, l'horloge, le hasard, le réseau ou d'autres programmes que par une capacité qu'elle
  reçoit, et les hôtes et programmes sont autorisés sur la ligne de commande par qui l'exécute
  (`--allow-host`, `--allow-program`).
- **Conçu pour les agents.** `quod mcp` sert le compilateur aux agents (une ligne de configuration
  pour Claude Code), les diagnostics sortent en JSON, et la référence est écrite pour qu'un agent l'apprenne : des agents qui n'avaient jamais vu Quod y ont
  écrit des programmes vérifiés de 300 lignes à partir de ce seul document.
- **Une source, trois cibles.** Les mêmes fonctions prouvées se compilent en Python, en C# (avec un
  paquet MSBuild pour les projets .NET) et en Rust.
- **Le compilateur est écrit en Quod, et vérifié par Quod.** Environ 46 000 lignes en 47 modules,
  de la ligne de commande à la vérification et aux trois générateurs. Dans la version 1.12.0, ses
  4 489 fonctions sont toutes prouvées comme tout programme Quod : chaque indice est dans les bornes, aucune
  division n'est par zéro, chaque appel respecte les préconditions de ce qu'il appelle, et chaque boucle et
  chaque récursion se termine. Environ 290 d'entre elles, surtout dans le lexer et le parser, énoncent
  aussi un fait sur leur résultat (`ensures` ou `property`), prouvé lui aussi. Le `quod` que vous téléchargez est ce compilateur,
  compilé en code natif, et le bac à sable l'exécute dans le navigateur. Il se recompile
  lui-même à l'identique ; la
  traduction vers Python, C# et Rust est validée par des tests.

**Un noyau de règles prouvées dans une application ordinaire.** Une application de bureau, un site,
un jeu ou un service garde sa technologie habituelle. Quod porte les règles qui doivent être justes
dans tous les cas (prix, droits, quotas, dates), et l'application appelle le Python, le C# ou le Rust
généré comme n'importe quel code. Un programme entier peut aussi s'écrire en Quod, puisque ses
entrées et sorties passent par les capacités : le plus grand est son propre compilateur.

**Qui fait quoi.** La personne décide de ce qui est voulu ; Quod garantit que c'est dit sans
ambiguïté, puis que c'est tenu. Ce qui reste à relire est un contrat, pas le code.

**La composition plutôt que l'héritage.** Avec l'héritage, la méthode qu'un appel exécute dépend
d'une classe qui sera peut-être écrite plus tard, et une preuve sur l'appelant doit tenir pour toutes
les redéfinitions. Quod se construit avec des fonctions, des structures, des énumérations, des
génériques et des interfaces. Une interface porte des contrats, chaque implémentation prouve qu'elle
les tient, et l'appelant est prouvé une seule fois, pour toutes, y compris celles qui seront écrites
plus tard :

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base                  // aucune remise n'augmente un prix
}

struct Reduced { percent: nat }

implement Rate for Reduced {                 // prouvée : elle tient la promesse
  fn price(self, base: nat) -> nat {
    if self.percent >= 100 { 0 } else { base - base * self.percent / 100 }
  }
}

fn saved(rate: Rate, base: nat) -> nat       // prouvée une fois, pour toutes les remises
  ensures result + rate.price(base) == base
{
  base - rate.price(base)
}
```

Elle devient une interface en C#, une classe en Python et une énumération avec des méthodes en Rust
([référence](../spec/quodlang.fr.md#interfaces)).

## Quod en un programme

```rust
fn binary_search(xs: seq<int>, target: int) -> int
  requires forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]   // triée
  ensures -1 <= result < len(xs)
  ensures result >= 0 ==> xs[result] == target
  ensures result == -1 ==> forall i in 0..len(xs): xs[i] != target
  loose (r1, r2) => (r1 == -1) == (r2 == -1)   // n'importe quel indice d'un doublon convient
{
  let mut lo = 0;
  let mut hi = len(xs);
  while lo < hi
    invariant 0 <= lo <= hi <= len(xs)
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

```
$ quod check binary_search.quod
verified: 34 proof obligation(s) proved; 2 of 2 contract(s) determine their result (1 of them up to a declared 'loose'); how the contracts are stated: 2 by properties; loose: binary_search (xs = [5, 5], target = 5: 0 or 1)
```

(Le fichier contient aussi deux petites fonctions, `sum` et `max_of`, d'où « 2 of 2 ». Le témoin après `loose` montre ce qu'est la liberté : deux résultats que le contrat accepte, ici 0 ou 1.)

Chaque indice, chaque invariant, la terminaison et les postconditions sont prouvés. Et le contrat
est **complet** : deux résultats différents ne peuvent pas le satisfaire tous les deux, sauf là où
`loose` déclare la liberté (les doublons). Un contrat qui en dit trop peu ne compile pas, et le
compilateur montre pourquoi :

```rust
fn clamp(x: int, lo: int, hi: int) -> int
  requires lo <= hi
  ensures lo <= result <= hi
{
  if x < lo { lo } else if x > hi { hi } else { x }
}
```

```
$ quod check clamp_weak.quod
clamp_weak.quod(1,1): error: in clamp: the contract accepts two different results for the same input: add ensures clauses until only the intended result is allowed, or declare the freedom with 'loose'
    witness: x = 0, lo = 0, hi = 1, result_a = 1, result_b = 0
rejected: 1 proof obligation(s) proved; 0 of 1 contract(s) determine their result, 1 underspecified; how the contracts are stated: 1 by properties
```

Pour `x = 0` dans `[0, 1]`, `0` (la bonne réponse) et `1` satisfont tous deux le contrat : il lui
manque « `result == x` quand `x` est déjà dans l'intervalle ».

`quod build fichier.quod --target python` produit ensuite un module Python : les contrats prouvés
deviennent de la documentation, pas des vérifications à l'exécution.
`--target csharp` produit du C# dans la version demandée par `--csharp-version` (la plus récente par défaut ; `7.3` pour .NET Framework 4.7.2 ; pour le construire avec un projet .NET, voir [Quod.Build](../packaging/Quod.Build/README.md)) : le `int` de Quod est un `long`
calculé en `checked`, et un dépassement lève une exception au lieu de rendre un résultat faux (`i32` et
`i64` ont leurs bornes prouvées) ; `--int big` en fait un `BigInteger`, exact à toute taille.

`--target rust` produit du Rust : un fichier par module (`app.rs`, avec `option.rs`, `strings.rs`... pour ce
qu'il importe), à déclarer côte à côte dans une crate (`mod app; mod option;` dans `main.rs` ou `lib.rs`) ; le
petit runtime est dans le fichier du module racine. Le `int` de Quod est un `i64` calculé avec des opérations
vérifiées (un dépassement provoque une panique), ou avec `--int big` un `Int` exact du runtime ; une chaîne est une
suite de `char` ; un paramètre est emprunté. Seule la bibliothèque standard de Rust est nécessaire, sauf pour le
réseau : un programme qui importe `net` demande `ureq = "2"` (HTTPS par rustls) dans son `Cargo.toml`, et
`quod build` le rappelle.

## Capacités

Une fonction Quod est pure tant qu'elle ne reçoit pas de capacité. Depuis la 0.6, la console en est une : `console.say` écrit une ligne et `console.read_line` en lit une, et le contrat dit ce qui est écrit et ce qui reste à lire. Depuis la 0.7, les fichiers aussi : `files.read_file`, `files.write_file` et `files.delete_file`, dans un dossier choisi par celui qui exécute le programme, avec un contrat qui dit ce que deviennent les fichiers (`quod run` exécute un programme sur l'entrée standard et sur un dossier ; le Python et le C# générés prennent des flux et une racine). Depuis la 0.8, l'horloge et le hasard aussi : `clock.ticks` lit une horloge monotone (un contrat peut compter qu'elle ne recule jamais, donc une durée n'est jamais négative), `clock.unix` la date, et `rand.below` tire un nombre dans un intervalle, dont on ne sait rien d'autre : une fonction qui rend un tirage déclare sa liberté avec `loose`. Depuis la 0.10, le réseau aussi : `net.get` et `net.post` envoient une requête HTTP par une `Net` que celui qui exécute le programme a faite avec les hôtes qu'elle peut contacter (`quod run --allow-host api.example.com` ; aucun par défaut ; `--header api.example.com "Authorization: Bearer ${TOKEN}"` ajoute un secret que le programme ne voit jamais, lu dans l'environnement), et un contrat dit exactement quelles requêtes une fonction envoie (`net.sent(result) == net.sent(n) + [("GET", url, "")]`). Depuis la 1.3, les autres programmes aussi : `process.run` et les sessions (`start`, `write`, `read_line`, `stop`) ne lancent que les programmes que l'utilisateur a autorisés (`--allow-program NOM=CHEMIN`). Voir la [note de conception](design/capacites.fr.md).

## Ce qui est prouvé, ce qui est testé

- **Prouvé, pour toutes les entrées que le contrat accepte :** les postconditions, les invariants de boucle, la terminaison, chaque indice et chaque division, et les bornes de `i32` et `i64`. Le contrat lui-même est contrôlé : il doit déterminer le résultat, ou déclarer sa liberté. Z3 tranche, sur les règles que le vérificateur lui donne, et une absence de réponse de Z3 veut dire « non prouvé ».
- **Testé : la traduction vers Python, C# et Rust.** Les tests lancés à chaque release tirent des entrées au hasard, exécutent le code généré dans les trois langages et comparent ses résultats à ceux de l'évaluateur de Quod. Ils portent sur les générateurs du premier compilateur ; ceux écrits en Quod, que vous téléchargez, leur ont été comparés quand ils ont été écrits : la même sortie, fichier par fichier, sur plus de 2 400 fichiers pour chaque langage. Les générateurs sont prouvés sans erreur à l'exécution, mais leurs contrats n'énoncent pas que la traduction garde le sens d'un programme. Le plus grand test est le compilateur lui-même : traduit en Rust, il se recompile à l'identique.
- **Décidé par une personne :** que le contrat dit bien ce qui était voulu. C'est le rôle du sceau.

`quod check` garde en mémoire les preuves des modules importés qui n'ont pas changé, pour gagner du temps pendant le travail ; `quod build` prouve à nouveau tout le programme, si bien que ce qui est construit vient toujours d'une preuve faite à l'instant.

Pour surveiller aussi un contrat là où le code s'exécute, `quod build --check-requires all` contrôle les préconditions à l'entrée, et `--runtime-checks` couvre les fonctions qui ne sont pas prouvées.

## Bon à savoir

- **La composition plutôt que l'héritage de classes :** structures, énumérations, `match`, génériques, et des interfaces dont chaque implémentation prouve qu'elle tient les contrats ([pourquoi](#ce-que-quod-apporte)).
- **Une preuve qui échoue ne bloque pas une livraison.** Certains programmes corrects (arithmétique non linéaire, quantificateurs profonds) demandent un lemme ou un `assert` pour être prouvés, et c'est le travail de l'agent. En attendant, `quod build --runtime-checks` construit quand même le programme : il nomme les fonctions qui ne sont pas prouvées, et leurs contrats sont vérifiés à l'exécution, donc une promesse rompue lève une erreur au lieu de rendre un résultat faux. Sans cette option, seul un programme prouvé est construit. Un contrat qui en dit trop peu est refusé dans les deux cas.
- **Durée :** la vérification prend de quelques secondes à une minute sur des programmes de quelques centaines de lignes.
- **Plateformes :** Windows x64, Linux x64 et macOS sur puce Apple. Chaque release est construite et ses tests passés sur les trois par la CI ; l'usage à la main s'est surtout fait sous Windows, donc dites-nous si quelque chose ne marche pas ailleurs.

## Voisinage

- **Dafny, F\*, Lean, Verus** : langages à vérification intégrée ; Dafny est la référence de la
  phase 0, et l'encodage des séquences de Quod suit ses axiomes.
- **Qualité des spécifications écrites par des LLM** : le test symbolique de spécifications
  Dafny de Lahiri ([FMCAD 2024](https://arxiv.org/abs/2406.09757)) est l'ancêtre direct de la
  recherche de témoins ; voir aussi MutDafny, nl2postcond, Clover et le programme « intent
  formalization », résumés dans [docs/related-work.md](related-work.md).
- **Unison** : code adressé par contenu.
- **[Warrant](https://github.com/mv2a/warrant)** : protocole de preuves pour du code écrit par des
  agents, agnostique du langage. Très proche dans l'intention ; Quod se place une couche en
  dessous (le langage lui-même) et pourrait en être un producteur de preuves.
