# Quodlang, un langage vérifié pour les agents IA

*[English](README.md) · Français*

Quodlang est son nom complet, **Quod** pour faire court ; la commande est `quod`. Site : [quod-lang.github.io/quodlang](https://quod-lang.github.io/quodlang/) (en anglais).

*Quod erat demonstrandum* : un langage de programmation conçu pour être **écrit par des agents IA**
et **vérifié par la machine**. Le programme arrive avec sa démonstration.

[![Quod dans une vraie session de Claude Code : l'agent écrit la preuve, vous approuvez la promesse (vidéo, 2 min 18)](site/video.png)](https://www.youtube.com/watch?v=spH4C0h6qOw)

*Une vraie session, 2 min 18, en anglais : l'agent écrit le code et sa preuve, une personne scelle le contrat, et une
demande qui le contredit plus tard s'arrête là.*

> **État : Quod 1.12.0, un langage jeune, qui avance.**
> `pip install quodlang`, ou [le télécharger](https://github.com/quod-lang/quodlang/releases/latest) (Windows, Linux, macOS ; z3 est inclus), ou
> [l'essayer dans le navigateur](https://quod-lang.github.io/quodlang/playground/).
> L'[extension VS Code](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang) contient Quod et z3, et un exemple en un clic : rien d'autre à installer.
> Première visite ? [Votre première règle](docs/first-rule.fr.md) prend dix minutes, et commence dans le navigateur.
> **Les retours et les rapports de bogues sont ce qui l'aide le plus.**

## Ce qui marche aujourd'hui

- **Les preuves.** Le compilateur vérifie les types, prouve les contrats avec Z3, et contrôle que chaque contrat détermine
  son résultat.
- **Trois cibles.** Le code prouvé est compilé vers Python, C# et Rust.
- **Le langage.** Des dictionnaires et des ensembles, des types récursifs, `match`, des modules, des interfaces qui
  portent des contrats. Les fonctions sont pures,
  sauf celles qui reçoivent une capacité : la console, les fichiers, l'horloge, le hasard, le réseau ou d'autres programmes.
- **Son propre compilateur.** Il est écrit en Quod et vérifié ([selfhost/](selfhost/)) : le `quod` que vous téléchargez est
  ce compilateur, compilé en code natif.
- **Les agents.** À partir de la seule référence, ils y ont écrit des programmes de 300 lignes. Ce qui a été mesuré est
  [plus bas](#ce-quon-a-appris-jusquici). Quod marche avec tout agent capable de lancer un serveur MCP local : Claude Code a un
  [plugin](plugins/quod/README.md), et le guide MCP donne la [configuration pour Codex CLI, Cursor, VS Code et
  Gemini CLI](docs/mcp.fr.md#les-autres-agents).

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
  [style de chaque contrat](spec/quodlang.fr.md#style-des-contrats) et avertit quand l'un ne fait que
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
([référence](spec/quodlang.fr.md#interfaces)).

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
clamp_weak.quod(4,1): error: in clamp: the contract accepts two different results for the same input: add ensures clauses until only the intended result is allowed, or declare the freedom with 'loose'
    witness: x = 0, lo = -1, hi = 0, result_a = 0, result_b = -1
rejected: 1 proof obligation(s) proved; 0 of 1 contract(s) determine their result, 1 underspecified; how the contracts are stated: 1 by properties
```

Pour `x = 0` dans `[-1, 0]`, `0` (la bonne réponse) et `-1` satisfont tous deux le contrat : il lui
manque « `result == x` quand `x` est déjà dans l'intervalle ».

`quod build fichier.quod --target python` produit ensuite un module Python : les contrats prouvés
deviennent de la documentation, pas des vérifications à l'exécution.
`--target csharp` produit du C# dans la version demandée par `--csharp-version` (la plus récente par défaut ; `7.3` pour .NET Framework 4.7.2 ; pour le construire avec un projet .NET, voir [Quod.Build](packaging/Quod.Build/README.md)) : le `int` de Quod est un `long`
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

Une fonction Quod est pure tant qu'elle ne reçoit pas de capacité. Depuis la 0.6, la console en est une : `console.say` écrit une ligne et `console.read_line` en lit une, et le contrat dit ce qui est écrit et ce qui reste à lire. Depuis la 0.7, les fichiers aussi : `files.read_file`, `files.write_file` et `files.delete_file`, dans un dossier choisi par celui qui exécute le programme, avec un contrat qui dit ce que deviennent les fichiers (`quod run` exécute un programme sur l'entrée standard et sur un dossier ; le Python et le C# générés prennent des flux et une racine). Depuis la 0.8, l'horloge et le hasard aussi : `clock.ticks` lit une horloge monotone (un contrat peut compter qu'elle ne recule jamais, donc une durée n'est jamais négative), `clock.unix` la date, et `rand.below` tire un nombre dans un intervalle, dont on ne sait rien d'autre : une fonction qui rend un tirage déclare sa liberté avec `loose`. Depuis la 0.10, le réseau aussi : `net.get` et `net.post` envoient une requête HTTP par une `Net` que celui qui exécute le programme a faite avec les hôtes qu'elle peut contacter (`quod run --allow-host api.example.com` ; aucun par défaut ; `--header api.example.com "Authorization: Bearer ${TOKEN}"` ajoute un secret que le programme ne voit jamais, lu dans l'environnement), et un contrat dit exactement quelles requêtes une fonction envoie (`net.sent(result) == net.sent(n) + [("GET", url, "")]`). Depuis la 1.3, les autres programmes aussi : `process.run` et les sessions (`start`, `write`, `read_line`, `stop`) ne lancent que les programmes que l'utilisateur a autorisés (`--allow-program NOM=CHEMIN`). Voir la [feuille de route](#feuille-de-route) et la [note de conception](docs/design/capacites.fr.md).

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

## Contenu

| Dossier de ce dépôt | Contenu |
|---|---|
| [selfhost/](selfhost/) | Le compilateur **écrit en Quod** et vérifié, qui est le `quod` que vous téléchargez : de l'analyse lexicale à la vérification, et les générateurs Python, C# et Rust ; compilé en code natif par son propre générateur Rust ([notes](selfhost/NOTES.md)) |
| [src/Quod/](src/Quod/) | Le premier compilateur, en **F#**, gardé tel qu'il était à la 1.3 et toujours testé : analyse, typage, vérification (Z3 en SMT-LIB), contrôle de complétude, génération Python, C# et Rust, serveur MCP |
| [tests/](tests/) | Les tests du compilateur (xUnit), dont des tests différentiels du Python et du Rust générés contre l'évaluateur |
| [spec/](spec/) | Le langage : [référence](spec/quodlang.fr.md) (ce qui existe, tenue à jour), [brouillon du noyau](spec/kernel.fr.md) (où il va) |
| [examples/](examples/) | Des programmes qui se vérifient, [des programmes qui doivent être rejetés](examples/bugs/), [un Tétris aux règles prouvées](examples/tetris/) et [un devis](examples/quote/), en Python, C# et Rust, et [une carte cadeau sur une base de données](examples/giftcard/) que deux caisses utilisent en même temps, et [la barrière devant un agent](examples/refund/) qui demande des remboursements |
| [bench/](bench/README.fr.md) | **VerifBench** : la phase 0 (Python contre Dafny, écrits par des agents), et [les six tâches en Quod](bench/quod/README.fr.md), à la main et par un agent |

## Installer et essayer

Avec Python sur votre machine :

```bash
pip install quodlang
```

Vous obtenez la commande `quod` (z3 est dedans, et ce que Quod génère n'a pas besoin du paquet), pour Windows x64, macOS sur puce Apple et
Linux x64 (glibc 2.35 ou plus récente : Ubuntu 22.04, Debian 12). Commencez par [votre première règle](docs/first-rule.fr.md).

Sans Python : [télécharger le paquet de votre système](https://github.com/quod-lang/quodlang/releases/latest) (Windows x64, Linux x64, macOS
sur puce Apple), le décompresser, et lancer `quod` depuis ce dossier : z3 est à côté, rien d'autre
à installer. `quod` n'est pas dans votre `PATH` : depuis le dossier décompressé, lancez `./quod` (`.\quod` dans PowerShell), ou ajoutez le dossier à votre `PATH`. Les `examples/` ci-dessous sont dans le paquet. Sous macOS, les binaires ne sont pas signés : lancer d'abord
`xattr -d com.apple.quarantine quod z3` dans le dossier.

```bash
./quod check examples/binary_search.quod
./quod build examples/prefix_sums.quod --target python
```

Puis écrivez la vôtre : [Votre première règle](docs/first-rule.fr.md).

Depuis un agent IA, sans shell : `quod mcp` est un serveur MCP. Le [guide](docs/mcp.fr.md) donne la configuration pour
chaque agent, et une section à copier dans AGENTS.md. Nous utilisons Quod avec Claude Code et Claude Desktop ; si vous l'essayez avec un
autre agent, [dites-nous ce que ça a donné](https://github.com/quod-lang/quodlang/issues).

Le `quod` des releases est le compilateur de [selfhost/](selfhost/), construit par le workflow de release. Ce qui suit
construit le premier compilateur, en F#, qui donne les mêmes résultats. Pour le compiler depuis les sources, il faut le [SDK .NET 10](https://dotnet.microsoft.com/download)
et la chaîne native qu'utilise Native AOT (sous Windows, les outils C++ de Visual Studio), et
[Z3](https://github.com/Z3Prover/z3/releases) pour vérifier (sur le `PATH`, à côté de `quod`, ou
dans `QUOD_Z3` ; les versions publiées utilisent la 4.12.1, aussi sur PyPI sous le nom
`z3-solver`).

```bash
dotnet publish src/Quod -c Release -r win-x64 -o artifacts/aot
```

Avec `linux-x64` ou `osx-arm64` pour un autre système. Puis :

```bash
artifacts/aot/quod check examples/binary_search.quod
```

Sans accès à NuGet (hors ligne, ou derrière un réseau restreint), Native AOT est hors de portée :
il lui faut le paquet ILCompiler. Compiler alors un programme .NET ordinaire, qui ne demande aucun
paquet à télécharger (FSharp.Core est livré avec le SDK, dans `sdk/<version>/FSharp/library-packs`),
et le lancer avec le runtime .NET 10 :

```bash
dotnet build src/Quod -c Release -p:PublishAot=false
dotnet src/Quod/bin/Release/net10.0/quod.dll check examples/binary_search.quod
```

## Ce qu'on a appris jusqu'ici

*L'idée, les mesures et ce qui manque (en anglais) : [A compiler that refuses a contract that says too little](https://dev.to/malek_aitouaret_f026758c/a-compiler-that-refuses-a-contract-that-says-too-little-5521) (dev.to). La phase 0 en détail (en anglais) : [Green proofs, empty promises: when AI agents write their own specifications](https://dev.to/malek_aitouaret_f026758c/green-proofs-empty-promises-when-ai-agents-write-their-own-specifications-59lf) (dev.to).*

- **Phase 0, Dafny.** Sommé d'écrire du Dafny *vérifié*, un modèle plus petit a produit des
  contrats qui se prouvent mais ne disent presque rien : 5 sur 8 ne contraignaient qu'une longueur,
  un format ou une forme. L'une de ces méthodes était fausse, et la preuve ne l'a pas vu. D'où le
  [pilier 5](spec/kernel.fr.md#5-spécifications-complètes) de Quod : chaque contrat doit déterminer
  son résultat.
- **Quod 0.1, par un agent.** Avec pour seul document la
  [référence du langage](spec/quodlang.fr.md#le-langage), un agent a écrit les six tâches VerifBench
  sans chaînes de caractères ; les six se vérifient et passent les tests cachés
  ([passage quod1](bench/quod/README.fr.md#un-agent-les-écrit)). Aucun contrat faible n'est passé.
- **Un contrat complet peut encore dire comment plutôt que quoi.** Dans ce passage, quatre des six définissaient
  le résultat par une seconde implémentation, ou recopiaient le corps. `quod check` signale
  désormais le [style de chaque contrat](spec/quodlang.fr.md#style-des-contrats) (propriétés,
  modèle, recopie, aucun), avec un avertissement pour les deux derniers.
- **Un agent plus petit trouve les trous.** Un passage avec Haiku a trouvé trois manières de
  contourner le contrôle de complétude (un contrat qu'aucun modèle du solveur ne réfutait, un
  `loose` qui accepte tout, pas d'ensures du tout), toutes désormais détectées.
- **Des programmes plus grands.** Deux modèles ont écrit des moteurs de facturation d'environ 300
  lignes sur trois modules : 24 sur 24 vérifiés et conformes à un oracle
  ([rapport](bench/runs/t9-billing/report.md)). Règles et oracle ont le même auteur que le
  compilateur : un test écrit par quelqu'un d'autre est la prochaine étape.
- **Tâches inédites : demandé, ou imposé.** Sur 72 passages à six tâches nouvelles
  ([rapport](bench/runs/t7-heldout/report.md)), chaque consigne, en Dafny comme en Quod, demandait à
  l'agent des contrats qui capturent entièrement le résultat, et sur ces tâches il l'a fait : aucun
  contrat accepté n'était faux, dans aucun bras. Ce qui a séparé les bras, c'est ce qui pouvait être
  vérifié : les 33 contrats Quod acceptés ont tous pu être confrontés à des résultats faux, contre 25
  sur 36 en Dafny, et l'outil lui-même a établi que 26 sur 33 déterminent leur résultat (ou
  déclarent leur liberté), contre 12 sur 36 pour ceux de Dafny. Dafny n'a pas ce contrôle : ces 12 ont été établis en
  appliquant celui de Quod aux contrats Dafny ([instrument](bench/dafny-complete/)), que l'un des deux bras Dafny
  devait utiliser pendant l'écriture (4 sur 18 sans lui, 8 sur 18 avec). La phase 0 montre ce qui arrive quand la
  consigne ne le demande pas : 5 contrats sur 8 ne disaient presque rien, et ils étaient vérifiés.
  Quod ne dépend pas de la consigne : un contrat qui en dit trop peu ne compile pas. Dire si le contrat est bien
  ce qui était voulu revient à la personne, et c'est le rôle du sceau : une
  personne vérifie l'intention une fois, le prouveur y tient le code.
- **Le vérificateur est relu publiquement.** Quatre revues adverses (par un modèle de langage, avec
  des programmes rejouables) ont cherché des fausses preuves. Elles en ont trouvé, dont un axiome de
  longueur trop fort et un z3 qui répondait `unsat` après une vérification interrompue ; chacune a
  été corrigée. La quatrième, de la 0.4.0, n'en a trouvé aucune dans la construction par défaut.
  Comme pour tout vérificateur, d'autres revues sont les bienvenues.

## Feuille de route

0. **Mesurer** (fait) : la vérification réduit-elle les bugs échappés, à quel coût ?
1. **Quod 0.1** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.1.0)) : fonctions pures sur entiers, booléens,
   séquences et tuples, avec contrats, lemmes (des preuves, effacées du code généré), contrôle de
   complétude et génération Python ; depuis la 0.1.1, un serveur MCP, pour que les agents écrivent
   et vérifient du Quod comme un outil ([docs/mcp.fr.md](docs/mcp.fr.md)).
2. **Quod 0.2** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.2.0)) : une génération C# et un paquet MSBuild, pour livrer des fonctions prouvées dans des bases de code
   .NET existantes, et un dialogue plus fiable avec le solveur.
3. **Quod 0.3** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.3.0)) : modules, caractères et chaînes avec une bibliothèque standard en Quod, `i32` et `i64`, structures, énumérations, `match` et génériques.
4. **Quod 0.4** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.4.0)) : entiers C# en `long` contrôlé, limites comptées en opérations du solveur plutôt qu'en temps. Ce que cette ligne annonçait avant (capacités, contrats scellés, dictionnaires et ensembles, types raffinés généraux) passe en 0.5 et 0.6.
5. **Quod 0.5** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.5.0)) : `map<K, V>` et `set<T>`, avec `sorted` comme seul moyen de les parcourir, et une bibliothèque `maps` en Quod.
6. **Quod 0.6** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.6.0)) : les capacités, d'abord la console (aucune autorité ambiante : une fonction n'écrit et ne lit qu'au travers d'une `Console` qu'elle reçoit, utilisée une fois), `quod run`, et des preuves sur les chaînes longues qui n'expirent plus.
7. **Quod 0.7** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.7.0)) : les fichiers comme capacité, et les chaînes ou listes de nombres comme valeurs d'un dictionnaire en C#.
8. **Quod 0.8 à 0.13** ([publié](https://github.com/quod-lang/quodlang/releases)) : l'horloge et le hasard (0.8), la version de C# (0.9), le réseau (0.10, avec les secrets gardés par l'hôte en 0.11), les contrats scellés (0.12 : `quod seal` enregistre un contrat, et un programme dont le contrat diffère est refusé avant que rien ne soit prouvé), les propositions (0.13 : un agent écrit un contrat plus fort à la place d'un contrat scellé, `quod check` prouve qu'il le raffine, une personne l'accepte avec `quod seal --accept`).
9. **Quod 0.14** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.14.0)) : les types récursifs (arbres, listes, une expression et une instruction qui se contiennent l'une l'autre), avec `decreases t` sur un arbre et les mesures en plusieurs parties, `decreases a, b` : ce dont un compilateur écrit en Quod a besoin d'abord.
   **Quod 0.15** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v0.15.0)) : `match` en instruction, dont les cas sont des blocs : une preuve par induction sur un arbre s'appelle sur les parties que chaque cas nomme.
   **Quod 0.15.1** : le lexer de Quod, écrit en Quod et vérifié ([selfhost/lexer.quod](selfhost/lexer.quod)), donne les mêmes tokens que celui du compilateur sur tous les fichiers `.quod` du dépôt ; `property` énonce un fait sur la définition d'une fonction-expression.
   **Quod 0.15.3** : un module importé qui n'a pas changé n'est pas reprouvé, et `quod check --function NOM` prouve une seule fonction. **Quod 0.15.2** : le parser et le vérificateur de types de Quod, écrits en Quod et vérifiés ([selfhost/](selfhost/)), donnent les mêmes arbres, erreurs et arbres typés que ceux du compilateur ; les écrire a révélé quatre défauts du compilateur, corrigés. Depuis, le générateur de Python en Quod ([selfhost/codegen.quod](selfhost/codegen.quod), vérifié) donne le même Python que le compilateur, et le compilateur de Quod en Quod se compile lui-même : le Python qu'il écrit pour lui-même réécrit le même Python.
10. **Quod 1.0** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.0.0)) : le compilateur de Quod est écrit en Quod et vérifié, du texte d'un programme à son verdict : lexer, parser, modules, vérificateur de types, vérificateur et générateur de Python ([selfhost/](selfhost/), [notes](selfhost/NOTES.md)). Le vérificateur en Quod écrit ce que lit z3 et transforme les réponses de z3 en rapports ; un petit hôte en Python lance z3 et affiche. Sur 41 programmes, il donne les mêmes rapports que `quod check`.
   **Quod 1.0.1** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.0.1)) : le générateur C# en Quod, le même C# que celui du compilateur, octet pour octet ; un plantage du vérificateur corrigé.
   **Quod 1.1** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.1.0)) : une génération Rust, vers le code natif et WASM : modules, capacités (le réseau par rustls), `--int big` et `--runtime-checks`.
   **Quod 1.2** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.2.0)) : le `quod` téléchargé est le compilateur écrit en Quod, compilé en code natif par son propre générateur Rust (écrit en Quod lui aussi) ; le [bac à sable](https://quod-lang.github.io/quodlang/playground/) fait tourner le même compilateur et Z3 dans le navigateur, en WebAssembly.
   **Quod 1.3** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.3.0)) : tout `quod` est écrit en Quod, de la ligne de commande au code de sortie ; environ 200 lignes de Rust lui donnent ses capacités. Le compilateur se construit lui-même : le `quod` de la dernière version l'écrit en Rust, le résultat l'écrit à nouveau, et le Rust ne doit pas changer. La capacité `process` (lancer un programme autorisé par celui qui lance le vôtre, ou dialoguer avec lui), les arguments de la ligne de commande et le code de sortie ; un budget de temps que z3 ne peut pas dépasser.
   **Quod 1.4** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.4.0)) : des interfaces qui portent des contrats : chaque implémentation prouve qu'elle les tient, l'appelant est prouvé une seule fois, et une personne peut les sceller. En C#, en Python et en Rust.
   **Quod 1.5** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.5.0)) : les lois, une promesse d'interface qui lie plusieurs appels (une remise garde l'ordre des prix) : chaque implémentation la prouve, un appelant s'en sert comme d'une étape de preuve, et une personne peut la sceller. Depuis la 1.5.1, `quod run` reprouve tout ce qu'il exécute, comme `quod build`.
   **Quod 1.6** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.6.0)) : un contrat qui se contredit est signalé comme tel, avec les clauses en conflit, au lieu d'une preuve qui échoue ; `quod run FICHIER --function NOM -- VALEURS` appelle une fonction avec des valeurs tapées en ligne de commande.
   **Quod 1.7** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.7.0)) : les résultats qu'une personne attend sont scellés avec les contrats ; `quod examples` nomme les champs des structs et regarde dans ce qu'un quantificateur compare ; [un Tétris aux règles prouvées](examples/tetris/).
   **Quod 1.8** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.8.0)) : une `spec fn` nomme une règle qui dit « pour tout », pour les contrats seulement ; une fonction que seuls des lemmes décrivent est exécutée pour trouver un résultat faux qu'ils acceptent ; [un devis au prix prouvé](examples/quote/).
   **Quod 1.9** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.9.0)) : `quod examples` dit d'où vient chaque résultat (la clause qui décide, le calcul, l'entrée la plus proche qui le change) ; un contrat dont le résultat contient plusieurs listes est tranché champ par champ ; une erreur de syntaxe ou de type montre sa ligne.
   **Quod 1.10** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.10.0)) : `quod examples` montre un choix qui ne change rien au bout du compte, comme une remise perdue sous un plafond ; une vérification dont les essais tournent beaucoup en boucle prend environ un tiers du temps.
   **Quod 1.11** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.11.0)) : `quod diff` dit quels résultats changent entre deux versions d'une règle, pour quelles entrées, et le prouve : entre deux fichiers, avec la règle scellée, ou depuis une version dans Git ; `quod seal` le montre avant de remplacer une règle.
   **Quod 1.12** ([publié](https://github.com/quod-lang/quodlang/releases/tag/v1.12.0)) : `quod check` raconte comment un programme peut arriver à un contre-exemple, étape par étape ; `quod diff` dit d'où vient un changement ; `pip install quodlang` ; [une carte cadeau sur une base de données](examples/giftcard/), deux caisses à la fois.
11. **Ensuite** : les interfaces qui en contiennent d'autres.

Le développement se fait en public. Si vous écrivez du Dafny, ou laissez des agents écrire du code
auquel vous devez faire confiance, issues et discussions sont les bienvenues.

## Licence

Quod est et restera **libre et gratuit**.

- Compilateur, outils et banc de mesure : **[Apache 2.0](LICENSE)**, permissive, avec une clause
  de brevets qui protège les utilisateurs.
- Spécification du langage ([spec/](spec/)) : **[CC BY 4.0](spec/LICENSE)** : chacun peut en
  écrire sa propre implémentation, en citant la source.

## Voisinage

- **Dafny, F\*, Lean, Verus** : langages à vérification intégrée ; Dafny est la référence de la
  phase 0, et l'encodage des séquences de Quod suit ses axiomes.
- **Qualité des spécifications écrites par des LLM** : le test symbolique de spécifications
  Dafny de Lahiri ([FMCAD 2024](https://arxiv.org/abs/2406.09757)) est l'ancêtre direct de la
  recherche de témoins ; voir aussi MutDafny, nl2postcond, Clover et le programme « intent
  formalization », résumés dans [docs/related-work.md](docs/related-work.md).
- **Unison** : code adressé par contenu.
- **[Warrant](https://github.com/mv2a/warrant)** : protocole de preuves pour du code écrit par des
  agents, agnostique du langage. Très proche dans l'intention ; Quod se place une couche en
  dessous (le langage lui-même) et pourrait en être un producteur de preuves.
