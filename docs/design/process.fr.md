# Lancer un programme, et le pilote du compilateur en Quod : note de conception

État : proposition relue et acceptée (2026-12-12). **Étape 1 faite** (2026-12-12) : `args: seq<string>` en premier paramètre de `main` (`quod run fichier.quod -- a b`), un `int` rendu en dernier comme code de sortie, et `console.say_error`, dans le compilateur F#, le compilateur en Quod (évaluateur, runtimes Python, C# et Rust) et le `quod` natif, identiques sur six exécutions et cinq cibles de `quod build`. Écart avec la proposition : la sortie d'erreur **n'est pas dans le modèle** (pas de `console.errors(c)`). Un champ de plus dans `Console` obligerait tout contrat existant qui utilise la console à dire aussi ce qu'il fait de ces lignes, sous peine d'être déclaré incomplet : ce serait casser les programmes publiés. Les messages d'erreur sont pour celui qui exécute le programme ; un contrat n'en dit rien.

**Étape 4 commencée** (2026-12-12) : le JSON en Quod (`selfhost/json.quod`, prouvé), identique à `json.rs` sur
43 030 textes (valeurs, messages d'erreur, sorties compacte et indentée) ; seuls les quatre espaces de JSON sont
admis, comme dans le F#.
La ligne de commande (`selfhost/cli.quod`, prouvée : les options, la commande choisie, le texte d'usage), identique à `main.rs` sur 100 000 lignes de commande aléatoires.
Le hachage des clés du cache : `stdlib/hash.quod` définit `hash.sha256` en Quod (le modèle des preuves), le code généré appelle celui de la cible, comme pour les capacités ; l'évaluateur en Quod l'appelle aussi (dans le natif, le SHA-256 écrit à la main). Vérifier `hash` coûte une fois par dossier les exécutions d'essai du modèle (20 s en F#, 2 min en natif, faute de vitesse de l'évaluateur natif).
Les clés du cache (`selfhost/cache.quod`, prouvé : clé d'un module avec le même mémo que le driver, nom et lecture des entrées, regroupement par module, clé du verdict de `quod run`), identiques au driver sur 3 000 graphes de modules aléatoires. `files` a ce qu'il faut au pilote : `Files.unrooted()` côté hôte, `list_files`, et `try_write`, qui rend `false` au lieu d'échouer. Le cache est branché : `selfhost/store.quod`, prouvé, lit et écrit les entrées et les verdicts (ses contrats disent que rien n'est touché hors du dossier du cache), et le pilote Rust l'appelle à la place de son propre code ; mêmes fichiers, octet pour octet, que le F# et que l'ancien pilote.

La boucle de vérification (2026-12-15) : `selfhost/solver.quod` (la session z3, par la capacité `process`) et
`selfhost/prove.quod` (obligations, essais, complétude, budget), branchés dans le natif et le bac à sable, où
`driver.rs` ne garde qu'une enveloppe. Le texte des diagnostics, le résumé et le verdict viennent de
`selfhost/report.quod` ; un contrat y dit que « verified » exige qu'aucun diagnostic ne soit une erreur.

Le serveur MCP (2026-12-16) : `selfhost/mcp.quod` (les messages, les arguments, les réponses de chaque outil, la
recherche d'une section de la référence ; une notification ne reçoit jamais de réponse, c'est prouvé) et
`selfhost/values.quod` (les valeurs en JSON, et `quod contract`). Réponses identiques à l'ancien serveur sur
1 031 messages. `json.rs` et `contract.rs` ont disparu ; `mcp.rs` ne garde que les lignes lues, le fil de
travail et l'annulation, jusqu'au programme principal en Quod (`console.ready`).

L'enchaînement d'une vérification (2026-12-16) : `selfhost/check.quod` (le programme et ses modules, les contrats
scellés, les types, puis les preuves, une tâche à la fois, et le rapport) et `selfhost/habits.quod` (les places et les
habitudes d'écriture de Dafny après une erreur de syntaxe). L'hôte fait avancer les tâches une par une : entre deux, il
dit la progression et arrête un appel annulé. `driver.rs` passe de 895 à 223 lignes : z3, l'horloge, les chemins, les
options. Mêmes sorties que l'ancien pilote sur 271 sources fautives, sur sept programmes à modules (13 commandes
chacun, fichiers du cache et du code compris) et sur 26 scénarios de scellés (11 commandes chacun).

Le programme principal et `quod run` (2026-12-16) : `selfhost/command.quod` (les commandes, de la ligne de commande au
code de sortie, et les places où chercher z3), `selfhost/running.quod` (`quod run` : le programme tourne dans
l'évaluateur, ses appels passent par les capacités du compilateur ; un contrat dit que seuls des fichiers du dossier de
`--files` changent), `selfhost/generate.quod` (le code d'un programme vérifié) et `selfhost/paths.quod` (les chemins).
`main.rs` passe de 548 à 132 lignes, `driver.rs` de 223 à 100, et `run.rs` (521 lignes) disparaît : l'hôte donne les
arguments, l'environnement, la bibliothèque standard, la liste des fichiers de `--files` et les capacités. Mêmes
sorties, codes de retour et fichiers que l'ancien `quod` sur 125 commandes (console, fichiers, horloge, hasard, réseau,
programmes, scellés, code généré), à trois messages d'erreur près.

Le serveur de `quod mcp` (2026-12-16), dernière pièce : `selfhost/server.quod`. Le serveur ne vérifie rien lui-même :
il lance un second `quod`, l'ouvrier, par une session de `process`, lui donne les appels un par un et transmet ce qu'il
dit. Pendant ce temps il lit toujours son entrée (`console.ready`, qui n'attend pas), donc il répond aussitôt à un
`ping`, et un appel annulé est arrêté avec son ouvrier. C'est une troisième voie pour la question 3 plus bas : aucune
preuve n'a besoin de la console, et l'annulation n'attend pas la fin d'une obligation (l'ouvrier a 2 secondes, celles de
`process.stop`). En chemin, `process.stop` arrête aussi les programmes que le programme a lancés, sur les trois cibles :
sans cela, le z3 de l'ouvrier lui survivait. Réponses identiques à l'ancien serveur, sauf les quatre qui citent
`console.ready`. `mcp.rs` et `driver.rs` disparaissent.

**L'étape 4 est faite** : aucun code du compilateur n'est écrit hors de Quod. Il reste 205 lignes de Rust, qui donnent
au programme ce qu'il ne peut pas savoir (arguments, environnement, bibliothèque standard, z3) et ses capacités :
`bin/quod/main.rs`, `bin/quod/reference.rs` et `host.rs`, pour la page du bac à sable.

**Étape 3 faite** (2026-12-12) : `start`, `write`, `read_line`, `stop` dans `stdlib/process.quod`, les
runtimes Python, C#, Rust, `quod run` et le rejeu MCP (`{"replies": [...], "answers": [...]}`), F# et natif
identiques ; en WebAssembly, le runtime Rust demande ses programmes à la page (`quod_process`), et `playground/web/process.js` sert `z3` avec z3.wasm (essayé dans le navigateur : une session, deux questions, `sat` puis `unsat`). À savoir pour l'étape 4 : une chaîne d'appels prouvée
d'un bloc coûte vite cher à z3 (sept appels de session dans une fonction : environ 40 s pour une postcondition) ;
le pilote devra découper en petites fonctions, ou en boucles avec invariants.

**Étape 2 faite** (2026-12-12) : `process.run(p, nom, args, entrée)` dans la bibliothèque standard (`stdlib/process.quod`), les runtimes Python, C# et Rust, l'évaluateur (`quod run --allow-program NOM=CHEMIN`), le rejeu MCP (`quod_run`), dans le compilateur F#, le compilateur en Quod et le `quod` natif : mêmes sorties sur six exécutions, mêmes fichiers sur cinq cibles. Un nom non autorisé, ou un programme qui ne démarre pas, rend -1 et la raison sur la sortie d'erreur (pas d'arrêt du programme, à la différence de `net` : le pilote doit pouvoir dire « z3 introuvable » lui-même). En chemin, deux défauts du natif 1.2.0 corrigés : la recherche concrète de complétude construisait en entier le produit des petites valeurs avant d'en garder 30 (17 576 triplets de chaînes pour `net`) : vérifier un module qui importe `net` ne finissait pas ; et le résumé comptait des avertissements que le F# ne compte pas.

## Le but

Depuis la 1.2.0, le `quod` livré est le compilateur écrit en Quod. Autour de lui reste une coque écrite à la
main : environ 3 200 lignes de Rust (`selfhost/rust/src/driver.rs`, `host.rs`, `bin/quod/*.rs`), qui existent
aussi en Python (`selfhost/host/selfquod.py`, 611 lignes) et en C# (`selfhost/host/cs/Host.cs`, 703 lignes).
Ces trois copies divergent : l'oubli de `--require-contracts`, trouvé pendant la release 1.2.0, venait de
`selfquod.py` et était passé dans le Rust.

Le but : **aucun code propre au compilateur hors de Quod**. Le pilote (sessions z3, budget, cache de preuves,
diagnostics, scellés, ligne de commande, serveur MCP) est écrit une fois, en Quod, et prouvé ; il tourne sur
toutes les cibles, le bac à sable compris. Il reste des runtimes, ceux des capacités : génériques, petits,
écrits une fois par cible, partagés par tous les programmes Quod. Un langage pur a toujours besoin d'un hôte
qui exécute les effets ; ce qui change, c'est que cet hôte ne sait plus rien du compilateur.

Le même travail sert un utilisateur qui fait écrire par son agent un outil complet en Quod (un langage maison,
un convertisseur) : la partie non prouvée de son outil se réduit aux runtimes de Quod, relus une fois pour tous.

## Ce qu'il faut au pilote, mesuré

| Besoin | Aujourd'hui | Avec Quod |
|---|---|---|
| Lire les sources, et les modules importés | Rust, `std::fs` | `files` (voir la question des chemins absolus) |
| Cache de preuves, fichier de verrou des scellés | Rust, `std::fs` | `files` |
| Dialoguer avec z3 (deux sessions, push/pop, une sentinelle) | un trait `Z3`, un processus par session | **`process`, sessions** (nouveau) |
| Budget de temps | `std::time::Instant` | `clock` (existe) |
| Arguments de la ligne de commande | `std::env::args` | **nouveau** |
| Code de sortie | `std::process::exit` | **nouveau** |
| Messages sur la sortie d'erreur | `eprintln!` | **nouveau** : `console.say_error` |
| Trouver z3 (`--z3`, `QUOD_Z3`, à côté de l'exécutable) | Rust | le runtime de `process` (voir plus bas) |
| JSON (`--json`, MCP) | Rust, `json.rs` | Quod pur |
| Serveur MCP : lire les messages au fil de l'eau | Rust | `console.read_line` (le runtime Rust lit déjà ligne à ligne) |
| MCP : annuler un appel en cours | un second fil d'exécution | **question ouverte** |

`driver.rs` (1 371 lignes) ne contient aucun appel système : il parle à z3 par une interface. Les lancements de
processus tiennent en six endroits. L'essentiel du travail est donc d'écrire de la logique en Quod ; la
capacité `process` en est la condition, pas le gros du chantier.

## La capacité `process`

Même discipline que `net` : une fonction ne lance un programme que par un `Process` qu'elle reçoit ; il
s'utilise une fois (chaque opération rend le suivant) ; le modèle est la liste de ce qui a été envoyé ; ce que
le programme répond appartient au programme, et les contrats n'en supposent rien (`loose`).

**Les programmes sont des noms, pas des chemins.** Le code Quod écrit `process.run(p, "z3", ...)` ; c'est l'hôte
qui sait quel exécutable porte ce nom, et seuls les noms qu'il a autorisés se lancent (comme `--allow-host` pour
le réseau). Un agent ne peut donc lancer ni `rm` ni `powershell` si personne ne les a donnés. L'hôte autorise un
programme en sachant ce qu'il peut faire : z3 lit un fichier si on le lui demande, et le texte de la
spécification le dira.

Deux niveaux, dans cet ordre :

1. **Un appel complet** : `run(p, name, args, input) -> (Process, int, string, string)`, le code de sortie,
   la sortie et la sortie d'erreur. C'est ce qu'il faut à la plupart des outils.
2. **Une session**, pour un dialogue (z3 garde ses axiomes chargés d'une question à l'autre ; relancer z3 à
   chaque obligation renverrait des dizaines de milliers de lignes à chaque fois) :
   - `start(p, name, args) -> (Process, int)` : un numéro de session, ou -1 si le programme n'est pas autorisé
     ou ne démarre pas ;
   - `write(p, id, text) -> Process` ;
   - `read_line(p, id, ms) -> (Process, option.Option<string>)` : `None` à la fin de la sortie ou passé le délai,
     pour qu'une session bloquée n'arrête pas le pilote ;
   - `stop(p, id) -> (Process, int)` : ferme l'entrée, attend la fin (ou tue le programme), rend le code de sortie.

**Selon la cible :**
- Python : `subprocess` ; C# : `System.Diagnostics.Process` ; Rust : `std::process`. Le constructeur prend la
  table des noms autorisés : `Process.new({"z3": "/usr/bin/z3"})`, et une façon de le remplacer dans les tests
  (`Process.with(replies)`), comme les autres capacités.
- `quod run` : les vrais programmes, autorisés par `--allow-program NOM=CHEMIN` ; le serveur MCP (`quod_run`)
  rejoue des réponses données, comme pour `net`.
- WebAssembly (le bac à sable) : pas de processus. Le runtime ne connaît que les programmes que la page lui
  fournit ; pour le compilateur, `z3` est branché sur z3.wasm. Le même pilote tourne alors dans le navigateur
  et en natif, et la coque du bac à sable (`host.rs`) disparaît aussi.

## Arguments, code de sortie, sortie d'erreur

Ce ne sont pas des effets au même titre : les arguments sont une entrée, le code de sortie un résultat.
Proposition, sans nouvelle capacité :
- `main` peut prendre un premier paramètre `args: seq<string>` ;
- `main` peut rendre un `int` en dernier composant : le code de sortie (0 sinon) ;
- `console.say_error(c, line)`, avec `console.errors(c)` dans les contrats (finalement sans : voir l'état en tête).

## Les questions à trancher

1. **Les chemins absolus.** `files.Files` est enraciné dans un dossier, et refuse un chemin absolu ou qui en
   sort ; c'est une garantie voulue pour un programme d'agent. Un compilateur reçoit des chemins absolus. Je
   propose que l'hôte puisse donner un `Files` sur tout le disque (`Files.unrooted()`), visible dans la
   signature de `main` exactement comme aujourd'hui : c'est un choix de l'hôte, pas du programme.
2. **Trouver z3.** Le pilote demande `"z3"` ; le runtime cherche ce nom dans la table qu'on lui a donnée.
   Pour le `quod` livré, c'est le `main` généré qui construit la table (à côté de l'exécutable, puis `QUOD_Z3`,
   puis `--z3` passé en argument) : quelques lignes, génériques (« un programme livré à côté de moi »).
3. **L'annulation dans MCP.** Quod n'a pas de fils d'exécution : pendant une vérification, personne ne lit
   l'entrée. Deux pistes : le runtime de `process` lit l'entrée pendant qu'il attend z3, et rend « annulé »
   comme une réponse (simple, mais il sait alors quelque chose de MCP) ; ou le pilote lit l'entrée entre deux
   obligations avec un `console.ready(c)` qui ne bloque pas. Je penche pour la seconde, à vérifier sur le délai
   de réaction.
4. **Ce que prouve le pilote.** Le modèle de `process` ne dit rien de ce que répond z3 : les preuves porteront
   sur la logique (le budget, le cache, l'ordre des obligations, la lecture des réponses), pas sur z3. C'est
   déjà le cas de la vérification en Quod aujourd'hui.

## Étapes proposées

1. **Arguments, code de sortie, `say_error`** : petit, utile tout de suite, aucun risque pour le modèle.
2. **`process.run`**, avec les runtimes Python, C#, Rust, l'évaluateur (`quod run --allow-program`) et le
   rejeu MCP.
3. **Les sessions** (`start`, `write`, `read_line`, `stop`), puis le branchement WebAssembly sur z3.wasm.
4. **Le pilote en Quod, morceau par morceau**, chacun comparé au pilote actuel comme on l'a fait pour le
   compilateur : le JSON, la ligne de commande, le cache et le verrou, la boucle de vérification et ses
   sessions z3, puis le serveur MCP. Les coques disparaissent à la fin : c'est le jalon d'une annonce.

## Doutes à dire

- Le chantier compte plusieurs sessions ; l'étape 4 est la plus longue (la boucle de vérification et MCP).
- La vitesse : un dialogue z3 qui passe par des valeurs Quod copie des chaînes ; à mesurer à l'étape 3, en
  comparant au pilote Rust sur les 44 programmes.
- `process` est la capacité la plus puissante de Quod : la liste des programmes autorisés est la seule
  barrière. Le texte de la spécification devra le dire sans détour.
