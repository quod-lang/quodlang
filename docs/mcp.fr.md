# Quodlang comme outil pour les agents IA (MCP)

*[English](mcp.md) · Français*

`quod mcp` est un serveur [Model Context Protocol](https://modelcontextprotocol.io) : un agent
vérifie, compile et exécute des programmes Quod à travers lui, sans shell, et y lit la référence du
langage. Il fait partie du binaire `quod` de la
[version publiée](https://github.com/quod-lang/quodlang/releases/latest), avec z3 à côté : rien d'autre à
installer.

## Outils

| Outil | Ce qu'il fait |
|---|---|
| `quod_check` | Types, preuves (z3) et complétude d'un programme donné par `source` (son texte) ou `path`. Renvoie les diagnostics, avec contre-exemples, et une ligne de résumé qui commence par `verified` ou `rejected`. Options : `timeout`, `budget`. |
| `quod_build` | Vérifie, puis écrit le Python, le C# ou le Rust généré dans `output_dir`, ou le renvoie sous forme de texte s'il n'y en a pas. Un fichier que quod n'a pas généré n'est jamais remplacé. Seul un programme vérifié est compilé, sauf si `runtime_checks` vaut vrai. |
| `quod_run` | Exécute une fonction sur des arguments donnés (nombres, booléens, tableaux JSON), en vérifiant au passage chaque assertion, invariant, borne et contrat. Renvoie le résultat, ou l'obligation qui échoue, avec son texte (et la valeur renvoyée, pour une postcondition). |
| `quod_examples` | Vérifie, puis montre ce que dit chaque contrat sur des entrées aux bords de ses comparaisons, avec le résultat de chacune, pour la personne qui l'approuve. Un programme non vérifié n'a pas d'exemples. `function` en montre davantage, pour une fonction. |
| `quod_diff` | *Nouveau en 1.11.* Dit de quelle fonction le résultat change entre les contrats scellés dans `contracts.lock` et le programme actuel, entre deux versions (`old_path`), ou depuis une version dans Git (`git` : `HEAD` pour le travail non commité, `main` pour ce que la branche change, `A..B` ; `path` peut alors être un dossier) : où, ce que z3 en a prouvé, et des entrées avec les deux résultats. `path` est obligatoire ; `function` ne regarde qu'une fonction ; `budget` est en secondes pour chaque question posée à z3. Il ne scelle rien et ne vérifie pas le code. |
| `quod_reference` | La référence du langage, ou l'une de ses sections (`section` : `Hints and lemmas`, `Contract style`...). Aussi une ressource : `quod://reference`. |

Chaque outil renvoie un texte pour l'agent, et les mêmes faits en JSON (`structuredContent`).

## Installation

Avec [uv](https://docs.astral.sh/uv/), rien à installer d'abord : la commande est `uvx quodlang mcp`. Après `pip install quodlang`, c'est
`quod mcp`. Les configurations ci-dessous partent d'une version publiée, décompressée : remplacer `/chemin/vers/quod` par l'endroit où elle
est (`quod.exe` sous Windows), ou mettre `uvx` comme commande et `quodlang`, `mcp` comme arguments.

**Claude Code**, avec le [plugin](../plugins/quod/README.md) : le serveur, un savoir-faire qui dit à l'agent comment
s'en servir, `/quod:prove` pour une fonction de votre projet, et un garde-fou qui empêche l'agent d'écrire
`contracts.lock`.

```
/plugin marketplace add quod-lang/quodlang
/plugin install quod@quodlang
```

Ou le serveur seul :

```bash
claude mcp add quod -- uvx quodlang mcp        # ou : -- /chemin/vers/quod mcp
```

### Les autres agents

Quod marche avec tout agent capable de lancer un serveur MCP local (sur stdio). Nous l'utilisons avec Claude Code et Claude Desktop, et avons essayé
le plugin dans Codex sous Windows avec un modèle simulé, pas encore avec un vrai. Les configurations des autres clients suivent leur format, mais nous ne les avons pas essayées nous-mêmes : si l'une demande une
correction, ou marche telle quelle, [dites-le-nous](https://github.com/quod-lang/quodlang/issues). Ajoutez à votre projet la
[section pour AGENTS.md](#pour-lagent--une-section-pour-agentsmd-ou-claudemd) : elle dit à l'agent comment travailler avec Quod, comme le fait le
savoir-faire du plugin dans Claude Code.

Le garde-fou qui empêche un agent de sceller un contrat fait partie du plugin, pour Claude Code et Codex. Avec un autre agent, lancez le serveur
avec `--lock` (plus bas), et réservez `contracts.lock` aux personnes qui l'approuvent (CODEOWNERS).

**Les clients qui lisent `mcpServers`** (Claude Desktop, Cursor dans `.cursor/mcp.json`, Gemini
CLI, un `.mcp.json` de projet) :

```json
{
  "mcpServers": {
    "quod": { "command": "/chemin/vers/quod", "args": ["mcp"] }
  }
}
```

**VS Code**, avec GitHub Copilot (`.mcp.json` à la racine du projet, le format que donne sa
[documentation](https://code.visualstudio.com/docs/agents/reference/mcp-configuration) depuis qu'il remplace `.vscode/mcp.json`) :

```json
{
  "mcpServers": {
    "quod": { "type": "stdio", "command": "/chemin/vers/quod", "args": ["mcp"], "tools": ["*"] }
  }
}
```

**Codex** : le [plugin](../plugins/quod/README.md#with-codex) apporte le serveur, les savoir-faire et les garde-fous. Pour le serveur
seul (`~/.codex/config.toml`) :

```toml
[mcp_servers.quod]
command = "/chemin/vers/quod"
args = ["mcp"]
```

Le serveur parle MCP sur stdio (un message JSON-RPC par ligne). Il ne demande aucune variable
d'environnement : z3 est trouvé à côté de `quod` (ou dans `QUOD_Z3`, puis dans le `PATH`). Les
arguments `path` sont relatifs au dossier de travail du serveur : celui dans lequel le client le
lance, en général le projet.

Une vérification à travers le serveur a un **budget de temps de 60 s** par défaut, car un agent
attend l'appel d'outil (la ligne de commande a 300 s) : les obligations restantes quand il est
épuisé sont signalées `not-attempted`, pas comme des échecs. Un agent peut en demander plus avec
l'argument `budget`, et `quod mcp --budget 120` change la valeur par défaut (`--timeout` aussi,
10 s par obligation).

`quod mcp --require-contracts` fait une erreur d'une fonction sans contrat, d'un `loose` qui accepte tout résultat,
d'un lemme écrit comme une fonction ou d'un `requires` qui fixe un paramètre : un agent ne peut plus s'arrêter sur un fichier vérifié parce qu'il n'énonce rien. L'option se règle sur le serveur :
l'agent n'a aucun argument pour la désactiver.

Les appels d'outils s'exécutent un à la fois, pendant que le serveur continue de lire : `ping`,
`tools/list` et les ressources reçoivent une réponse immédiate, `notifications/cancelled` arrête
l'appel qu'il désigne (z3 est arrêté, et aucune réponse n'est envoyée), et un appel qui fournit un
`progressToken` reçoit des notifications de progression : au début et à la fin de chaque fonction et
de chaque contrôle de complétude, et quand un essai du solveur dure depuis une seconde
(`f: invariant #2, solver, up to 10 s`).

## Pour l'agent : une section pour AGENTS.md ou CLAUDE.md

La copier dans le fichier d'instructions du projet, et adapter la dernière étape. Elle est en
anglais, la langue que les agents suivent le plus sûrement.

```markdown
## Quod: proved functions

When asked to write a function in Quod, or a function that must be proved correct:

1. Read the language reference once with `quod_reference`.
2. Write the function with a contract that determines its result: state what the result is
   (bounds, order, membership...), not how to compute it. Declare an intended freedom with
   `loose`; never weaken a contract to make it pass.
3. Call `quod_check` until the summary starts with `verified`. A counterexample gives inputs
   that break the code or the contract: fix one or the other. When the solver gives up without a
   counterexample, add an `assert`, an invariant or a `lemma` (see the reference).
4. Call `quod_build` with, as `output_dir`, the folder of the code that uses the module.
5. Tell me which functions the contracts rely on (the summary lists them under "to review with
   the contracts"), and every `loose`: the proofs show that the code agrees with them, not that
   they say what was meant.
```
