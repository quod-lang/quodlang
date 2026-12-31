# Installer Quodlang

Avec Python sur votre machine :

```bash
pip install quodlang
```

Vous obtenez la commande `quod` (z3 est dedans, et ce que Quod génère n'a pas besoin du paquet), pour Windows x64, macOS sur puce Apple et
Linux x64 (glibc 2.35 ou plus récente : Ubuntu 22.04, Debian 12). Commencez par `quod start`, qui écrit une petite règle avec une erreur et dit quoi faire,
puis écrivez [votre première règle](first-rule.fr.md).

Sans Python : [télécharger le paquet de votre système](https://github.com/quod-lang/quodlang/releases/latest) (Windows x64, Linux x64, macOS
sur puce Apple), le décompresser, et lancer `quod` depuis ce dossier : z3 est à côté, rien d'autre
à installer. `quod` n'est pas dans votre `PATH` : depuis le dossier décompressé, lancez `./quod` (`.\quod` dans PowerShell), ou ajoutez le dossier à votre `PATH`. Les `examples/` ci-dessous sont dans le paquet. Sous macOS, les binaires ne sont pas signés : lancer d'abord
`xattr -d com.apple.quarantine quod z3` dans le dossier.

```bash
./quod start
./quod check examples/binary_search.quod
./quod build examples/prefix_sums.quod --target python
```

Puis écrivez la vôtre : [Votre première règle](first-rule.fr.md).

Depuis un agent IA, sans shell : `quod mcp` est un serveur MCP. Le [guide](mcp.fr.md) donne la configuration pour
chaque agent, et une section à copier dans AGENTS.md. Nous utilisons Quod avec Claude Code et Claude Desktop ; si vous l'essayez avec un
autre agent, [dites-nous ce que ça a donné](https://github.com/quod-lang/quodlang/issues).
