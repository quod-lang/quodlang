# Quodlang, un langage vérifié pour les agents IA

*[English](README.md) · Français*

**Un agent change une ligne d'une règle métier. Le code est bien ce que vous avez demandé, et certains clients paient maintenant plus cher.
Quodlang vous dit lesquels avant la fusion.**

Quand des agents écrivent le code, tout relire n'est plus le moyen de garder la main. Avec Quodlang, vous relisez la **règle** : ce qu'elle promet, et
pour qui le résultat change. La machine vérifie que le code suit.

Une boutique améliore la remise de ses partenaires :

```diff
 fn discount(client: Client) -> int {
-  match client { Standard => 0, Loyal => 5, Partner => 10 }
+  match client { Standard => 0, Loyal => 5, Partner => 15 }
 }
```

```
$ quod diff old.quod new.quod
price: the result changes only when client is Partner (proved)
    client = Partner
    amount = 100
        result  90  ->  85
    client = Partner
    amount = 55
        result  50  ->  53
    ...
```

Un partenaire qui commande pour 55 paie maintenant **plus cher** : la remise plus forte fait passer sa commande sous le seuil de la livraison
gratuite, dans une règle que personne n'a touchée. Et *proved* (prouvé) veut dire pour tous les clients et tous les montants, pas seulement ceux que quelqu'un a pensé
à tester.

### ▶ [Changez la règle vous-même, dans le navigateur](https://quod-lang.github.io/quodlang/diff/)

Rien à installer, pas de compte (la page est en anglais).

## Comment ça marche

1. **L'agent écrit la règle, et ce qu'elle promet.** La promesse est un contrat, quelques lignes au-dessus du code.
2. **Quodlang prouve que le code la tient**, pour toutes les entrées. Quand il n'y arrive pas, il montre en général une entrée qui met la promesse en défaut. Une
   promesse trop vague pour décider du résultat est refusée aussi.
3. **Vous approuvez la promesse, pas le code.** Une fois que vous l'avez scellée, un changement qui la contredit s'arrête là, jusqu'à ce qu'une personne l'accepte.

Le résultat est du Python, du C# ou du Rust ordinaire, que votre programme appelle.
[Regardez une vraie session](https://www.youtube.com/watch?v=spH4C0h6qOw) (2 min 18, en anglais), ou [jouez l'agent](https://quod-lang.github.io/quodlang/agent/) et essayez d'obtenir un remboursement auquel vous n'avez pas droit.

## Une promesse qui en dit trop peu est refusée

Un agent peut toujours faire passer une preuve en promettant moins. Ce contrat est tenu, et ne dit presque rien :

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
error: in clamp: the contract accepts two different results for the same input: ...
    witness: x = 0, lo = 0, hi = 1, result_a = 1, result_b = 0
```

1 et 0 sont tous deux entre 0 et 1, et seul 0 est juste. Le contrat doit le dire, ou déclarer sa liberté en toutes lettres.

## Installer

| | |
|---|---|
| **Python** | `pip install quodlang` |
| **VS Code** | l'[extension](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang), aussi [sur Open VSX](https://open-vsx.org/extension/quod-lang/quodlang) |
| **Claude Code** | le [plugin](plugins/quod/README.md) (en anglais) ; [Codex, Cursor et d'autres](docs/mcp.fr.md#les-autres-agents) par MCP |
| **Sans rien de tout ça** | [le télécharger](https://github.com/quod-lang/quodlang/releases/latest) pour Windows, Linux ou macOS ([une étape de plus sur macOS](docs/install.fr.md)) |

L'extension est le chemin le plus court : Quodlang et son solveur sont dedans, et elle s'ouvre sur l'exemple ci-dessus.

![La remise des partenaires passe de 10 à 15 % dans VS Code : un panneau montre qu'une commande de 55 coûte maintenant 53 au lieu de 50](editors/vscode/images/change.gif)

Lancez ensuite `quod start` : il écrit une petite règle qui contient une erreur, et dit quoi faire. Pour écrire la vôtre,
[votre première règle](docs/first-rule.fr.md) demande dix minutes.

Quodlang est jeune (1.13.0) et il avance. Si quelque chose vous arrête, [dites-le-moi](https://github.com/quod-lang/quodlang/issues) : c'est ce qui l'aide le plus.

## Ce sur quoi vous pouvez compter

- **Prouvé, pour toutes les entrées que le contrat accepte :** les promesses, la fin de chaque boucle, chaque indice et chaque division. Z3
  tranche, et une absence de réponse de Z3 veut dire « non prouvé ».
- **Testé :** la traduction vers Python, C# et Rust, sur des entrées au hasard dans les trois langages, à chaque version.
- **Décidé par vous :** que la promesse est bien ce que vous vouliez. C'est le rôle du sceau.

Bon à savoir avant de commencer :

- La vérification prend de quelques secondes à une minute sur des programmes de quelques centaines de lignes.
- Un programme correct peut avoir besoin d'un indice pour être prouvé. C'est le travail de l'agent ; en attendant, `quod build --runtime-checks` le construit, avec
  ses contrats contrôlés à l'exécution.
- Votre application garde sa technologie habituelle. Quodlang tient les règles qui doivent être justes dans tous les cas : prix, droits, quotas, dates.

## Aller plus loin

| | |
|---|---|
| [Le langage plus en détail](docs/tour.fr.md) | ce qu'il ajoute aux autres langages vérifiés, les interfaces, les fichiers et le réseau, ce qui est prouvé |
| [Référence](spec/quodlang.fr.md) | tout le langage |
| [Exemples](examples/) | [un devis](examples/quote/), [une carte cadeau sur une base de données](examples/giftcard/), [une barrière devant un agent](examples/refund/), [un Tetris](examples/tetris/) |
| [Ce que nous avons mesuré](docs/measured.fr.md) | ce qu'écrivent les agents quand personne ne contrôle, et avec Quodlang |
| [Les sources](docs/source.fr.md) | le compilateur est écrit en Quod et vérifié par lui ; comment le construire |
| [Travaux voisins](docs/related-work.md) | qui d'autre travaille sur cette question (en anglais) |
| [Versions](https://github.com/quod-lang/quodlang/releases) | ce que chacune a apporté (en anglais) |

## Licence

Libre, et il le restera : le compilateur, les outils et le banc d'essai sous [Apache 2.0](LICENSE), la spécification sous
[CC BY 4.0](spec/LICENSE).

*Quodlang est son nom complet, **Quod** pour faire court ; la commande est `quod`. [Site](https://quod-lang.github.io/quodlang/) (en anglais).
Du même auteur : [Pseudo.NET](https://pseudonet-lang.github.io/fr/?utm_source=github&utm_campaign=quodlang-readme), qui exécute du pseudocode écrit avec vos propres mots.*
