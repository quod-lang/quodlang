# Les sources

| Dossier de ce dépôt | Contenu |
|---|---|
| [selfhost/](../selfhost/) | Le compilateur **écrit en Quod** et vérifié, qui est le `quod` que vous téléchargez : de l'analyse lexicale à la vérification, et les générateurs Python, C# et Rust ; compilé en code natif par son propre générateur Rust ([notes](../selfhost/NOTES.md)) |
| [src/Quod/](../src/Quod/) | Le premier compilateur, en **F#**, gardé tel qu'il était à la 1.3 et toujours testé : analyse, typage, vérification (Z3 en SMT-LIB), contrôle de complétude, génération Python, C# et Rust, serveur MCP |
| [tests/](../tests/) | Les tests du compilateur (xUnit), dont des tests différentiels du Python et du Rust générés contre l'évaluateur |
| [spec/](../spec/) | Le langage : [référence](../spec/quodlang.fr.md) (ce qui existe, tenue à jour), [brouillon du noyau](../spec/kernel.fr.md) (où il va) |
| [examples/](../examples/) | Des programmes qui se vérifient, [des programmes qui doivent être rejetés](../examples/bugs/), [un Tétris aux règles prouvées](../examples/tetris/) et [un devis](../examples/quote/), en Python, C# et Rust, et [une carte cadeau sur une base de données](../examples/giftcard/) que deux caisses utilisent en même temps, et [la barrière devant un agent](../examples/refund/) qui demande des remboursements |
| [bench/](../bench/README.fr.md) | **VerifBench** : la phase 0 (Python contre Dafny, écrits par des agents), et [les six tâches en Quod](../bench/quod/README.fr.md), à la main et par un agent |

## Le construire

Le `quod` des releases est le compilateur de [selfhost/](../selfhost/), construit par le workflow de release. Ce qui suit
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
