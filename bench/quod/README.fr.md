# Les tâches VerifBench en Quod

[English](README.md)

Les six tâches VerifBench sans chaînes de caractères, écrites en Quod 0.1 à la main (étape 6 du
[périmètre 0.1](../../spec/quod-0.1.fr.md)), avant de demander à un agent de les écrire à partir de
la seule grammaire. Chacune est vérifiée, compile en Python, et passe les tests cachés de VerifBench
(les mêmes tests que pour les bras Python et Dafny de la phase 0).

| Tâche | Lignes | Obligations | Contrat déterminé | Indications | Tests cachés |
|---|---|---|---|---|---|
| [binary_search](binary_search/solution.quod) | 22 | 29 | ✅ (avec `loose`) | aucune | 510/510 |
| [merge_intervals](merge_intervals/solution.quod) | 87 | 168 | ⚠️ non décidé | 6 assert, 2 lemmes | 508/508 |
| [rle_encode](rle_encode/solution.quod) | 39 | 55 | ⚠️ non décidé | aucune | 506/506 |
| [bounded_queue](bounded_queue/solution.quod) | 49 | 69 | ✅ | 3 assert | 505/505 |
| [max_subarray](max_subarray/solution.quod) | 31 | 64 | ✅ | aucune | 506/506 |
| [rotate](rotate/solution.quod) | 6 | 10 | ✅ | aucune | 508/508 |

Les lignes excluent commentaires et lignes vides. Les deux ⚠️ sont des formes canoniques (un codage
par plages, une liste d'intervalles disjoints triés) : leur unicité demande une récurrence, et la
vérification dit « non décidé » (un avertissement) plutôt que de deviner. En phase 0, notre contrôle
de complétude des solutions Dafny ([dafny-complete](../dafny-complete)) avait donné la même
fausse alerte sur ces deux tâches. Pour comparaison, la solution
Dafny écrite par Opus pour merge_intervals fait 193 lignes.

Pour en lancer une :

```bash
quod build bench/quod/rotate/solution.quod -o out/rotate
cd bench
python -m verifbench.hidden --task rotate --arm python --dir ../out/rotate
```

## Un agent les écrit

Passage [quod1](../runs/quod1) : le modèle par défaut de Claude Code, un essai par tâche, avec pour
seuls documents la [référence du langage](../runs/quod1/work/rotate__quod__default__0/QUOD.md) (la
partie langage du périmètre 0.1, sans son exemple) et l'énoncé de la tâche.

| Tâche | Temps | Tours | Style du contrat | Tests cachés |
|---|---|---|---|---|
| binary_search | 26 s | 6 | propriétés, `loose` trouvé par l'agent | 510/510 |
| merge_intervals | 18 min | 26 | modèle (insertion récursive) | 508/508 |
| rle_encode | 25 s | 4 | modèle (codage récursif) | 506/506 |
| bounded_queue | 23 s | 4 | modèle (la file, pas à pas) | 505/505 |
| max_subarray | 48 s | 7 | propriétés | 506/506 |
| rotate | 17 s | 4 | recopie (l'ensures est le corps) | 508/508 |

Les six sont vérifiées et passent les tests cachés (environ 1,70 USD en tout). Aucun contrat faible
n'est passé : la vérification de complétude les rejette. Mais le contrat déterminé le plus court est
`result == <le corps>`, ou `result == f(...)` pour un `f` récursif qui calcule la même chose : quatre
contrats sur six disent comment calculer le résultat, pas ce qu'il est. D'où le
[style des contrats](../../spec/quod-0.1.fr.md#style-des-contrats) que `quod check` signale désormais,
avec un avertissement pour un corps recopié.

Un modèle plus petit, Haiku, un essai par tâche, deux fois : [quod2-haiku](../runs/quod2-haiku)
avec le compilateur d'alors, puis [quod3-haiku](../runs/quod3-haiku) après la revue externe
(lemmes, contre-exemples par exécution, notes sur les contrats) et une référence du langage plus
longue.

| Tâche | quod2-haiku | quod3-haiku |
|---|---|---|
| binary_search | vérifié, complétude non décidée | vérifié, déterminé, 71 s |
| merge_intervals | vérifié, non décidé | vérifié, non décidé, 28 min |
| rle_encode | vérifié **sans aucun ensures** (limite de temps atteinte) | vérifié, non décidé |
| bounded_queue | rejeté | vérifié, déterminé, 84 s |
| max_subarray | rejeté | vérifié, non décidé, 46 s |
| rotate | vérifié, par un modèle | vérifié, déterminé, par propriétés |

quod2-haiku a trouvé les trous du contrôle de complétude (un `loose` qui accepte tout, aucun
ensures), désormais signalés. Dans quod3-haiku, les six se vérifient et passent les tests cachés,
trois avec un contrat déterminé, pour 0,59 USD au lieu de 2,83 ; l'agent a écrit des `lemma` de
lui-même dans quatre tâches. Un essai chacun, et deux changements à la fois (le compilateur et la
référence) : une tendance, pas une mesure.

Puis le même modèle à travers le serveur MCP : [quod4-haiku-mcp](../runs/quod4-haiku-mcp) (le bras
`quod-mcp` : ni shell ni QUOD.md, seulement les fichiers et les quatre outils de `quod mcp`), avec le
même compilateur que quod3-haiku.

| | quod3-haiku (shell) | quod4-haiku-mcp (MCP) |
|---|---|---|
| Vérifiés, et passent les tests cachés | 6/6 | 6/6 |
| Contrat déterminé | 3/6 | 6/6 (merge_intervals et rle_encode par un modèle) |
| Tours par tâche | 7 à 42 | 4 à 16 |
| Temps, coût | 47 min, 0,59 USD | 7 min, 0,08 USD |

L'agent ne tâtonne plus avec un shell, des chemins et des fichiers temporaires : il appelle
`quod_check` et lit une réponse structurée. Un essai par tâche là encore : une tendance, pas une
mesure. **Ce passage n'est pas comparable tel quel :**
la référence servie par MCP contenait alors un binary_search complet, et les trois essais ci-dessous ne confirment pas
le gain. Voir les corrections à la fin de la section suivante.

### Trois essais, Dafny, et un autre fournisseur

[t6-haiku](../runs/t6-haiku) : Haiku, trois essais des six tâches dans chacun des trois bras, avec
le compilateur 0.1.3. Le bras Dafny est celui de la phase 0 (shell, `dafny verify`) ; ses contrats
ont ensuite été soumis à [dafny-complete](../dafny-complete/)
([résultats](../runs/t6-haiku/dafny-complete.jsonl)).

Les bras ne mesurent pas la même chose. Dans les deux bras Quod, le contrôle de complétude fait
partie de `quod check` : l'agent lit ses diagnostics pendant qu'il écrit, et un contrat réfuté
(sous-spécifié) est rejeté ; une complétude non décidée n'est qu'un avertissement. Dans le bras
Dafny, l'agent écrit sans ce contrôle, et la complétude est mesurée après coup. L'écart entre les
bras est l'effet d'un contrôle de complétude pendant l'écriture, qui est la raison d'être de Quod,
pas une mesure de ce que les deux langages savent exprimer. Un bras Dafny avec dafny-complete dans
la boucle serait la comparaison des langages ; il n'a pas été mesuré.

| | quod (shell) | quod-mcp | dafny |
|---|---|---|---|
| Acceptés par le vérificateur | 18/18 | 16/18 | 18/18 |
| Passent tous les tests cachés | 18/18 | 17/18 | 18/18 |
| Contrat déterminé | 17/18 | 12/18 | 9/18, ou 12/18 avec la liberté que la tâche permet |
| Style des contrats | 10 propriétés, 8 modèles | 12 propriétés, 6 modèles | — |
| Temps, coût (18 essais) | 54 min, 0,54 USD | 71 min, 1,15 USD | 17 min, 0,24 USD |
| Coût par solution acceptée et déterminée | 0,03 USD | 0,10 USD | 0,02 USD (sur 12) |

Le second chiffre de Dafny compte comme déterminés les trois contrats de binary_search que
dafny-complete trouve sous-spécifiés : ils acceptent n'importe quel indice d'un doublon, ce que la
tâche permet, et Dafny n'a pas de `loose` pour le déclarer. En Quod, la même liberté, déclarée par
`loose`, compte comme déterminée.

Contrat déterminé, par tâche (trois essais chacune) :

| Tâche | quod (shell) | quod-mcp | dafny |
|---|---|---|---|
| binary_search | 3 | 3 | 0 (3 avec la liberté permise) |
| merge_intervals | 3 | 2 (1 rejeté) | 0 (3 non décidés) |
| rle_encode | 2 (1 non décidé) | 1 (2 non décidés) | 0 (3 non décidés) |
| bounded_queue | 3 | 3 | 3 |
| max_subarray | 3 | 1 (2 non décidés) | 3 |
| rotate | 3 | 2 (1 rejeté) | 3 |

- **Aucun bug échappé, dans aucun bras de ce passage** : toute solution acceptée passe les tests
  cachés. (Un passage ultérieur d'un autre modèle en a un, ci-dessous.)
- **À travers MCP, l'agent fait moins bien qu'à travers le shell sur chaque ligne** : acceptés,
  déterminés, temps et coût. L'avantage vu dans quod4-haiku-mcp, sur un essai par tâche, ne tient
  pas. La cause n'est pas mesurée. Le bras MCP écrit un peu plus de contrats par propriétés (12
  contre 10), plus durs à déterminer ; il n'a pas non plus de shell ni de QUOD.md, et lit la
  référence à travers un outil. Chacune de ces causes est une hypothèse.
- **Dafny est trois fois plus rapide et deux fois moins cher.** À critère égal, l'écart sur les
  contrats (17 contre 12) vient de deux tâches, merge_intervals et rle_encode, dont dafny-complete
  ne peut pas décider les contrats Dafny ; sur les quatre autres, les bras sont à égalité.
  Les contrats de Quod sont plus souvent *décidés*, ce qui ne les rend pas meilleurs : voir plus bas.
- Trois essais de six tâches font 18 essais, mais les essais d'une même tâche ne sont pas
  indépendants : ce sont des tendances sur six tâches, pas des taux.

[t6-qwen14b](../runs/t6-qwen14b) : un autre fournisseur, Qwen 2.5 Coder 14B exécuté en local par
Ollama, dans le bras `quod-mcp` (l'agent est [ollama_agent.py](../verifbench/ollama_agent.py), un
client MCP avec les mêmes outils), trois essais des six tâches. **0/18** : chaque essai s'arrête à
40 tours, 13 des 18 fichiers finaux sur une erreur de syntaxe. La plupart sont des habitudes de
Dafny : clauses de contrat dans le corps, `;` après une clause, `for`, `let result`, `return` dans
un ensures. L'analyseur nomme désormais chacune et dit quoi écrire à la place.

[t6-qwen14b-hints](../runs/t6-qwen14b-hints), le même passage avec ces messages : **0/18 encore**.
Les habitudes que les messages nomment disparaissent presque des fichiers finaux (5 clauses dans
le corps deviennent 0, 3 `let result` deviennent 0), mais d'autres prennent leur place (une
expression au milieu d'un bloc, `:` pour `in`, `|s|` pour `len(s)`), et 3 fichiers mettent encore
un `;` après une clause. Le modèle corrige l'erreur qu'on lui montre et en commet une autre ; 15
des 18 fichiers finaux finissent sur une erreur de syntaxe. Un langage qu'aucun modèle n'a vu
demande, pour l'instant, un modèle capable de suivre une référence qu'il lit pour la première fois.

[t6-qwen14b-hints2](../runs/t6-qwen14b-hints2), avec l'analyseur de la 0.1.4, qui signale d'un coup
toutes les habitudes d'un fichier : **1/18, et celui-là est faux.** 13 fichiers finaux finissent
encore sur une erreur de syntaxe, 2 sur une erreur de type. Le fichier accepté est merge_intervals
avec `ensures len(result) == 0` et `return [];` : le contrat est prouvé, détermine le résultat, et
passe 51 des 508 tests cachés. C'est le premier bug échappé de ces passages, et il montre la limite
du contrôle de complétude : il vérifie qu'un contrat fixe le résultat, pas qu'il dit ce que la tâche
demande. Le journal des 7 derniers essais ([ollama_agent.py](../verifbench/ollama_agent.py) en tient
un désormais) montre pourquoi les messages n'aident pas ce modèle : il écrit ses appels d'outils en
JSON dans son texte, lit la référence une fois, puis réécrit le même fichier (2 écritures distinctes
sur 39 pour max_subarray, 3 sur 39 pour binary_search).

[t6-qwen3-30b](../runs/t6-qwen3-30b) : un modèle plus grand, Qwen3-Coder 30B, même protocole. Il
appelle les outils nativement, répète rarement un fichier, et seuls 2 fichiers finaux finissent sur
une erreur de syntaxe ; 8 des 10 rejetés butent sur les preuves ou la complétude, le vrai travail.
8 fichiers sont vérifiés et passent tous les tests cachés, mais **6 n'ont aucun `ensures`**
(bounded_queue et max_subarray, à chaque essai), alors que la tâche en demande : rien n'a été prouvé,
le code était simplement juste. Seuls rotate #1 et binary_search #2 énoncent un contrat. D'où
`--require-contracts`, qui fait d'un contrat manquant une erreur, et que le banc active désormais :
un fichier sans contrat ne compte plus comme accepté, et ce passage compte donc **2/18** (recalculé
à partir des évaluations enregistrées ; l'agent n'a jamais vu cette erreur). Avec l'option, les 16
solutions que Haiku avait fait accepter à travers MCP restent vérifiées.

[t6-qwen3-30b-strict](../runs/t6-qwen3-30b-strict) : le même modèle avec `--require-contracts` dans la
boucle. **5/18, dont 4 passent tous les tests cachés.** L'erreur ne produit pas les contrats qu'elle demande :
sur les 7 essais qui l'ont reçue, 4 finissent encore sans contrat, 1 sur une erreur de type, 1 sur une preuve
réfutée, et 1 sur `ensures result == iv` avec `return iv;` (125 des 508 tests cachés), avec ce commentaire du
modèle lui-même : « this is not correct ». bounded_queue et max_subarray, justes sans contrat au passage
précédent, ne sont plus acceptés du tout. Un sixième, rle_encode, passait avec `loose (r1, r2) => true`, alors simple
avertissement : l'option le refuse désormais, et il compte ici comme rejeté. Un essai s'est terminé sur une génération sans fin, faute de limite de tokens par réponse.

**Une correction des chiffres ci-dessus.** La référence que sert `quod_reference` finissait par une solution
complète de binary_search, à la différence du QUOD.md du bras shell. Les trois solutions de Haiku à travers MCP
copient sa clause `loose` et son commentaire, et deux de celles de Qwen3 au dernier passage en reprennent le
contrat. Sans cette tâche, les contrats déterminés sont 14 sur 15 par le shell, 9 sur 15 à travers MCP et 9 sur
15 pour Dafny : **à travers MCP, l'agent est à égalité avec Dafny, pas devant**.

**Une seconde correction : non décidé ne veut pas dire non déterminé.** Les tableaux comptent comme non déterminé un contrat
que l'outil ne sait pas décider, pour Dafny comme pour Quod. [La lecture de chacun](../runs/t6-haiku/undecided-review.md)
donne, sans binary_search, 15 sur 15 par le shell, 13 sur 15 à travers MCP et 14 sur 15 pour Dafny : **aucun gain mesuré sur la
fréquence des contrats qui déterminent le résultat.** Ces tâches laissent peut-être peu de marge, le modèle écrivant déjà de tels
contrats de lui-même. Ce que le contrôle change, c'est que le verdict est connu pendant que l'agent écrit : `quod check` en
décide 14 sur 15 par le shell, dafny-complete 9 sur 15 après coup. Le seul contrat trouvé faux est un contrat Dafny qu'aucun
outil n'a signalé : une couverture sur les entiers, qui accepte `[(1,4)]` pour `[(1,2),(3,4)]`. Les contrats que les outils ont décidés n'ont pas été lus ainsi, et les deux bugs échappés ci-dessus étaient de ce type.

**Par exécution.** [adequacy.py](../verifbench/adequacy.py) exécute chaque contrat accepté sur de petites entrées, sans le code : un contrat *sain* accepte toute entrée valide et refuse tout résultat faux ; un contrat *exact* accepte aussi tout résultat que la tâche permet ([résultats](../runs/t6-haiku/adequacy.jsonl)). Un test fini trouve des contrats faux, il ne les exclut pas.

| Contrats acceptés de Haiku | quod (shell) | quod-mcp | dafny |
|---|---|---|---|
| Sains | 18/18 | 16/16 | 15/18, et 3 non décidés |
| Exacts | 15/18 | 16/16 | 15/18 |

Elle trouve les deux bugs échappés. Les trois non décidés sont des merge_intervals, dont le quantificateur non borné ne peut pas s'exécuter, dont le seul contrat faux trouvé plus haut : cette mesure ne l'a pas attrapé. Les trois sains mais pas exacts sont les binary_search du shell : ils fixent un indice, alors que la tâche en permet n'importe lequel. **Le contrôle de complétude peut pousser un agent à trop spécifier plutôt qu'à déclarer une liberté**, ce que le bras Dafny, sans ce contrôle, ne fait pas.

### Les tâches tenues à l'écart

Sur six tâches qui n'ont pas façonné le compilateur, avec [un protocole fixé avant les essais](../heldout.md), [72 essais](../runs/t7-heldout/report.md) n'ont trouvé aucun contrat accepté non sain dans aucun bras. Avec un taux de base nul, **la mesure n'a pas pu départager les bras**, ce qui ne dit rien sur le contrôle, ni dans un sens ni dans l'autre :

| Haiku, 18 essais par bras | quod | quod-mcp | dafny | dafny-loop |
|---|---|---|---|---|
| Acceptés | 17 | 16 | 18 | 18 |
| Sains à l'exécution | 17 | 16 | 12 | 13 |
| Non décidés, tous jugés adéquats | 0 | 0 | 6 | 5 |
| Non sains | 0 | 0 | 0 | 0 |
| Déterminés par l'outil | 15 | 11 | 4 | 8 |

Donner à Dafny le contrôle pendant l'écriture change ce que l'outil détermine (8 contre 4), et le nombre de contrats sains reste sous le seuil (13 contre 12 ; [recalculé](../runs/t7-heldout/report.md), 14 contre 12). Le contrôle a bien refusé un contrat réellement non sain, dans `quod-mcp`, qui n'apparaît pas parmi les acceptés. Les essais ont aussi trouvé un bug de la 0.1.6 : `quod` se bloque au hasard sur un même fichier, ce qui a coûté deux acceptations aux bras Quod, et ils ont montré que les deux bugs échappés enregistrés étaient faux.

## Ce que leur écriture a changé dans le vérificateur

- **Les séquences sont axiomatisées** (comme le fait Dafny), au lieu d'utiliser la théorie des
  séquences de Z3, qui ne transportait pas les faits quantifiés à travers `r[..n] + [x]` et rendait
  les preuves instables.
- **Le corps d'une boucle est vérifié sans les faits sur les valeurs d'avant la boucle**, qui
  égaraient Z3 (un dépassement de temps est devenu une preuve en 0,1 s).
- **Une obligation qui échoue dans le mode incrémental de Z3 est retentée sur un solveur neuf** ;
  les deux modes réussissent sur des requêtes différentes.
- Les littéraux de tuples et de séquences acceptent des parties `nat` : `(x, c + 1)` là où
  `(int, nat)` est attendu.

Et dans la manière d'écrire du Quod : [indications et lemmes](../../spec/quod-0.1.fr.md#indications-et-lemmes).

## Petits bugs : un banc de mutants

[mutants.py](../verifbench/mutants.py) modifie un opérateur ou une constante dans le code d'un
programme vérifié (jamais dans ses contrats), et note comment `quod check` le rejette : avec un
contre-exemple, sans, ou pas du tout (un mutant équivalent, ou un bug que le contrat ne voit pas).
Un échantillon tiré avec une graine fixe, 10 mutants par programme, sur les six solutions
ci-dessus et les deux programmes d'une revue externe ([isqrt](../review/isqrt.quod),
[prefix_sums](../review/prefix_sums.quod)) ; 64 mutants valides.

| Compilateur | Réfutés, avec contre-exemple | Rejetés, sans contre-exemple | Bloqués | Survivants | Temps médian de rejet |
|---|---|---|---|---|---|
| avant ([journal](../runs/mutants-before.log)) | 7 | 48 | 2 | 7 | 27 s |
| avec les contre-exemples par exécution ([journal](../runs/mutants-after.log)) | 57 | 0 | 0 | 7 | 1,3 s |

Avant de solliciter Z3, le compilateur exécute désormais chaque fonction sur de petites entrées
qui satisfont son `requires`, en vérifiant chaque obligation au passage : une obligation violée est
un contre-exemple certain, trouvé en quelques millisecondes là où Z3 dépassait souvent le temps.
Les deux vérifications bloquées venaient de Z3, qui ne respectait pas sa propre limite de temps
(plus de 15 minutes) ; un chien de garde remplace désormais le processus. Les 7 survivants sont
tous des mutants équivalents (`>=` pour `>` là où les deux branches coïncident, la valeur d'une
fonction modèle sur une entrée vide, un lemme qui s'arrête un pas plus tard...).

**Des entrées trouvées par le solveur.** Une contre-revue externe a trouvé la famille que ces
exécutions manquent : les bugs dont l'entrée doit satisfaire un `requires` quantifié, ce que des
entrées aléatoires ne font presque jamais, et que le solveur ne trouve pas non plus.
[quantified.quod](../mutants/quantified.quod) en a trois (au moins quatre valeurs strictement
croissantes, à partir de 10) ; 30 mutants :

| Compilateur | Réfutés, avec contre-exemple | Rejetés, sans contre-exemple | Survivants | Temps médian de rejet |
|---|---|---|---|---|
| entrées aléatoires seules ([journal](../runs/mutants-quantified-before.log)) | 0 | 29 | 1 | 10,7 s |
| et entrées trouvées par le solveur ([journal](../runs/mutants-quantified-after.log)) | 28 | 1 | 1 | 0,2 s |

Quand peu d'entrées aléatoires satisfont le `requires`, le solveur en trouve, à longueur fixée,
où les quantificateurs se déplient. Sur les huit programmes ci-dessus
([journal](../runs/mutants-solver-inputs.log)), rien ne change : mêmes verdicts, même temps.

**Mesuré et non retenu : le dépliage borné (carburant).** Dafny déplie une fonction récursive un
nombre borné de fois. Essayé avec 2 niveaux ([patch](../runs/fuel-experiment.patch),
[journal](../runs/mutants-fuel2.log)), sur les mêmes mutants : autant de réfutés (51 des 55 encore
dans l'échantillon), 13 % de temps en moins au total, et ce gain venait du contrôle de complétude
qui abandonnait plus tôt sur rle_encode, avec le même verdict. Mais une preuve correcte a échoué :
l'invariant `forall i in 0..k: sum(xs, i, k) <= here` de max_subarray, même avec 3 niveaux, car le
`sum` déplié est un terme d'un niveau inférieur que l'invariant quantifié ne reconnaît pas. Cela a
aussi fait rejeter un mutant équivalent. Le dépliage non borné reste.
