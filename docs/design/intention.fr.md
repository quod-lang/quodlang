# Les questions qui révèlent l'intention : note de conception

État au 22 décembre 2026 : **les cinq décisions sont prises** (à la fin), deux essais à la main et un test de la seconde lecture sont faits, rien n'est écrit dans le compilateur. Suite de `exemples-sceau.fr.md`, dont l'étape 1 (`quod examples`) existe.

## Le problème

Quod prouve que le code tient son contrat, refuse un contrat qui laisse passer plusieurs résultats, et garde un contrat scellé. Il ne sait pas si ce contrat est celui qu'on voulait, et aucune preuve ne peut le dire : l'intention n'est écrite nulle part.

`quod examples` montre déjà ce que dit le contrat à ses bords. Cette note va plus loin sur quatre points :

1. montrer **deux résultats possibles**, et faire choisir ;
2. montrer **d'où vient** un résultat ;
3. **garder la réponse** de la personne ;
4. dire ce qui revient **à l'agent**, hors du langage.

Contrainte de départ : `quod` n'appelle jamais de modèle. Un langage qui a besoin d'un LLM pour fonctionner n'est pas ce que l'on fait ici.

## L'essai à la main

Trois règles écrites en français, traduites en contrats avec une divergence volontaire dans chacune. Le contrat est modifié mécaniquement : une borne (`>` devient `>=`), l'ordre de deux conditions, une condition retirée, un arrondi. Quod compare les deux versions par un lemme « elles donnent le même résultat », et son contre-exemple est l'entrée qui les sépare. Trois questions au plus par règle, choisies par un ordre fixé d'avance. Une personne a répondu à l'aveugle, vite, comme un développeur pressé.

| Règle | Divergence | Réponse |
|---|---|---|
| Remise « à partir de 100 € » | `total > 10000` | **vue** (99,99 / 100,00 / 100,01 €) |
| Même règle, « frais de port exclus » | absent du contrat | **aucune question n'en parle** |
| Remboursement « toujours » pour un défaut | un article personnalisé et défectueux : 0 € | question posée, résultat accepté ; l'intention reste à confirmer |
| Paie, heures au-delà de 35 majorées | toutes les heures sont majorées | refusée à 42 / 43 / 44 heures, **acceptée à 36 heures (900 €)** |

Ce que l'essai montre :

- **Les bornes font réagir.** Les deux refus portent sur une question de borne, montrée avec ses voisines.
- **Une question fermée pousse à dire oui.** 900 € a été accepté sans calcul, parce que le chiffre était plausible et venait d'une machine qui compte bien. La personne aurait refusé en faisant le calcul.
- **La troisième question de chaque règle a été jugée peu utile** : deux arrondis et une évidence.

Ses limites : trois règles, une personne, des divergences placées par celui qui a écrit les règles. Il dit que la piste mérite d'être suivie, pas qu'elle marche.

Deux comparaisons sur des arrondis et une borne n'ont pas abouti dans le temps donné au solveur. Il faut donc accepter de n'avoir pas toujours de question, et le dire.

## La démonstration d'un résultat

La confiance dans la machine est le piège : elle calcule juste, et on en conclut que la règle est juste. Il ne faut pas demander à la personne de refaire le calcul. Il faut le lui montrer, **fait par Quod à partir du contrat**, jamais raconté par l'agent.

Le calcul seul ne suffit pas. « 36 × 20 × 1,25 = 900 » est exact, et pourrait même rassurer. Ce qui révèle l'erreur est le **point de comparaison** :

```
paie(heures = 36, taux = 20,00) = 900,00

  la clause qui s'applique   heures > 35
  le calcul                  36 * 20,00 * 125 / 100 = 900,00
  sans cette clause          36 * 20,00             = 720,00     (+180,00)
  une heure de moins         paie(35, 20,00)        = 700,00     (+200,00 pour une heure)
```

La 36e heure coûte 200 € au lieu de 25 : cela se voit sans compter.

Tout vient du contrat :

- **la clause et le calcul** : la clause dont la condition est vraie, avec les valeurs mises à la place des noms ;
- **sans cette clause** : le résultat du contrat modifié, déjà obtenu en cherchant la question ;
- **le voisin** : le même contrat, une unité à côté.

Quand la montrer : dès que le résultat n'est pas une constante ou un paramètre tel quel. Pour `0 €`, la clause qui s'applique suffit.

Là où elle s'arrête : un contrat avec un quantificateur ou une fonction récursive n'a pas de calcul en une ligne. On montre alors la clause et les voisins, sans le détail. Quod ne connaît pas non plus les unités : il écrit 90000, et c'est à l'agent d'écrire 900,00 €, à côté du chiffre de Quod et non à sa place.

## Choisir plutôt qu'approuver

Quand une modification du contrat donne un autre résultat, on a deux réponses plausibles. On les montre toutes les deux, sans dire laquelle est dans le contrat :

```
Une commande de 100,00 € pile : quelle remise ?
  1.  0,00
  2. 10,00
  3. ni l'une ni l'autre
```

- L'ordre ne doit pas trahir le contrat.
- « Ni l'une ni l'autre » est nécessaire : les deux lectures peuvent être fausses. Pour la paie, 900 et 720 le sont toutes deux ; la bonne réponse est 725.
- La démonstration accompagne chaque résultat, avec la même présentation.
- **Deux questions au plus par règle**, les bornes d'abord. Les arrondis seulement sur demande. Le nombre de questions laissées de côté est dit.

## Garder la réponse

Une réponse est un fait sur l'intention, le seul que l'on ait. Elle vaut plus que l'exemple montré, et mérite d'être scellée avec le contrat :

```
fn remise(total: nat) -> nat
  ...
  said total = 10000 -> 1000
```

Un contrat modifié qui contredit une réponse est refusé, avec la réponse en question. La note précédente avait décidé de ne pas mettre les **exemples** dans `contracts.lock`, parce qu'un meilleur choix d'exemples ferait changer le fichier sans que la règle change. L'argument ne vaut pas pour une **réponse** : elle ne change que si la personne change d'avis.

**Fait le 25 décembre 2026, sans la clause `said`.** Les réponses sont déjà écrites dans un lemme sans paramètre, prouvé à chaque vérification : c'est lui que `quod seal` enregistre. Une réponse changée, vidée par un `requires` ou retirée est refusée ; une réponse ajoutée est une proposition. Aucune syntaxe nouvelle, et le nom du lemme est libre.

Seule une personne répond, comme seule une personne scelle. Une réponse donnée par l'agent n'apprendrait rien.

## La seconde lecture

Les modifications mécaniques partent du contrat : elles ne trouvent que les erreurs voisines, et posent des questions même quand il est juste. Une seconde lecture part de la **demande** :

1. un agent écrit le contrat, comme aujourd'hui ;
2. un second agent reçoit seulement la phrase et la signature, jamais le premier contrat. Il écrit sa version, et dit quels mots la signature ne permet pas d'exprimer ;
3. Quod compare les deux versions par un lemme « elles donnent le même résultat ».

| Résultat de la comparaison | Suite |
|---|---|
| identiques, prouvé pour toutes les entrées | rien n'est acquis : voir le deuxième essai |
| différentes | l'entrée qui les sépare devient une question, avec les deux résultats au choix |
| pas de réponse du solveur | Quod le dit |

Les modifications mécaniques restent en complément, surtout pour les bornes.

### Le test du 22 décembre 2026

Les trois règles du premier essai, lues chacune par un agent Opus et un agent Sonnet, sans outil ni accès aux contrats.

| Règle | Contrat d'origine | Les deux lecteurs |
|---|---|---|
| Remise, 100,00 € pile | 0 € | 10 € |
| Remboursement, personnalisé et défectueux, article à 100 € | 0 € | 100 € |
| Paie, 36 heures à 20 € | 900 € | 725 € |
| « Frais de port exclus » | absent | signalé comme non exprimable |

Les trois divergences et l'oubli sont vus par les deux lecteurs. La lecture à 725 € est celle qu'aucune modification mécanique ne produit.

Contre des contrats corrigés, cinq lectures sur six sont prouvées identiques pour toutes les entrées. La sixième lit « sous 14 jours » comme « avant le 14e jour » : une question, sur une vraie ambiguïté de la phrase.

Ce que le test apprend :

- **Une divergence en cache une autre.** Un contre-exemple n'en montre qu'une. Après chaque réponse, il faut comparer de nouveau en écartant le cas tranché.
- **Les ambiguïtés listées par les lecteurs sont nombreuses** : de trois à six par règle, dont beaucoup d'arrondis. La conclusion tirée ce jour-là, n'interroger que sur les différences trouvées par Quod, a été démentie par le deuxième essai.
- **Les mots non exprimables restent à trier.** Les frais de port ressortent, mais des points secondaires aussi.
- **Le coût est dans la lecture** : environ 50 000 jetons par agent dans ce test, contre 0,1 seconde par comparaison.

Ses limites : les phrases et les divergences viennent de Claude, et les lecteurs aussi sont des modèles Claude. Deux lecteurs peuvent partager une erreur. Leur accord ne prouve pas l'intention.

## Le deuxième essai

22 décembre 2026. Trois règles écrites par l'utilisateur, floues par endroits et parfois exprès : une prime de vacances, un intéressement, un droit au télétravail. Aucune divergence placée. Un agent Opus écrit chaque contrat, un agent Sonnet fait la seconde lecture. Six questions sont figées, puis l'utilisateur donne un résultat attendu par règle, puis il répond.

Les contrats contenaient trois erreurs :

| Erreur du contrat | Seconde lecture comparée | Ambiguïtés listées par les agents | Question posée | Résultat attendu |
|---|---|---|---|---|
| Intéressement calculé sur le net au lieu du brut | non | oui, par l'auteur | **oubliée** | **vue** |
| Intéressement sur un mois au lieu de douze | non | oui, par les deux | **vue** | non : l'exemple contenait une erreur de calcul |
| Un directeur proche aidant n'a aucun jour | non | oui, par les deux | **vue** | non : cas absent de l'exemple |

Le contrat de la prime était juste. Quatre questions sur six ont confirmé le contrat, sur des points réellement ambigus. Les contrats corrigés donnent les huit réponses de l'utilisateur, vérifié par Quod.

Ce que l'essai apprend :

- **L'accord de deux lecteurs ne vaut rien ici.** Les trois secondes lectures sont prouvées identiques aux contrats, erreurs comprises. Devant une phrase floue, les deux agents font le même choix par défaut.
- **Les agents savent où ils ont choisi.** Les trois erreurs figuraient dans leurs listes de choix. C'est cette liste qu'il faut transformer en questions : chaque choix devient une autre version du contrat, et Quod donne l'entrée qui les sépare.
- **Demander d'abord un résultat attendu, avec son calcul.** Un seul exemple a révélé la base brute, que les questions avaient manquée. Le calcul comptait plus que le chiffre, qui était faux.
- **Deux questions par règle peuvent être trop peu** : la base brute était dans la liste, et la limite l'a laissée dehors. L'ordre des questions devient le problème principal.
- **`quod examples` ne montrait pas** le cas du directeur proche aidant. Pour l'intéressement, il montrait des montants que l'on pouvait trouver faibles, sans dire pourquoi. Il n'a pas été soumis à l'utilisateur.

Le protocole qui en découle est écrit dans le plugin (`plugins/quod/skills/quod/intent.md`), essayé une fois (section suivante). Les réponses y sont gardées dans un lemme du programme, prouvé à chaque vérification mais pas scellé.

Ses limites : trois règles, une personne, un seul résultat attendu par règle, deux modèles de la même famille. Les montants de deux questions ont été recalculés sur le brut après l'exemple.

## Le protocole essayé

22 décembre 2026. Une session neuve, avec le seul plugin, reçoit de l'utilisateur une règle nouvelle : qui assure le suivi des incidents aujourd'hui, avec un plafond par semaine, des alternants exclus et des nouveaux limités, « sauf si l'effectif l'impose ».

- **Suivi** : quatre questions avant d'écrire, dont deux conflits entre règles montrés avec des personnes précises ; deux réponses gardées dans un lemme prouvé ; la liste des choix non tranchés.
- **Manqué** : aucun résultat attendu demandé.
- **Une erreur dans le contrat** : un alternant et un nouveau qui a déjà fait son jour du mois y sont à égalité. L'utilisateur veut l'alternant. L'agent avait déclaré ce choix, mais dans la liste finale, sans le demander.
- **Un choix non signalé** : deux nouveaux au-delà de leur limite sont départagés sans compter leurs jours du mois.
- **`quod examples` est illisible sur des structures** : les valeurs y sont presque toutes 100.

Le protocole demande donc maintenant le résultat attendu à part et en premier, compare les exceptions deux à deux, et interdit de reléguer un conflit entre règles dans la liste finale.

### La version corrigée, essayée le même jour

Une autre session neuve reçoit la règle du télétravail, celle du deuxième essai. Elle demande d'abord un résultat attendu, puis pose les deux questions attendues : le directeur proche aidant, et l'aidant sans l'ancienneté. Le contrat donne les réponses de l'utilisateur, qui le scelle.

**Un malentendu est resté, sur ce que compte un nombre.** La règle : après 12 mois, le droit s'ouvre au 13e. Le contrat dit `anciennete_mois > 12`. C'est juste si l'appelant transmet le mois en cours (13), et un mois trop tard s'il transmet les mois terminés (12), comme le demande le commentaire du programme. La question « exactement 12 mois d'ancienneté ? » avait les deux sens, et la réponse n'a rien révélé.

Le protocole demande maintenant de poser les questions de durée avec des dates, et d'écrire dans le programme ce que l'appelant doit transmettre. Cet ajout n'a pas été essayé. La règle était connue de celui qui a écrit le protocole.

## Ce qui revient à l'agent

Les modifications mécaniques ne trouvent que les erreurs voisines du contrat. Aucune ne produit « seules les heures au-delà de 35 sont majorées ». L'agent, lui, a lu la demande. Il peut :

- **proposer une autre lecture**, sous forme de contrat, de préférence par un second agent qui n'a pas vu le premier (section précédente). Quod cherche l'entrée qui la sépare de la première, et la question est posée comme les autres ;
- **signaler les mots de la demande absents du contrat** : « frais de port exclus » n'y figure pas.

S'il se trompe, il pose une question inutile. Il ne peut rien faire accepter. Sans lui, les questions mécaniques restent.

| Qui | Fait quoi |
|---|---|
| Quod | calcule les cas, les résultats et la démonstration |
| l'agent | propose des lectures, signale les oublis, écrit les unités |
| la personne | tranche |

## Ce que cela ne fait pas

- Une règle oubliée par la personne **et** par l'agent reste oubliée.
- Un agent qui a mal compris la demande peut proposer des lectures qui partagent son erreur.
- Une personne peut se tromper. Une mauvaise réponse scellée est au moins écrite, et relue.

## Travaux voisins

L'idée de préciser l'intention par des questions concrètes est étudiée. Lahiri et ses coauteurs (TiCoder, arXiv 2208.05950) font valider des tests proposés par un LLM pour choisir le bon code. Une étude avec 15 programmeurs (arXiv 2404.10100) trouve qu'ils évaluent mieux le code généré, avec moins d'effort. La différence ici : les questions viennent d'un **contrat prouvé**, et la réponse reste scellée avec lui. Ces articles sont à lire en entier avant d'aller plus loin ; seuls leurs résumés l'ont été.

## Les étapes proposées

1. **Deuxième essai à la main (fait)**, avec ce format : deux résultats au choix, démonstration, deux questions par règle. Des règles écrites par quelqu'un d'autre, avec des résultats attendus notés à part, et au moins une règle sans erreur, pour compter aussi les fausses alertes. On y compare `quod examples`, les questions mécaniques et la seconde lecture.
2. **La démonstration dans `quod examples`** : la clause, le calcul, le voisin. Utile seule, et sans rien changer au sceau.
3. **Les questions** : un résultat attendu d'abord, puis les choix que l'agent déclare, chacun séparé du contrat par Quod. La comparaison de deux lectures ne suffit pas.
4. **Les réponses scellées.**

L'étape 1 décide du reste : si elle ne révèle pas plus d'erreurs que `quod examples` aujourd'hui, on s'arrête à l'étape 2.

## Décidé le 19 décembre 2026

Les cinq propositions ci-dessous sont acceptées.

1. **Deux résultats au choix plutôt que oui ou non ?** *Proposé : oui, avec « ni l'une ni l'autre ».*
2. **La démonstration : toujours, ou sur demande ?** *Proposé : toujours quand le résultat est calculé, en quatre lignes au plus.*
3. **Combien de questions ?** *Proposé : deux par règle, les bornes d'abord.*
4. **Sceller les réponses ?** *Proposé : oui, mais en dernier, après l'essai.*
5. **Qui écrit les règles du deuxième essai ?** *Proposé : une personne qui n'a pas écrit les contrats, donc pas l'agent.*
