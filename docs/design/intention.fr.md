# Les questions qui révèlent l'intention : note de conception

État au 19 décembre 2026 : **les cinq décisions sont prises** (à la fin), un essai à la main fait, rien n'est écrit dans le compilateur. Suite de `exemples-sceau.fr.md`, dont l'étape 1 (`quod examples`) existe.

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

Seule une personne répond, comme seule une personne scelle. Une réponse donnée par l'agent n'apprendrait rien.

## Ce qui revient à l'agent

Les modifications mécaniques ne trouvent que les erreurs voisines du contrat. Aucune ne produit « seules les heures au-delà de 35 sont majorées ». L'agent, lui, a lu la demande. Il peut :

- **proposer une autre lecture**, sous forme de contrat. Quod cherche l'entrée qui la sépare de la première, et la question est posée comme les autres ;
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

1. **Deuxième essai à la main**, avec ce format : deux résultats au choix, démonstration, deux questions par règle. Des règles écrites par quelqu'un d'autre, et au moins une règle sans erreur, pour compter aussi les fausses alertes.
2. **La démonstration dans `quod examples`** : la clause, le calcul, le voisin. Utile seule, et sans rien changer au sceau.
3. **Les questions** calculées par Quod, et la lecture proposée par l'agent.
4. **Les réponses scellées.**

L'étape 1 décide du reste : si elle ne révèle pas plus d'erreurs que `quod examples` aujourd'hui, on s'arrête à l'étape 2.

## Décidé le 19 décembre 2026

Les cinq propositions ci-dessous sont acceptées.

1. **Deux résultats au choix plutôt que oui ou non ?** *Proposé : oui, avec « ni l'une ni l'autre ».*
2. **La démonstration : toujours, ou sur demande ?** *Proposé : toujours quand le résultat est calculé, en quatre lignes au plus.*
3. **Combien de questions ?** *Proposé : deux par règle, les bornes d'abord.*
4. **Sceller les réponses ?** *Proposé : oui, mais en dernier, après l'essai.*
5. **Qui écrit les règles du deuxième essai ?** *Proposé : une personne qui n'a pas écrit les contrats, donc pas l'agent.*
