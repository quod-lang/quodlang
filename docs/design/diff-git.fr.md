# `quod diff --git`

27 décembre 2026. **Fait** (`selfhost/git.quod`, `selfhost/branch.quod`, essais dans `tests/diff/branch.py`). Suite de [diff.fr.md](diff.fr.md). Elle remplace une première idée, comparer deux dossiers remplis par `git archive` : personne ne travaille avec deux versions du code sur son poste.

## 1. La question

« Qu'est-ce que ma branche change aux règles ? »

```
quod diff --git                      ce que je n'ai pas encore commité
quod diff --git main                 ce que ma branche change
quod diff --git v1.10.0              ce qui a changé depuis cette version
quod diff --git main bill.quod       la même chose, pour un seul programme
quod diff --git main..sa-branche     ce qu'une autre branche change, sans la récupérer
quod diff --git v1.9.0..v1.10.0      ce qui a changé entre deux versions
```

Rien à installer, rien à configurer, aucun fichier écrit. La nouvelle version est celle du dossier de travail, avec ce qui n'est pas encore commité ; avec `A..B`, c'est celle du commit B, et le dossier de travail n'est pas regardé.

## 2. La réponse

Sur ma branche, un taux passe de 2 à 3 dans `shop.quod`, que `bill.quod` importe.

```
quod diff --git main

rules/bill.quod (the module shop changed)

f: the result changes
    c = shop.B
        result  2  ->  3
    (examples: other inputs may change in other ways)

rules/shop.quod

rate: the result changes when c is B, and only then (proved)
    c = B
        result  2  ->  3
    the result is 1 higher there, always (proved)

2 programs touched, 2 not; compared with b21f376, where this branch left main
```

**`git diff` ne dirait rien de `bill.quod`** : son texte n'a pas changé. Pourtant, ce qu'il facture change. C'est ce que cette commande apporte de plus.

- **Seuls les programmes touchés sont comparés**, par leur texte ou par celui d'un module importé. Les autres sont comptés.
- **Une fonction est dite dans son fichier** : `rate` n'est pas répétée sous `bill.quod`.
- **Un fichier nouveau**, même pas encore suivi par Git, est nommé : `rules/draft.quod: new`. Un fichier supprimé aussi. Un fichier **renommé** est comparé avec l'ancien, comme Git le reconnaît.
- **Un programme qui ne se charge pas** est dit, et les autres sont comparés quand même.
- **Code de sortie** : 0 si rien ne change, 1 si quelque chose change ou est nouveau, 2 si un programme n'a pas pu être comparé ou si Git ne répond pas.
- Depuis un sous-dossier, seuls les programmes de ce sous-dossier sont regardés.

## 3. `main` veut dire « là où ma branche est partie »

Si `main` a avancé depuis, une comparaison directe attribuerait à ma branche, à l'envers, les changements des autres. La comparaison se fait donc avec le dernier commit commun, comme pour une demande de fusion sur GitHub. La dernière ligne de la réponse dit lequel.

Pour une version (`v1.10.0`) ou `HEAD`, qui sont dans l'histoire de la branche, c'est le commit lui-même.

La règle est la même pour `main..sa-branche` : on part de l'endroit où sa branche a quitté `main`. Git écrit cela `main...sa-branche` ; les deux écritures sont acceptées et donnent la même réponse.

## 4. Un module à part

- **`diff.quod` ne change pas.** Il compare deux programmes, sans savoir d'où ils viennent.
- **`git.quod`**, nouveau, ne fournit que des textes : quels fichiers ont changé, et le texte d'un fichier à un commit. Il demande peu de choses à Git : le commit d'un nom, l'ancêtre commun, les fichiers changés, la liste des programmes, le texte d'un fichier. **`branch.quod`**, nouveau aussi, choisit les programmes touchés et les fait comparer un par un.
- **La dépendance n'existe que si on tape `--git`.** Sans Git sur le poste, tout le reste marche comme avant, et `--git` répond `git was not found`.
- Quod sait déjà lancer un programme, il le fait pour z3. Côté hôte, il n'y a que le nom `git` à autoriser, et pour cette commande seulement.

## 5. Pour les agents

L'outil MCP `quod_diff` accepte `git: "main"`. La consigne du plugin : avant de demander une relecture, montrer à la personne ce que la branche change.

## 6. Ce que je ne ferais pas

- **Bloquer une fusion parce qu'une règle change.** Une règle a le droit de changer ; c'est le sceau qui demande l'accord d'une personne.
- **Se brancher sur `git diff`.** C'est possible aujourd'hui avec un réglage par poste, mais Git ne donne pas les modules de l'ancienne version, et la réponse remplacerait les lignes de texte.

## Ce qui est vérifié

`tests/diff/branch.py` crée un dépôt d'essai où `main` a avancé après le départ de la branche, et vérifie : le changement des autres n'est pas dit, `A..B` ne lit pas le disque, un fichier renommé est suivi, un fichier supprimé ou non suivi est nommé, un sous-dossier ou un chemin complet suffit, un programme qui ne se charge pas n'arrête pas les autres, un nom de version inconnu, un dossier sans dépôt et l'absence de Git donnent une erreur nette.

Pas essayé : Linux et macOS.

**Une limite** : un gros programme sans contrat, comme le compilateur lui-même, est long à comparer, car ce sont alors ses définitions qui sont comparées.
