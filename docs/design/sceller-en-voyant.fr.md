# Voir ce qui change avant de sceller de nouveau : maquette

27 décembre 2026. **Maquette écrite à la main**, acceptée et codée le jour même. Deux écarts : la réponse se tape sur la ligne sous la question, et toutes les fonctions s'affichent ensemble à la fin de la comparaison. Une précision : un programme ou un sceau modifié pendant la comparaison n'est pas scellé. Suite de [diff-scelle.fr.md](diff-scelle.fr.md).

L'exemple est le même petit devis. `price` est scellé, avec une livraison gratuite à partir de 300.

## 1. La question

Un agent propose la livraison gratuite dès 250. Tu es d'accord, et tu scelles. Aujourd'hui :

```
quod seal rules.quod

sealed 1 function(s) in contracts.lock: price (1 in all)
```

L'ancienne règle est remplacée sans que la commande ait dit en quoi la nouvelle est différente. `quod diff rules.quod` le sait, mais il faut penser à le lancer avant.

## 2. Ce que tu verrais

```
quod seal rules.quod

price: sealed, and the result changes when 250 <= left_of(o) < 300, and only then (proved)
    the definition of `shipping_on`, which the contract calls, changed
    o = Order(client: Standard, code: NoCode, goods: 299, day: 2)
        shipping  15   ->  0
        total     314  ->  299
    shipping is 15 lower there, always (proved)
    total is 15 lower there, always (proved)

Seal this in place of the old rule? [y/N] y
sealed 1 function(s) in contracts.lock: price (1 in all)
```

À gauche de la flèche, ce que tu avais scellé. À droite, ce que tu t'apprêtes à sceller. Toute autre réponse que `y` laisse le sceau tel qu'il est :

```
Seal this in place of the old rule? [y/N]
nothing was sealed
```

**Une seule question pour tout le fichier**, après toutes les différences. Pour n'en prendre qu'une partie : `--fn NOM`, comme aujourd'hui.

## 3. Quand la question n'est pas posée

- **Premier sceau d'une fonction** : il n'y a rien à comparer. La commande scelle comme aujourd'hui.
- **Rien n'a changé** : comme aujourd'hui.

Une réécriture sans effet pose la question, car le texte scellé change. Mais la réponse est facile :

```
price: sealed, and nothing changes (proved for every input)
    the definition of `code_part`, which the contract calls, changed

Seal this in place of the old rule? [y/N]
```

## 4. Quand la comparaison est impossible

Un type ou une signature a changé, par exemple. La commande le dit, et montre le texte :

```
price: sealed, and not compared: the type Sums is not the one that was sealed
    the type `Sums`, which the contract uses, changed: struct Sums { ..., left: int, shipping: int, ... }
    became struct Sums { ..., shipping: int, left: int, ... }

What changes is not known. Seal this in place of the old rule? [y/N]
```

## 5. Le temps

Sur cet exemple, la réponse prend 3 secondes. Sur le devis complet, il faut environ une minute.

- Le nom des règles réécrites s'affiche tout de suite, avant la recherche : `comparing with the sealed rule: price ...`.
- Chaque fonction s'affiche dès qu'elle est prête, sans attendre les autres.
- `--no-diff` scelle sans comparer, pour qui vient de lire `quod diff`. La question reste posée.

Montrer les exemples d'abord et la preuve ensuite demanderait d'afficher deux fois la même fonction. Je ne le ferais que si l'attente gêne à l'usage.

## 6. Sans personne devant l'écran

La question suppose un terminal. Dans un script, il n'y a personne pour répondre.

- **Sans terminal, une règle scellée n'est pas remplacée** : la commande affiche les différences, dit `nothing was sealed`, et sort avec le code 1.
- `--yes` répond d'avance, pour un script qu'une personne a écrit.

C'est un changement de comportement : un script qui remplace un sceau aujourd'hui devra ajouter `--yes`. Un premier sceau n'est pas concerné.

`--yes` n'est pas une protection, et la question non plus : un agent qui peut lancer la commande peut aussi répondre. Ce qui protège le sceau reste ce que dit la référence (CODEOWNERS, un dossier que l'agent ne peut pas écrire) et la garde du plugin.

## 7. Du côté de l'agent

L'agent ne scelle pas. Il pourrait en revanche te montrer la différence avant de te demander de le faire.

- **Un outil MCP `quod_diff`**, qui rend la même réponse que `quod diff FILE`. Il ne lit que le programme et le sceau, et n'écrit rien.
- **Une consigne dans le plugin** : quand une règle scellée doit changer, l'agent lance `quod_diff`, te dit en français ou en anglais ce qui change et ce qui est prouvé, puis te donne la commande.

Ce que tu lirais :

> La livraison gratuite dès 250 change le prix quand le montant après remises est entre 250 et 299, et seulement alors. C'est prouvé. Dans ce cas, le client paie toujours 15 de moins. Si c'est ce que tu veux : `quod seal rules.quod`.

La phrase est de l'agent, donc elle peut être fausse. La commande te remontre la réponse de z3 juste avant la question : c'est elle qui fait foi.

## 8. Avec `--accept`

`--accept` scelle un contrat plus fort que l'ancien, déjà prouvé comme tel. La différence serait affichée de la même façon, avec la même question. Un contrat `loose` n'est pas comparé : la commande dirait seulement que le nouveau contrat est plus fort, et montrerait les deux textes.

## 9. Ce qui ne bouge pas

- `quod check` refuse et accepte comme avant.
- Le format de `contracts.lock` ne change pas.
- `quod diff` ne scelle toujours rien.

## Ce qui est vérifié

- Les réponses des sections 2, 3 et 4 sont celles de `quod diff rules.quod` aujourd'hui, contre le sceau d'essai de `tests/diff/sealed` (celle de la section 4 est abrégée). Les questions et les lignes `comparing`, `nothing was sealed` sont écrites à la main.
- Les temps sont mesurés : 3 secondes pour cet exemple, moins d'une seconde quand rien n'a changé ou qu'un type empêche de comparer. Le devis complet a pris de 28 à 79 secondes entre deux fichiers, selon le changement et la charge de la machine.
- Que la commande peut poser une question au terminal n'est pas essayé.
