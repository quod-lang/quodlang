# L'histoire du bug

29 décembre 2026. **Fait** (`selfhost/story.quod`, essais dans `tests/story/run.py`). Ce qui a changé en codant : `ensures #1 is broken` n'est pas répété à la fin ; l'histoire s'affiche sous l'erreur de l'endroit où elle finit ; une fonction qui rejoue une liste d'événements n'est pas une étape ; trois clauses refusées au plus ont leur histoire.

## 1. Le problème

Une carte cadeau de 50, deux caisses. Chacune lit le solde, puis encaisse en se fiant à ce qu'elle a lu.

```
struct Shop { balance: int, seen_a: int, seen_b: int, paid_a: bool, paid_b: bool }

fn new_card() -> Shop                              // une carte neuve : 50
fn look(s: Shop, t: Till) -> Shop                  // la caisse t lit le solde
fn pay(s: Shop, t: Till, amount: int) -> Shop      // la caisse t encaisse
  requires s.balance >= 0 && amount >= 0
  ensures result.balance >= 0
```

Aujourd'hui, Quod refuse `pay` :

```
card.quod(27,7): error: in pay: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: s = Shop(3, 51, 50, false, false), t = A, amount = 50
```

C'est juste, mais on se demande aussitôt : **une caisse peut-elle vraiment avoir lu 51 quand il reste 3 ?** Selon la réponse, on corrige le code ou on complète la règle. Aujourd'hui, Quod ne le dit pas.

## 2. La réponse proposée

### L'histoire existe : le code est à corriger

```
card.quod(27,7): error: in pay: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: s = Shop(3, 51, 50, false, false), t = A, amount = 50
    it can happen, in 4 steps:
      new_card()      Shop(balance: 50, seen_a: 0, seen_b: 0, paid_a: false, paid_b: false)
      1. look(A)      seen_a: 0 -> 50
      2. look(B)      seen_b: 0 -> 50
      3. pay(A, 1)    balance: 50 -> 49, paid_a: false -> true
      4. pay(B, 50)   balance: 49 -> -1, paid_b: false -> true
    ensures #1 is broken: result.balance >= 0
```

Seuls les champs qui changent sont écrits. L'histoire finit par la fonction refusée, mais pas forcément par le contre-exemple du dessus : c'est un autre cas, atteint pour de bon.

### Aucune histoire trouvée : la règle est peut-être trop faible

Un stock où l'on réserve, puis expédie. `reserve` ne réserve jamais plus que le disponible, donc le code est bon. Mais `ship` demande seulement `s.on_hand >= 0` :

```
stock.quod(21,28): error: in ship: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: s = Stock(2, 3), count = 3
    no story leads there: 10 states tried, starting from delivery
    if a Stock like this one should never exist, say so in the 'requires' of ship, and in the 'ensures' of the functions that return a Stock
```

On ajoute « jamais plus de réservé que de stock » aux trois fonctions, et le programme est prouvé (essayé).

**« No story » n'est jamais une preuve.** Quod dit ce qu'il a essayé, pas que c'est impossible. L'erreur reste une erreur.

### Pas de point de départ

```
    no function of this file makes a Shop without being given one: a story needs a start
```

## 3. Comment on indique le départ : on ne l'indique pas

Quod le lit dans le programme, sans mot nouveau :

- **l'état** est le type que la fonction refusée reçoit et rend (`Shop`) ;
- **les départs** sont les fonctions qui rendent un `Shop` sans en recevoir (`new_card`) ;
- **les événements** sont les fonctions qui reçoivent un `Shop` et en rendent un (`look`, `pay`).

Un état est donc possible quand le programme sait le fabriquer. Une seule fonction `step(s, event)`, avec un `enum` d'événements, marche aussi.

Chaque appel respecte les `requires`. Une histoire qui triche avec une règle n'en est pas une.

## 4. Comment on cherche

- **Du plus court au plus long**, sans repasser par un état déjà vu : la première histoire trouvée est la plus courte, parmi les valeurs essayées.
- **Les valeurs essayées** sont celles des limites du programme : les nombres qui y sont écrits, avec leurs voisins, et 0. Tous les cas d'un `enum`, les deux d'un `bool`. C'est déjà le choix de `quod examples`.
- **Une limite de travail**, comptée en appels et non en secondes : la réponse est la même sur toutes les machines.
- **Seulement après un refus.** Un programme prouvé ne coûte rien de plus.

Mesuré sur le prototype :

| Programme | Réponse | Appels |
|---|---|---|
| Un achat par caisse | histoire en 4 étapes | 227 |
| Achats libres (`step` et un `enum`) | histoire en 3 étapes | 179 |
| Achats libres, corrigé | rien en 8 étapes | 7 476 |
| Stock, règle trop faible | rien, les 10 états atteints avec ces valeurs sont vus | |

**La deuxième ligne est une surprise.** Quand rien n'interdit d'encaisser deux fois, l'histoire la plus courte n'a pas besoin de deux caisses : la même encaisse deux fois sur une vieille lecture. L'exemple en 4 étapes et deux caisses, annoncé avant cette maquette, n'était pas le plus court.

## 5. Ce que ça ne fait pas

- **Quod n'a toujours pas de concurrence.** On prouve des événements qui arrivent dans n'importe quel ordre, chacun d'un seul bloc. C'est au programme autour (une transaction, un verrou) de garantir ce bloc.
- **Une histoire qui demande une valeur inattendue peut être manquée**, d'où « no story » et jamais « impossible ».
- **Première version :** l'état est rendu tel quel. Une fonction qui rend `Option<Shop>` ou une paire attendra. Les fonctions qui reçoivent une capacité (fichiers, réseau) ne sont pas appelées.

## 6. Où ça se voit

- Dans `quod check`, sous le contre-exemple, sans option à connaître.
- Dans `--json` et pour les agents (MCP) : un champ `story`, la liste des étapes. Un agent sait alors s'il doit corriger le code ou la règle.
- Dans VS Code : dans le message de l'erreur.

## 7. À décider

**Automatique ou sur demande ?** Je propose automatique : celui qui a le plus besoin de l'histoire est celui qui ne connaît pas l'option.

## 8. Ordre du travail

1. Trouver l'état, les départs et les événements d'une fonction refusée.
2. La recherche, avec l'évaluateur de Quod, dans un module à part (`selfhost/story.quod`).
3. L'affichage, le JSON, les deux références du langage.
4. Essais : les quatre programmes de cette page, et un programme sans départ.
