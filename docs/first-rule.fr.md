# Votre première règle en Quod

*[English](first-rule.md) · Français*

Dix minutes, une petite règle de gestion : *la livraison est gratuite dès 50 € ; en dessous, elle coûte 4,90 €*. Vous verrez
Quod refuser une promesse trop vague, puis trouver une erreur au cas limite, et enfin vous donner une fonction Python.

Rien à installer pour les trois premières étapes : chaque programme s'ouvre dans le navigateur, prêt à être vérifié.

## 1. Dire ce qu'on veut, trop vaguement

Quod a des nombres entiers et pas de décimaux : **comptez l'argent en centimes**. 50 € s'écrit `5000`, et 4,90 € s'écrit
`490`. Rien ne se perd dans les arrondis.

```rust
// Les montants sont en centimes : 5000 vaut 50,00 euros.
fn delivery_fee(total: int) -> int
  requires total >= 0
  ensures result >= 0
{
  if total >= 5000 { 0 } else { 490 }
}
```

- `requires` : ce que l'appelant doit respecter. Le total d'une commande n'est jamais négatif.
- `ensures` : ce que la fonction promet. `result` est la valeur qu'elle rend.
- Entre les accolades se trouve le code. La dernière expression est le résultat.

**[Vérifier dans le navigateur](https://quod-lang.github.io/quodlang/playground/#code=RY3BCsIwDIbvfYr_qKCuBz04cE_gO0jRFApdik06kLF3N5sHDyFfvj8kXYc7CcbCGlgFYgBiPIk1jZb0uHjvMYWmRgdDarXIyUXGi3KaqH4ekWinRUPukVj3OA5rd0Cld0vVzmwphhu8WWJpq7RqWX92Np_if2_7OsNjAWUhw_PVBre4Lw)** : le code est juste, et Quod le refuse.

```
error: in delivery_fee: the contract accepts two different results for the same input: add ensures clauses until only the intended result is allowed, or declare the freedom with 'loose'
    witness: total = 0, result_a = 1, result_b = 0
```

« Les frais ne sont pas négatifs » est vrai et ne dit presque rien : pour une commande de 0, des frais de 1 centime et des
frais de 0 tiendraient tous deux cette promesse. Qui ne lit que la promesse ne connaît pas la règle.

## 2. Le dire complètement

Remplacez cette promesse par la règle elle-même. `==>` se lit « alors » :

```rust
// Les montants sont en centimes : 5000 vaut 50,00 euros.
fn delivery_fee(total: int) -> int
  requires total >= 0
  ensures total >= 5000 ==> result == 0
  ensures total < 5000 ==> result == 490
{
  if total >= 5000 { 0 } else { 490 }
}
```

**[Vérifier dans le navigateur](https://quod-lang.github.io/quodlang/playground/#code=bY1BCsIwEEX3OcVfKqjNQhcWmxN4Byk6hUA6xcykUErv7tid0tU8_n_8qSrcSdAPrC2rQAxAjCexxt6aGhfvPca2qNHBkEoe5OQ6xotSHClPj45op4O2qUZk3eMYvtcBmd4lZptZW4QG3lJiKT_h-qJpgvlSkhpueLct7Xz1bjY1dn9rMzwWUBIyNAuLW9wH)** :

```
verified: 2 proof obligation(s) proved; 1 of 1 contract(s) determine their result; how the contracts are stated: 1 by properties
```

Ce ne sont pas des tests qui ont réussi : c'est vrai pour tous les totaux de commande.

## 3. Se tromper

Écrivez `>` au lieu de `>=` dans le code, sans toucher à la promesse : `if total > 5000 { 0 } else { 490 }`.

**[Vérifier dans le navigateur](https://quod-lang.github.io/quodlang/playground/#code=bY1BCsIwEEX3OcVfKqjNQhcWmxN4Byk6hUA6xcykIKV3d6y4ELqax_-PP1WFKwn6gbVlFYgBiHEn1thbU-PkvcfYFjXaGVLJgxxcx3hQiiPl160j2uigbaoRWbfYh891QKZnidlmlhahgbeUWMpfuLxommC-lKSGK95lTTuevZtMjd1v7WtN8JhBScjQJMxudm8)** :

```
error: in delivery_fee: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: total = 5000
```

Une commande d'exactement 50 € aurait payé la livraison. Quod nomme la promesse rompue (`ensures #1`, la première) et donne
la commande qui la rompt.

## 4. L'utiliser dans votre code

Avec Python sur votre machine, `pip install quodlang` vous donne la commande `quod`, avec Z3 dedans. Enregistrez le programme de
l'étape 2 sous le nom `delivery.quod`, ouvrez un terminal dans son dossier, et lancez :

```
quod check delivery.quod
quod examples delivery.quod
quod run delivery.quod --function delivery_fee -- 3000
quod build delivery.quod --target python
```

Dans VS Code, l'[extension](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang) vérifie le programme à chaque enregistrement, sans rien d'autre à installer.

Sans Python, [téléchargez Quod](https://github.com/quod-lang/quodlang/releases/latest), décompressez-le, et travaillez dans ce dossier : écrivez `./quod` au lieu de `quod` (`.\quod` dans PowerShell). Sous macOS, lancez d'abord `xattr -d com.apple.quarantine quod z3`.

`examples` montre la règle sous forme de résultats : c'est le plus simple pour voir si c'est bien celle que vous vouliez.

```
    total = 5000  ->  0      at the edge of total >= 5000
    total = 0     ->  490    at the edge of total >= 0
    total = 5001  ->  0
    total = 4999  ->  490
```

`run` appelle votre fonction avec les valeurs placées après `--`, une par paramètre, et affiche ici `490`. Essayez les vôtres : `5000`, `-1`, `49.90`.

`build` écrit `delivery.py`, un module ordinaire :

```python
from delivery import delivery_fee

print(delivery_fee(3000))  # 490
print(delivery_fee(5000))  # 0
```

`--target csharp` et `--target rust` écrivent la même fonction pour ces langages.

## Si Quod dit non

| Vous avez écrit | Que faire |
|---|---|
| `float`, ou `4.90` | Comptez dans la plus petite unité : les centimes pour l'argent, les minutes pour le temps. |
| 15 % d'un montant | `total * 15 / 100`. Pour des montants positifs ou nuls, `/` laisse tomber le reste : si votre règle arrondit autrement, dites-le dans la promesse. |
| `total >= 5000 => ...` | « Alors » s'écrit `==>`. |
| `fee += 1000` | `fee = fee + 1000`, avec `fee` déclaré par `let mut fee = ...`. |
| Un code qui paraît juste, et une promesse qui « cannot be proved » | Suivez votre code à la main avec les valeurs du contre-exemple, et comparez avec la promesse : l'un des deux ne dit pas ce que vous vouliez. |
| « the contract contradicts itself » | Votre code n'y est pour rien : deux promesses ne peuvent pas être vraies ensemble. « Gratuit pour les abonnés » et « 4,90 € sous 50 € » se contredisent pour un abonné qui commande pour 30 €. Dites laquelle l'emporte : `!member && total < 5000 ==> result == 490`. |

## Ensuite

- **Laisser un agent l'écrire.** Avec le [plugin pour Claude Code](../plugins/quod/README.md), ou [un autre agent](mcp.fr.md),
  décrivez votre règle avec vos mots : l'agent écrit le programme et sa preuve, vous lisez les promesses et les exemples.
- **Empêcher la promesse de changer.** `quod seal` enregistre les contrats que vous approuvez : voir les
  [contrats scellés](../spec/quodlang.fr.md#contrats-scellés).
- **Tout le langage** est dans la [référence](../spec/quodlang.fr.md#le-langage).

Un point obscur, ou quelque chose qui ne marche pas ? [Dites-le-nous](https://github.com/quod-lang/quodlang/issues/new/choose) :
les dix premières minutes sont ce que nous voulons le plus réussir.
