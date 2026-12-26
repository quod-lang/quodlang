# Des exemples qui disent d'où vient le résultat : maquette

26 décembre 2026. **Maquette écrite à la main**, aux valeurs vraies (dernière section). Jugée claire le même jour, puis écrite dans le compilateur (`selfhost/explain.quod`) ; l'affichage réel, un peu différent, est dans la référence.

**Fait ensuite :** le voisin qui ne change rien au total (`same   o.client = Standard  ->  still total = 95`). **Ce qui manque :** sur un grand contrat comme le devis, la recherche s'arrête avant de rencontrer un code plafonné. Suite de `intention.fr.md`, section « La démonstration d'un résultat ».

Pour lire : les montants sont en centimes, et l'affichage est en anglais comme le reste de `quod`.

## 1. Une règle à paliers

Le contrat (`tests/examples/booking.quod`), qui rembourse selon les heures avant le séjour :

```
fn refund(paid: nat, hours: nat) -> nat
  ensures hours > 48 ==> result == paid
  ensures 24 <= hours <= 48 ==> result == paid / 2
  ensures hours < 24 ==> result == 0
```

Aujourd'hui :

```
    paid = 100, hours = 48  ->  50     at the edge of hours > 48
    paid = 100, hours = 49  ->  100
```

Maquette :

```
    paid = 100, hours = 48  ->  50
        rule       24 <= hours <= 48
        result     paid / 2 = 100 / 2 = 50
        one more   hours = 49  ->  100     (rule: hours > 48)
```

Ce qu'on y voit : à 48 heures pile, on perd la moitié. Si la demande disait « remboursé à partir de 48 heures », l'erreur est sous les yeux.

## 2. Un choix dans une liste

Le contrat (`tests/examples/records.quod`) : personne ne passe avant celui qui est désigné ; à égalité, le premier de la liste.

Aujourd'hui :

```
    team[0] = Person(trainee: true, this_week: 3, last_day: 2)
    team[1] = Person(trainee: false, this_week: 3, last_day: 2)
      ->  1
```

Maquette :

```
    team[0] = Person(trainee: true, this_week: 3, last_day: 2)
    team[1] = Person(trainee: false, this_week: 3, last_day: 2)
      ->  1
        team[1] goes before team[0]
            this_week  3 = 3        same
            trainee    false, true  decides
```

Ce qu'on y voit : quel critère a tranché, et lequel était à égalité. `last_day` n'apparaît pas : la règle n'en tient pas compte, ce qui est peut-être un oubli.

## 3. Un calcul en plusieurs étapes

Le devis (`examples/quote/quote.quod`). Un client fidèle commande 10 articles à 12,00 € et 1 à 200,00 €, avec un code de 20 % valable dès 200,00 €, le dernier jour du code.

Aujourd'hui, `result` est une seule ligne de douze nombres, sans un mot sur leur origine.

Maquette :

```
    o.client = Loyal, o.day = 100
    o.promo = Promo(gift: Percent(20), minimum: 20000, last_day: 100)
    o.lines[0] = Line(quantity: 10, price: 1200, vat: Normal)
    o.lines[1] = Line(quantity: 1, price: 20000, vat: Normal)
      ->  sums.total = 32462

        subtotal     31940    11940 + 20000
        client_off     958    rounded(31940 * 30)
        promo_asked   6196    rounded((31940 - 958) * (10 * 20))
        cap           6388    31940 / 5
        promo_off     5430    958 + 6196 > 6388, so 6388 - 958         fate = Capped
        goods        25552    31940 - (958 + 5430)
        shipping      1500    25552 < 30000
        vat_normal    5410    rounded((25552 + 1500) * 200)
        total        32462    25552 + 1500 + 5410 + 0 + 0

        close to this one
          o.day = 101          ->  total = 37178     fate = Expired, shipping = 0
          o.client = Standard  ->  total = 32462     the same
```

Ce qu'on y voit, sans refaire le calcul :

- **un client fidèle paie autant qu'un client ordinaire** dès que le code atteint le plafond : sa fidélité ne lui rapporte rien. Est-ce voulu ?
- **la remise fait perdre le port gratuit** : 319,40 € d'articles, mais 255,52 € après remise, donc 15,00 € de port.

Les deux sont dans les règles, et prouvés. Seule une personne peut dire si c'est ce qu'elle voulait.

## Ce que la maquette retient

1. **Tout vient du contrat**, calculé par Quod. L'agent ne raconte rien.
2. **La règle qui s'applique, puis le calcul avec les valeurs.** Une seule étape par ligne.
3. **Un ou deux cas voisins**, choisis parce qu'une autre règle s'y applique, ou parce que le résultat ne bouge pas alors qu'on s'y attendait.
4. **Rien de plus quand le résultat est évident** : une constante, ou une entrée rendue telle quelle.

## Ce qu'elle ne règle pas

- **Le choix du voisin.** Ici, il a été fait à la main. « Une autre règle s'applique » se calcule ; « on s'attendait à un changement » est plus difficile : il faudrait essayer chaque valeur d'un enum et signaler celles qui ne changent rien.
- **Les noms des étapes.** Ils viennent des champs de `Sums`. Un contrat qui rend un seul nombre n'a que les noms de ses fonctions.
- **Les définitions récursives** (`gross`, `weight`) : on montre leur valeur, pas leur déroulement.
- **Un contrat par propriétés** (une liste triée, un arrondi) n'a pas de calcul à montrer : la règle et le voisin seulement.
- **Le temps.** Mesuré : sur le devis, la preuve prend 278 secondes et passe avant les exemples. Elle n'est gardée que pour les modules importés, donc un programme en un seul fichier est reprouvé à chaque commande.

## D'où viennent les valeurs

- Exemples 1 et 2 : sortie de `quod examples` en 1.8.0 ; les comparaisons de l'exemple 2 sont prouvées par un lemme.
- Exemple 3 et ses voisins : `examples/quote/draft.py`, et le Python généré par Quod, qui donnent les mêmes nombres.
