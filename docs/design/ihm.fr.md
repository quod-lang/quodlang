# « Et l'interface ? » : ce que Quod peut prouver d'un écran

*Note du 25 décembre 2026. Réponse à une objection de développeurs ; rien n'est décidé, aucun code de Quod n'a changé pour elle.*

## L'objection

Quod ne couvre pas toute une application. L'interface, elle, n'est pas vérifiée, alors que c'est elle que les utilisateurs voient et manipulent.

**Elle est juste, et il faut commencer par le dire.** Une règle prouvée derrière un écran faux donne une application fausse. Répondre « l'IHM n'est pas notre sujet » serait la confirmer.

Mais « l'interface » mélange deux choses :

| | Exemples | Peut-on le prouver ? |
|---|---|---|
| **Ce que l'écran dit et permet** | le total affiché est celui qui sera facturé ; le bouton est actif quand il doit l'être ; un double clic n'envoie pas deux commandes ; un refus est expliqué | oui, c'est du calcul |
| **Ce que l'écran donne à voir** | le texte tient dans la case ; le contraste suffit ; le lecteur d'écran lit le bon mot ; on comprend où cliquer | pas avec Quod |

La première moitié n'a pas besoin d'une fenêtre. Elle s'écrit avec deux fonctions pures : `step`, ce que devient l'écran après une action, et `view`, ce qu'il montre. La fenêtre ne décide plus rien : elle affiche `view` et transmet les actions à `step`. Ce découpage n'est pas de nous, c'est celui d'Elm (*model, view, update*).

## L'essai

Un écran de commande : une quantité, une case « membre », un total, un bouton, un message, et un serveur qui accepte ou refuse. Le dossier est `C:\ClaudeCodeRepo\essai-ihm`, avec Quod 1.6.0, tel qu'il est publié.

Cinq promesses sont prouvées en cinq secondes environ, pour toutes les saisies :

1. le bouton est actif **exactement** quand le presser envoie une commande ;
2. le montant envoyé est celui qui est affiché ;
3. un bouton inactif est toujours accompagné d'une explication ;
4. pendant l'envoi, et une fois la commande acceptée, rien ne change ni ne renvoie la commande ;
5. quelle que soit la suite d'actions, sans refus du serveur, elle part une seule fois.

Six bogues ordinaires, introduits un par un :

| Bogue | Verdict |
|---|---|
| un double clic envoie deux fois | refusé, avec le cas |
| le bouton reste actif pendant l'envoi | refusé, avec le cas |
| le total affiché oublie la remise | refusé, avec le cas |
| le bouton est inactif sans explication | refusé, avec le cas |
| un champ change pendant l'envoi | refusé, avec le cas |
| après un refus du serveur, l'écran ne dit rien | **accepté : aucune promesse n'en parlait** |

La fenêtre, en Python (tkinter), fait une cinquantaine de lignes sans décision. Un test pilote les vrais boutons au hasard et compare chaque élément à `view` : 4 500 écrans en une seconde. La même logique générée en C# donne les mêmes écrans qu'en Python : 36 000 comparés, aucun écart.

### Ce que l'essai a raté

- **Le seul bogue involontaire était dans la fenêtre.** Ma première version n'envoyait jamais la commande : je lisais mal la valeur rendue par `step`. La preuve ne le voyait pas, et mon premier test non plus ; c'est le compte « 0 commande envoyée » qui l'a montré. La colle est petite, pas sûre : il lui faut un vrai test, de bout en bout.
- **Le sixième bogue passe.** Une promesse oubliée est oubliée. `view` et `step` n'ont pas d'`ensures`, donc rien n'exige qu'on y pense. `quod examples --function view` aide un peu : il montre des écrans à relire.
- **L'essai est petit**, un seul écran, et la même main a écrit la règle, les promesses et les bogues. Il montre que c'est possible, pas que cela vaut le coup sur une vraie application.

## Les autres en sont au même endroit

- **Midspiral** (Nada Amin et Fernanda Graciolli) fait la même chose avec Dafny et React : l'état de l'écran est prouvé puis compilé en JavaScript. Leur billet reconnaît la même limite : le raccord entre le code prouvé et React n'est pas vérifié, il se teste. Leur application avait aussi un « annuler » conforme à sa spécification et pénible à l'usage, parce que personne n'avait dit ce qu'est une étape. ([la méthode](https://midspiral.com/blog/from-intent-to-proof-dafny-verification-for-web-apps), [l'application](https://midspiral.com/blog/building-a-react-app-with-formally-verified-state))
- **VizAssert** (PLDI 2018) prouve des propriétés de mise en page de pages web, par exemple selon la taille des caractères. La seconde moitié n'est donc pas hors d'atteinte par principe, mais c'est un autre outil. ([article](https://homes.cs.washington.edu/~mernst/pubs/verify-layout-pldi2018.pdf), vu par son résumé seulement)

Nous n'avons donc pas l'antériorité : à citer si l'on en parle en public.

## Quelle fenêtre, dans quel langage ?

Quod n'a rien à fournir ici : son code s'appelle depuis n'importe quelle bibliothèque du langage.

| Cible | Windows, macOS et Linux | Remarques |
|---|---|---|
| **C#** | Avalonia ; Blazor dans un navigateur | WPF et WinForms : Windows seulement. MAUI : pas de Linux officiel, un relais par Avalonia est en préversion. Le plus confortable des trois pour une application de bureau. |
| **Python** | tkinter, livré avec la plupart des installations ; PySide6 (Qt, LGPL) ; NiceGUI ou Flet | tkinter suffit à un outil interne, PySide6 à une vraie application. Une application Python se distribue moins facilement. |
| **Rust** | Slint, egui, Dioxus ; Tauri (une page web dans une fenêtre) | Utilisable, encore jeune. Une enquête d'avril 2025, faite sous Windows, trouve le lecteur d'écran et la saisie du japonais corrects ou presque dans ces quatre-là, et défaillants dans beaucoup d'autres. |

Sources : [The Register sur MAUI et Avalonia](https://theregister.com/2026/03/23/maui_linux_avalonia), [guide des IHM Python](https://www.pythonguis.com/faq/which-python-gui-library/), [enquête sur les IHM Rust](https://www.boringcactus.com/2025/04/13/2025-survey-of-rust-gui-libraries.html). tkinter, Avalonia et egui ont été essayés ici, sous Windows seulement.

**Essai de grandeur réelle : un Tétris** (`examples/tetris`). Les règles, le tirage et le contenu de l'écran sont écrits et prouvés une seule fois, puis générés en Python, C# et Rust ; chaque fenêtre (tkinter, Avalonia, egui) ne fait que dessiner et transmettre les touches. Sur 67 944 écrans de parties enregistrées, les trois langages donnent la même chose. Les trois bibliothèques se pilotent sans écran, clavier compris : la fenêtre mince se teste donc bien, dans les trois langages.

**Le vrai trou est ailleurs : le web.** Beaucoup d'interfaces sont écrites en TypeScript, et Quod n'en génère pas. Aujourd'hui, une page peut appeler du Quod par un serveur, ou par WebAssembly à partir du Rust, comme le fait le *playground*. C'est faisable, mais personne ne le fera pour un formulaire.

## Ce que l'on peut répondre

> Vous avez raison, Quod ne vérifie pas les pixels. Mais regardez ce qui coûte cher dans un écran : un total qui n'est pas celui facturé, un bouton qui envoie deux fois, un refus passé sous silence. Tout cela est du calcul, et peut être prouvé. Il reste une fenêtre mince, qui ne décide rien, et que l'on teste.

Trois choses à ne pas dire :

- **que l'interface est vérifiée.** Ce qu'elle dit l'est, pas ce qu'on voit ;
- **que la plupart des bogues d'IHM sont des bogues de logique.** C'est plausible, nous ne l'avons pas mesuré ;
- **que cela vaut pour tout écran.** Pour une page qui affiche une liste, une preuve ne rapporte presque rien. Elle rapporte là où une erreur coûte : payer, signer, réserver, supprimer.

Si l'on insiste : ne pas tout couvrir n'est pas propre à Quod. Les tests unitaires et les types ne couvrent pas l'écran non plus. La bonne question est « qu'est-ce qui reste à relire ? ». Ici, il reste cinq promesses et une cinquantaine de lignes sans décision.

## Avis

1. **Ne pas construire de bibliothèque d'IHM.** Ce serait un autre projet, où Quod n'aurait rien de mieux que l'existant.
2. **Montrer cet écran.** Il répond mieux qu'un argument : on introduit le double clic, Quod montre le cas, puis on ouvre la fenêtre. Il irait bien dans la séance avec les collègues.
3. **TypeScript serait la seule réponse de fond**, et c'est un gros travail. À n'ouvrir que si quelqu'un, après avoir vu l'écran, dit : « je le voudrais dans ma page ».

Petit défaut trouvé en chemin : dans `quod examples`, un texte vide s'affiche `[]` au lieu de `""`.
