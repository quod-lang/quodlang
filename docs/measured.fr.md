# Ce que nous avons mesuré

*L'idée, les mesures et ce qui manque (en anglais) : [A compiler that refuses a contract that says too little](https://dev.to/malek_aitouaret_f026758c/a-compiler-that-refuses-a-contract-that-says-too-little-5521) (dev.to). La phase 0 en détail (en anglais) : [Green proofs, empty promises: when AI agents write their own specifications](https://dev.to/malek_aitouaret_f026758c/green-proofs-empty-promises-when-ai-agents-write-their-own-specifications-59lf) (dev.to).*

- **Phase 0, Dafny.** Sommé d'écrire du Dafny *vérifié*, un modèle plus petit a produit des
  contrats qui se prouvent mais ne disent presque rien : 5 sur 8 ne contraignaient qu'une longueur,
  un format ou une forme. L'une de ces méthodes était fausse, et la preuve ne l'a pas vu. D'où le
  [pilier 5](../spec/kernel.fr.md#5-spécifications-complètes) de Quod : chaque contrat doit déterminer
  son résultat.
- **Quod 0.1, par un agent.** Avec pour seul document la
  [référence du langage](../spec/quodlang.fr.md#le-langage), un agent a écrit les six tâches VerifBench
  sans chaînes de caractères ; les six se vérifient et passent les tests cachés
  ([passage quod1](../bench/quod/README.fr.md#un-agent-les-écrit)). Aucun contrat faible n'est passé.
- **Un contrat complet peut encore dire comment plutôt que quoi.** Dans ce passage, quatre des six définissaient
  le résultat par une seconde implémentation, ou recopiaient le corps. `quod check` signale
  désormais le [style de chaque contrat](../spec/quodlang.fr.md#style-des-contrats) (propriétés,
  modèle, recopie, aucun), avec un avertissement pour les deux derniers.
- **Un agent plus petit trouve les trous.** Un passage avec Haiku a trouvé trois manières de
  contourner le contrôle de complétude (un contrat qu'aucun modèle du solveur ne réfutait, un
  `loose` qui accepte tout, pas d'ensures du tout), toutes désormais détectées.
- **Des programmes plus grands.** Deux modèles ont écrit des moteurs de facturation d'environ 300
  lignes sur trois modules : 24 sur 24 vérifiés et conformes à un oracle
  ([rapport](../bench/runs/t9-billing/report.md)). Règles et oracle ont le même auteur que le
  compilateur : un test écrit par quelqu'un d'autre est la prochaine étape.
- **Tâches inédites : demandé, ou imposé.** Sur 72 passages à six tâches nouvelles
  ([rapport](../bench/runs/t7-heldout/report.md)), chaque consigne, en Dafny comme en Quod, demandait à
  l'agent des contrats qui capturent entièrement le résultat, et sur ces tâches il l'a fait : aucun
  contrat accepté n'était faux, dans aucun bras. Ce qui a séparé les bras, c'est ce qui pouvait être
  vérifié : les 33 contrats Quod acceptés ont tous pu être confrontés à des résultats faux, contre 25
  sur 36 en Dafny, et l'outil lui-même a établi que 26 sur 33 déterminent leur résultat (ou
  déclarent leur liberté), contre 12 sur 36 pour ceux de Dafny. Dafny n'a pas ce contrôle : ces 12 ont été établis en
  appliquant celui de Quod aux contrats Dafny ([instrument](../bench/dafny-complete/)), que l'un des deux bras Dafny
  devait utiliser pendant l'écriture (4 sur 18 sans lui, 8 sur 18 avec). La phase 0 montre ce qui arrive quand la
  consigne ne le demande pas : 5 contrats sur 8 ne disaient presque rien, et ils étaient vérifiés.
  Quod ne dépend pas de la consigne : un contrat qui en dit trop peu ne compile pas. Dire si le contrat est bien
  ce qui était voulu revient à la personne, et c'est le rôle du sceau : une
  personne vérifie l'intention une fois, le prouveur y tient le code.
- **Le vérificateur est attaqué publiquement.** Des revues adverses (par un modèle de langage, avec
  des programmes rejouables) cherchent des fausses preuves. Les quatre premières, jusqu'à la 0.4.0, ont trouvé
  entre autres un axiome de longueur trop fort et un z3 qui répondait `unsat` après une vérification interrompue.
  La dernière, de la 1.12.0 en décembre 2026, a trouvé quinze programmes faux qui étaient acceptés : la 1.13.0 les
  refuse tous, et ce sont maintenant des [tests](../tests/attacks/unsound).
  Comme pour tout vérificateur, d'autres revues sont les bienvenues.
