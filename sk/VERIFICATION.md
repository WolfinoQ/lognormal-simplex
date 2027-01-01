# Ako overiť dôkaz v Lean 4

[Lognormal Simplex](../README.md) · **Slovenčina** · [English](../eng/VERIFICATION.md)

[Úvod](README.md) · [Písomný dôkaz](PROOF.md) · [Presné znenie vety](LognormalSimplex.lean) · [Kredity](REFERENCES.md)

## Opakovanie kontroly

Stiahnite a rozbaľte archív ZIP alebo naklonujte repozitár. Git potrebujete aj pri použití archívu, lebo Lake ho používa na získanie závislostí. Nainštalujte správcu verzií Lean [Elan](https://lean-lang.org/install/). Overte, že z príkazového riadka môžete spustiť Git, `curl` a `tar`. Z koreňa repozitára prejdite do slovenského priečinka príkazom `cd sk`. Nasledujúce príkazy spustite tam, kde je súbor `lean-toolchain`. Pri prvom spustení potrebujete internet a niekoľko gigabajtov voľného miesta. Elan vyberie verziu Leanu určenú projektom. Python ani virtuálne prostredie nepotrebujete. Použite súbory [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) a [lake-manifest.json](lake-manifest.json) v dodanej podobe.

**1. Pripravte knižnicu.** Pre túto verziu postačujú dva moduly Mathlib aj so všetkými ich závislosťami. Zahŕňajú všetkých 13 priamych importov projektu.

~~~sh
lake exe cache get Mathlib.MeasureTheory.Measure.Portmanteau Mathlib.MeasureTheory.Measure.Sub
~~~

Ak už máte v projekte pripravenú zodpovedajúcu verziu Mathlib, môžete prejsť na druhý krok. Podporu výberu modulov opisuje [nápoveda nástroja cache pre túto verziu](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Cache/Main.lean). Všeobecný postup je v [návode komunity Lean](https://leanprover-community.github.io/install/project.html).

**2. Spustite kontrolu zo zdrojov.** Predchádzajúci preklad projektu Lognormal Simplex sa nevyžaduje.

~~~sh
lake env lean --run Verify.lean
~~~

[Verify.lean](Verify.lean) kontroluje zvolené jazykové vydanie v troch krokoch.

1. **Kontrola súborov.** V každom vydaní má byť 18 súborov Lean. Patrí sem 16 dôkazových modulov, súbor [ExpectedStatements.lean](ExpectedStatements.lean) a samotný overovač. Pred prekladom a znova pred ohlásením úspechu overovač skontroluje zoznam súborov aj vo všetkých podpriečinkoch. Vynechá len položky `.lake` a `.git` v koreni vydania. Pri chýbajúcom alebo nadbytočnom súbore `.lean` či symbolickom odkaze v kontrolovanom strome overenie zlyhá.
2. **Opätovná kontrola dôkazov.** Overovač postupne preloží dôkazové moduly a očakávané znenia viet s dvoma vláknami do nového dočasného priečinka. Skontroluje, odkiaľ sa každý modul načítal, a cez [`Lean.Environment.replay`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean) znova predloží deklarácie jadru Leanu. Odmietne nové axiómy, neúplné dôkazy a deklarácie označené `unsafe` alebo `partial`. Vo všetkých týchto deklaráciách povoľuje iba štandardné axiómy `propext`, `Classical.choice` a `Quot.sound`.
3. **Porovnanie znení viet.** Pri každej z 27 viet jadro skontroluje, či je jej typ definične rovný očakávanému výroku. Ak napríklad záver vety `nieJeSimplex` nahradíme výrokom `True`, kontrola zlyhá aj pri rovnakom mene a rovnakých axiómach. Päť záverov v tabuľke nižšie je zapísaných samostatne len pomocou Mathlib a miestnych definícií v súbore `ExpectedStatements.lean`. Ďalších 22 tvrdení využíva aj definície z dôkazových modulov.

Úspešný beh má návratový kód nula. Pri dodanej verzii sa po výpise axióm končí riadkami

~~~text
Počet typov viet overených podľa ExpectedStatements.lean je 27.
Jadro Lean overilo všetky deklarácie projektu (16 modulov).
Počet deklarácií je 260, z toho 194 viet vrátane pomocných.
Kontrola prešla bez nových axióm a bez nedokončených dôkazov.
~~~

Počty sa týkajú 16 dôkazových modulov vrátane deklarácií vytvorených prekladačom. Očakávané znenia viet sa kontrolujú osobitne. Overenie sa opiera o to isté jadro Leanu, importované knižnice, overovač a očakávané znenia viet. Zhodu formalizácie s otázkou v článku treba posúdiť aj matematicky. Overenie nepotvrdzuje historické prvenstvo.

## Čo presne Lean kontroluje

V súbore [LognormalSimplex.lean](LognormalSimplex.lean) je hlavný výrok rozpísaný bez projektových skratiek pre momenty, krajné body, merateľný priestor a reprezentáciu. Pri porovnávaní s [rovnicou (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) a [otázkou na s. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) sú podstatné tieto miesta.

* `ℝ≥0` zahŕňa nulu. Index `n : ℕ` zahŕňa nultý moment. Podmienka `Integrable` výslovne vyžaduje integrovateľnosť.
* `E` je v tomto súbore typ krajných bodov. V písomnom dôkaze sa označuje `ext K`. Predpis `borel E` berie borelovskú štruktúru podpriestoru pre slabú topológiu.
* `¬ ∀ ν ∈ S, ∃! ρ …` popiera požiadavku, aby **každá** miera mala **práve jednu** reprezentáciu. Na odvodenie existencie dvoch rôznych reprezentácií ešte treba existenciu aspoň jednej pre každú mieru.

| Veta | Obsah a predpoklady |
|---|---|
| [`LognormalSimplex.nieJeSimplex`](LognormalSimplex.lean) | Záporná odpoveď pre každé reálne $c>1$. Rovnosť zmesí sa testuje na všetkých borelovských množinách. |
| [`AGK_family`](LognormalSimplex/WeakBorel.lean) | Ľubovoľný merateľný priestor parametrov a rodina vo $V_c$ s merateľným vyhodnotením na každej borelovskej množine. |
| [`AGK_barycentre`](LognormalSimplex/Barycentre.lean) | Rovnaká záporná odpoveď pri testovaní ohraničenými spojitými reálnymi funkciami. |
| [`no_common_maximum`](LognormalSimplex/Dominance.lean) | Istá dvojica mier v momentovom kuželi nemá v tomto kuželi najväčšiu spoločnú dolnú hranicu. |
| [`AGK_continuum`](LognormalSimplex/Continuum.lean) | **Ak** každá miera má reprezentáciu, **potom** pre niektorú mieru existuje injekcia z $[0,1]$ do množiny jej reprezentácií. |

Obe jazykové verzie používajú rovnaké názvy viet, aby sa dali dôkazy priamo porovnať. Posledné štyri názvy patria do menného priestoru `LognormalSimplex.Refinement.Three`. Existenciu potrebnú pre posledný riadok zabezpečuje [klasická veta v § 5](PROOF.md#example). Kompaktnosť, použitie Choquetovej vety, identifikáciu konkrétnej miery s viacerými reprezentáciami a [rozšírenie na iné momentové úlohy](PROOF.md#general) dokazujeme písomne.

## Súvis medzi textom a kódom

| Krok v dôkaze | Zdrojové súbory |
|---|---|
| Tabuľka so štyrmi políčkami a vnútorné usporiadanie | [Refinement](LognormalSimplex/Refinement.lean), [ConeOrder](LognormalSimplex/ConeOrder.lean), [MomentCone](LognormalSimplex/MomentCone.lean) |
| Merateľné zmesi a prechod z pravdepodobností na konečné miery | [Representation](LognormalSimplex/Representation.lean), [WeakBorel](LognormalSimplex/WeakBorel.lean) |
| Dve lineárne rovnice, zrušenie zmien momentov a spor v jednom políčku | [Triple](LognormalSimplex/Triple.lean), najmä `coefficients`, `annihilates`, `two_tests` a `bad_cell` |
| Polohy bodov, váhy, posun indexu a prechod od $c$ k šiestej odmocnine | [Atoms](LognormalSimplex/Atoms.lean), [Parameters](LognormalSimplex/Parameters.lean) |
| Konvergencia radov, momentové rovnice a prenos na skutočné miery | [Bilateral](LognormalSimplex/Bilateral.lean), [AtomicCone](LognormalSimplex/AtomicCone.lean), [ZBridge](LognormalSimplex/ZBridge.lean), [GridMeasure](LognormalSimplex/GridMeasure.lean) |

Písomná lema 3 pracuje s normalizovanými mierami a všeobecným $z$. Lean používa priamo mriežkové váhy pred delením ich súčtom a $z=-1$. Preto v prvej rovnici pre koeficienty vystupujú aj hmotnosti jednotlivých mriežok. Rovnosť predpísaného momentu $\sqrt{c^{n^2}}$ s reálnou mocninou $c^{n^2/2}$ dokazuje `AGK58_eq`.

## Riešenie problémov a súkromie

* Ak sťahovanie zlyhá, skontrolujte pripojenie a miesto na disku. V tom istom priečinku zopakujte prvý krok. Príkazom `lake --version` overte, že Lake používa Lean 4.24.0.
* Ak sa zoznam súborov nezhoduje, skontrolujte chýbajúce súbory a nadbytočné súbory `.lean` vrátane záložných kópií. Pri nezhode typov porovnajte označenú vetu s príslušným výrokom v súbore [ExpectedStatements.lean](ExpectedStatements.lean).
* Ak overenie zlyhá, skontrolujte, či dočasný priečinok existuje a dá sa doň zapisovať. Overovač oznámi názov prekladaného modulu. Výpis prekladača potlačí, pretože chybové správy môžu obsahovať lokálne cesty. Podrobnosti získate lokálne príkazmi `lake build LognormalSimplex` a potom `lake env lean ExpectedStatements.lean`. Samotný úspešný preklad nezahŕňa opätovnú kontrolu jadrom z druhého kroku.
* Overovač používa vyhľadávacie cesty Leanu a dočasný priečinok. Neodosiela súbory. Pri sťahovaní závislostí sa nástroje pripájajú k externým serverom. Elan, Git, Lake aj prekladač môžu vo svojich správach uviesť lokálne cesty. Pred zdieľaním skontrolujte výpisy aj snímky obrazovky.

## Reprodukovateľnosť

Projekt používa [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) a [túto revíziu Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Obe vydania sme otestovali s novou inštaláciou Leanu v oddelenom profile. Revízie všetkých deviatich závislostí sa zhodovali s dodanými manifestmi.

Dve skúšky zlyhania si môžete zopakovať na samostatných kópiách vydania. V jednej pridajte vedľa overovača prázdny súbor `Extra.lean`. V druhej nahraďte záver a dôkaz vety `nieJeSimplex` zápisom `True := (And.intro True.intro (AGK_original c hc)).left`. Parametre vety a očakávané znenie ponechajte bez zmeny. V oboch kópiách spustite druhý krok. Prvý pokus sa má skončiť pred prekladom, druhý má ohlásiť nezhodu typu vety `LognormalSimplex.nieJeSimplex`. Oba majú vrátiť kód 1.
