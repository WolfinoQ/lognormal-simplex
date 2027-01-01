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

[Verify.lean](Verify.lean) spúšťa prekladač postupne s dvoma vláknami. Prekladá do nového dočasného priečinka a overuje, že odtiaľ načítal všetky moduly projektu Lognormal Simplex. Podkladom je knižnica Mathlib s jej závislosťami. Program oddelí deklarácie projektu, odmietne nové axiómy, neúplné dôkazy a deklarácie označené `unsafe` alebo `partial`. Potom cez [`Lean.Environment.replay`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean) predloží deklarácie znova jadru Lean.

Úspešný beh má návratový kód nula. Pri dodanej verzii sa po výpise axióm končí riadkami

~~~text
Jadro Lean overilo všetky deklarácie projektu (16 modulov).
Počet deklarácií je 260, z toho 194 viet vrátane pomocných.
Kontrola prešla bez nových axióm a bez nedokončených dôkazov.
~~~

Počet zahŕňa aj pomocné deklarácie vytvorené prekladačom. Program zvlášť overuje prítomnosť 27 pomenovaných viet. Pri piatich nižšie uvedených záveroch povoľuje iba štandardné axiómy `propext`, `Classical.choice` a `Quot.sound`. Kontrola používa to isté jadro Lean a dôveruje importovaným knižniciam. Nepotvrdzuje historické prvenstvo ani správnosť prekladu otázky z článku do formálneho jazyka.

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
* Ak overenie zlyhá, skontrolujte, či dočasný priečinok existuje a dá sa doň zapisovať. Overovač oznámi názov prekladaného modulu. Výpis prekladača potlačí, pretože chybové správy môžu obsahovať lokálne cesty. Podrobnosti získate lokálne príkazom `lake build LognormalSimplex`. Samotný úspešný preklad nezahŕňa opätovnú kontrolu jadrom z druhého kroku.
* Overovač používa vyhľadávacie cesty Leanu a dočasný priečinok. Neodosiela súbory. Pri sťahovaní závislostí sa nástroje pripájajú k externým serverom. Elan, Git, Lake aj prekladač môžu vo svojich správach uviesť lokálne cesty. Pred zdieľaním skontrolujte výpisy aj snímky obrazovky.

## Reprodukovateľnosť

Projekt používa [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) a [túto revíziu Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Pred premenovaním projektu sme otestovali inštaláciu zo zdrojového archívu ZIP v oddelenom profile s novou inštaláciou Leanu a prázdnou vyrovnávacou pamäťou závislostí. Po premenovaní balíka na `lognormal_simplex` a knižnice Leanu na `LognormalSimplex` sme obe jazykové verzie znova preložili zo zdrojov a zopakovali kontrolu jadrom s lokálne dostupnými závislosťami. Revízie závislostí zostali rovnaké.
