# Ako overiť dôkaz v Lean 4

[Lognormal Simplex](../README.md) · **Slovenčina** · [English](../eng/VERIFICATION.md)

[Úvod](README.md) · [Písomný dôkaz](PROOF.md) · [Znenia viet](LognormalSimplex.lean) · [Priamy dôkaz šiestej časti](#section6) · [Zdroje a kredity](REFERENCES.md)

## Ako zopakovať kontrolu

Naklonujte repozitár alebo rozbaľte archív ZIP. Kontrolu stačí spustiť v **jednom** vydaní. Nasledujúci postup pre slovenskú verziu sa začína v koreni repozitára.

* **Nástroje.** Nainštalujte [Elan](https://lean-lang.org/install/) a overte, že v termináli môžete spustiť `git`, `curl` a `tar`. Lake potrebuje Git aj pri použití archívu ZIP. Python ani virtuálne prostredie nepotrebujete.
* **Prvé spustenie.** Na stiahnutie Leanu a závislostí potrebujete internetové pripojenie a niekoľko gigabajtov voľného miesta.
* **Pracovný priečinok.** Spustite `cd sk`. Súbory [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) a [lake-manifest.json](lake-manifest.json) ponechajte bez zmeny. Určujú verziu Leanu 4.24.0 aj presné revízie závislostí.

### 1. Pripravte knižnicu Mathlib

Ak už máte v tomto vydaní skompilovanú príslušnú verziu Mathlib, prejdite na druhý krok. Inak spustite nasledujúci príkaz. Päť modulov a ich závislosti pokrývajú všetkých 21 priamych importov z Mathlib.

~~~sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.MeasureTheory.Measure.FiniteMeasureExt Mathlib.MeasureTheory.Measure.LevyProkhorovMetric Mathlib.MeasureTheory.Measure.Sub
~~~

Výber modulov opisuje [nápoveda nástroja cache pre túto verziu](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Cache/Main.lean). Všeobecný postup je v [návode komunity Lean](https://leanprover-community.github.io/install/project.html).

### 2. Overte dôkaz zo zdrojových súborov

V tom istom priečinku spustite nasledujúci príkaz. Overovač sám skompiluje projekt Lognormal Simplex.

~~~sh
lake env lean --run Verify.lean
~~~

[Verify.lean](Verify.lean) kontroluje zvolené jazykové vydanie v troch krokoch.

1. **Kontrola súborov.** V každom vydaní má byť 36 súborov Lean. Patrí sem 34 dôkazových modulov, súbor [ExpectedStatements.lean](ExpectedStatements.lean) a samotný overovač. Pred prekladom a znova pred ohlásením úspechu overovač skontroluje zoznam súborov aj vo všetkých podpriečinkoch. Vynechá len položky `.lake` a `.git` v koreni vydania. Pri chýbajúcom alebo nadbytočnom súbore `.lean` či symbolickom odkaze v kontrolovanom strome overenie zlyhá.
2. **Opätovná kontrola dôkazov.** Overovač postupne preloží dôkazové moduly a očakávané znenia viet s dvoma vláknami do nového dočasného priečinka. Skontroluje, odkiaľ sa každý modul načítal, a cez [`Lean.Environment.replay`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean) znova predloží deklarácie jadru Leanu. Odmietne nové axiómy, neúplné dôkazy a deklarácie označené `unsafe` alebo `partial`. Vo všetkých týchto deklaráciách povoľuje iba štandardné axiómy `propext`, `Classical.choice` a `Quot.sound`.
3. **Porovnanie znení viet.** Pri každej z 30 viet jadro skontroluje, či je jej typ definične rovný očakávanému výroku. Ak napríklad záver vety `nieJeSimplex` nahradíme výrokom `True`, kontrola zlyhá aj pri rovnakom mene a rovnakých axiómach. Osem záverov v tabuľke nižšie je zapísaných samostatne len pomocou Mathlib a miestnych definícií v súbore `ExpectedStatements.lean`. Ďalších 22 tvrdení využíva aj definície z dôkazových modulov.

Úspešný beh má návratový kód nula. Pri dodanej verzii sa po výpise axióm končí riadkami

~~~text
Počet typov viet overených podľa ExpectedStatements.lean je 30.
Jadro Lean overilo všetky deklarácie projektu (34 modulov).
Počet deklarácií je 640, z toho 497 viet vrátane pomocných.
Kontrola prešla bez nových axióm a bez nedokončených dôkazov.
~~~

Počty sa týkajú 34 dôkazových modulov vrátane deklarácií vytvorených prekladačom. Očakávané znenia viet sa kontrolujú osobitne. Overenie sa opiera o to isté jadro Leanu, importované knižnice, overovač a očakávané znenia viet. Zhodu formalizácie s otázkou v článku treba posúdiť aj matematicky. Overenie nepotvrdzuje historické prvenstvo.

## Čo presne Lean kontroluje

V súbore [LognormalSimplex.lean](LognormalSimplex.lean) je hlavný výrok rozpísaný bez projektových skratiek pre momenty, krajné body, merateľný priestor a reprezentáciu. Pri porovnávaní s [rovnicou (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) a [otázkou na s. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) sú podstatné tieto miesta.

* `ℝ≥0` zahŕňa nulu. Index `n : ℕ` zahŕňa nultý moment. Podmienka `Integrable` výslovne vyžaduje integrovateľnosť.
* `E` je v tomto súbore typ krajných bodov. V písomnom dôkaze sa označuje `ext K`. Predpis `borel E` berie borelovskú štruktúru podpriestoru pre slabú topológiu.
* `¬ ∀ ν ∈ S, ∃! ρ …` popiera požiadavku, aby **každá** miera mala **práve jednu** reprezentáciu. Dôkaz vety `lognormal_multiplicity` zabezpečuje existenciu reprezentácie každej miery a pomocou nej získa pre jednu mieru celý interval reprezentácií.

| Veta | Obsah a predpoklady |
|---|---|
| [`LognormalSimplex.nieJeSimplex`](LognormalSimplex.lean) | Záporná odpoveď pre každé reálne $c>1$. Rovnosť zmesí sa testuje na všetkých borelovských množinách. |
| [`LognormalSimplex.lognormal_multiplicity`](LognormalSimplex.lean) | Pre každé $c>1$ má niektorá miera vo $V_c$ aspoň kontinuum rôznych reprezentácií. Jediný predpoklad je $c>1$. |
| [`LognormalSimplex.hamburger`](LognormalSimplex.lean) | Šiesta časť pre pravdepodobnosti na $\mathbb R$ pri ľubovoľnej postupnosti momentov s aspoň jedným riešením. |
| [`LognormalSimplex.stieltjes`](LognormalSimplex.lean) | Šiesta časť pre pravdepodobnosti na $[0,\infty)$ s rovnakým predpokladom existencie riešenia. Hmotnosť v nule je prípustná. |
| [`AGK_family`](LognormalSimplex/WeakBorel.lean) | Žiadna rodina vo $V_c$ s merateľným vyhodnotením na každej borelovskej množine nedáva každému riešeniu práve jednu reprezentáciu. Platí to pre ľubovoľný merateľný priestor parametrov. |
| [`AGK_barycentre`](LognormalSimplex/Barycentre.lean) | Rovnaká záporná odpoveď pri testovaní ohraničenými spojitými reálnymi funkciami. |
| [`no_common_maximum`](LognormalSimplex/Dominance.lean) | Istá dvojica mier v momentovom kuželi nemá v tomto kuželi najväčšiu spoločnú dolnú hranicu. |
| [`AGK_continuum`](LognormalSimplex/Continuum.lean) | **Ak** každá miera má reprezentáciu, **potom** pre niektorú mieru existuje injekcia z $[0,1]$ do množiny jej reprezentácií. |

Obe vydania používajú rovnaké názvy. Posledné štyri názvy patria do menného priestoru `LognormalSimplex.Refinement.Three`. Predpoklad vety `AGK_continuum` dokazuje [`HalfLine.hasReprPos`](LognormalSimplex/HalfLine.lean) a využíva ho `lognormal_multiplicity`. [Konkrétny príklad s rovnakými váhami v § 5](PROOF.md#example) má písomný dôkaz. Veta o počte reprezentácií v Leane je existenčná.

V oboch vetách zo šiestej časti predpoklad `S.Nonempty` znamená, že momentová úloha má aspoň jedno riešenie. Existenciu reprezentujúcej pravdepodobnosti na krajných bodoch **dokazujeme pre každé riešenie**. Každé riešenie má práve jednu takú reprezentáciu práve vtedy, keď existuje jediné riešenie. Ak sú dve rôzne riešenia, injektívna rodina indexovaná intervalom $[0,1]$ reprezentuje jedno a to isté riešenie.

## Súvis medzi textom a kódom

| Krok v dôkaze | Zdrojové súbory |
|---|---|
| Tabuľka so štyrmi políčkami a vnútorné usporiadanie | [Refinement](LognormalSimplex/Refinement.lean), [ConeOrder](LognormalSimplex/ConeOrder.lean), [MomentCone](LognormalSimplex/MomentCone.lean) |
| Merateľné zmesi a prechod z pravdepodobností na konečné miery | [Representation](LognormalSimplex/Representation.lean), [WeakBorel](LognormalSimplex/WeakBorel.lean) |
| Dve lineárne rovnice, zrušenie zmien momentov a spor v jednom políčku | [Triple](LognormalSimplex/Triple.lean), najmä `coefficients`, `annihilates`, `two_tests` a `bad_cell` |
| Polohy bodov, váhy, posun indexu a prechod od $c$ k šiestej odmocnine | [Atoms](LognormalSimplex/Atoms.lean), [Parameters](LognormalSimplex/Parameters.lean) |
| Konvergencia radov, momentové rovnice a prenos na skutočné miery | [Bilateral](LognormalSimplex/Bilateral.lean), [AtomicCone](LognormalSimplex/AtomicCone.lean), [ZBridge](LognormalSimplex/ZBridge.lean), [GridMeasure](LognormalSimplex/GridMeasure.lean) |

Písomná lema 3 pracuje s normalizovanými mierami a všeobecným $z$. Lean používa priamo mriežkové váhy pred delením ich súčtom a $z=-1$. Preto v prvej rovnici pre koeficienty vystupujú aj hmotnosti jednotlivých mriežok. Rovnosť predpísaného momentu $\sqrt{c^{n^2}}$ s reálnou mocninou $c^{n^2/2}$ dokazuje `AGK58_eq`.

<a id="section6"></a>

## Ako Lean dokazuje šiestu časť

[Písomný dôkaz](PROOF.md#general) používa tri N-extrémne riešenia. Formálny dôkaz dospieva k tomu istému záveru tak, že zostrojí tri miery a ich príspevky oddelí postupnosťou spojitých testovacích funkcií. Nepotrebuje pritom vetu o parametrizácii. Pozri aj [súvisiace staršie výsledky](REFERENCES.md#prior6).

**1. Existencia reprezentácií.** Nech $L$ priraďuje polynómu jeho integrál spoločný pre všetky riešenia. Moduly [Positive](LognormalSimplex/Positive.lean) a [MomentSpace](LognormalSimplex/MomentSpace.lean) ukazujú, že limitné hodnoty integrálov ohraničených spojitých funkcií možno realizovať pravdepodobnostnou mierou, ktorá zachová všetky predpísané momenty. Tým získame kompaktnosť v slabej topológii. [MaximalLaw](LognormalSimplex/MaximalLaw.lean) vyberie reprezentujúcu mieru maximálnu vzhľadom na integrály spojitých konvexných funkcií. Druhé mocniny funkcií zo spočítateľnej oddeľujúcej rodiny odhalia netriviálne rozklady. Z maximality vyplýva, že množina bodov s prírastkom aspoň o dané kladné číslo má mieru nula. [Mixing](LognormalSimplex/Mixing.lean) potom dáva pravdepodobnosť na krajných bodoch. [MomentRefinement](LognormalSimplex/MomentRefinement.lean) dokazuje, že jednoznačnosť pre každé riešenie by si vynútila spoločné zjemnenie z § 2.

**2. Konštrukcia troch riešení.** Ak je riešenie jediné, je jediným krajným bodom a má jedinú reprezentáciu. V krokoch 2 až 4 predpokladáme, že existujú aspoň dve rôzne riešenia.

Označme $Y=x-t$. Pre dva rôzne parametre $b,c$ a ich stred $m$ zostrojíme na danej oblasti konečné kladné miery $`\nu_i`$ spĺňajúce rovnosti

```math
\int Y\,d\nu_i=i,\qquad
\int Y^2p\,d\nu_i=L(p),\qquad i\in\{b,c,m\}.
```

Tu $p$ prebieha všetky reálne polynómy. Na polpriamke nájde [Resolvent](LognormalSimplex/Resolvent.lean) také $t\le -1$, že dve riešenia majú rôzne integrály funkcie $1/Y$. Na reálnej osi využíva [Evaluation](LognormalSimplex/Evaluation.lean) oddelenie komplexnými rezolventami a zrkadlenie koreňov polynómov na ohraničenie bodových vyhodnotení na intervale. Voľbou bodu bez atómu v tomto intervale dostaneme horný odhad $L(p^2)$ konštantným násobkom $L((Yp)^2)$. [Extension](LognormalSimplex/Extension.lean) pomocou týchto odhadov dokazuje prípustnosť oboch parametrov. [Quadratic](LognormalSimplex/Quadratic.lean) odvodzuje existenciu miery z nezápornosti funkcionálu na druhých mocninách a na polpriamke aj na výrazoch $xp^2$.

**3. Minimalizácia hmotnosti.** [Saturation](LognormalSimplex/Saturation.lean) zvolí najmenšiu možnú hmotnosť $`a_i`$ každej miery $`\nu_i`$. Delením polynómu $p$ výrazom $Y$ vidno, že pri pevnom $i$ podmienky určujú integrál výrazu $Yp$. Druhá z nasledujúcich rovností dáva pravdepodobnostné riešenie.

```math
a_i=\sup_p\left(2\int Yp\,d\nu_i-L(p^2)\right),
\qquad d\mu_i=Y^2\,d\nu_i.
```

Rozdiel medzi supremom a hodnotou pre daný polynóm je integrál $(Yp-1)^2$ vzhľadom na $`\nu_i`$. Moduly [InverseLaws](LognormalSimplex/InverseLaws.lean) a [Approximation](LognormalSimplex/Approximation.lean) dávajú postupnosti polynómov $`p_n,q_n`$, ktorými sa blížime k supremu pre $b,c$. Ich priemery robia to isté pre $m$. Položme $`Q_n=p_n-q_n`$ a $`H_n=YQ_n`$. Potom $`L(Q_n)`$ konverguje k $b-c$, $`L(H_n)`$ k nule a $`L(Q_n^2)`$ ostáva ohraničené.

**Porovnanie s klasickou konštrukciou.** V premennej $Y$ sme na začiatok danej postupnosti pridali nultý moment $`a_i`$ a prvý moment $i$. Integrál tej istej druhej mocniny dáva dolnú hranicu hmotnosti pre každé rozšírenie na celej reálnej osi. Naša konštrukcia ju dosahuje aj pre parametre zvolené na polpriamke.

Posunutá Hamburgerova úloha je v oboch prípadoch neurčitá, lebo dve rôzne pôvodné riešenia ostanú rôzne aj po posune. Nech $`P_j`$ sú ortonormálne polynómy pre predpísané momenty v premennej $Y$. Rozviňme $p$ v tejto báze. Po doplnení na štvorec pri každom koeficiente a prechode k supremu cez všetky stupne dostaneme

```math
r_{ij}=\int Y P_j(Y)\,d\nu_i
=iP_j(0)+L\left(\frac{P_j(Y)-P_j(0)}{Y}\right),\qquad
a_i=\sum_{j\ge0}r_{ij}^2.
```

Podiel je polynóm. Pri $`c_{-1}=i`$ sa súčet rovná dolnej hranici v [Dyachenkovom preprinte, lema 12, vzťah (5)](https://arxiv.org/pdf/1712.00650v1#page=5). Z prípadu rovnosti pre posunutú Hamburgerovu úlohu vyplýva, že po spätnom posune sú získané $`\mu_i`$ N-extrémne riešenia. Táto [súvislosť so staršími výsledkami](REFERENCES.md#prior6) je samostatným pozorovaním. Lean tu N-extrémnosť nepredpokladá ani nedokazuje.

**4. Spor medzi limitami.** Šírku zvolíme ešte pred prechodom k limite. Odhad druhých momentov rozdielov dáva jednu voľbu platnú pre všetky indexy.

```math
a_m+L(Q_n^2)\le R=a_m+4(2+a_b+a_c),\qquad
\varepsilon=\frac{|b-c|}{2R},\qquad
w=\frac{Y}{Y^2+\varepsilon^2}.
```

Z odhadu $`|\int w\,d\mu_i-i|\le\varepsilon a_i`$ vyplýva, že $w$ má vzhľadom na $`\mu_b`$ a $`\mu_c`$ rôzne stredné hodnoty. V module [Rational](LognormalSimplex/Rational.lean) hľadáme dva reálne koeficienty $A,d$ v nasledujúcej rodine funkcií.

```math
v=\frac{1}{Y^2+\varepsilon^2},\qquad
w_m=w,\quad w_b=A w+d v,\quad w_c=-(1+A)w-d v.
```

Pri násobkoch menovateľa sa príspevky vyrušia, lebo všetky tri miery majú rovnaké polynomiálne momenty. Ostáva zosúladiť konštantný a lineárny člen ako pri [Rieszovom delení](REFERENCES.md#balance).

Označme $u$ rozdiel stredných hodnôt funkcie $w$ vzhľadom na $`\mu_b`$ a $`\mu_c`$. Zodpovedajúci rozdiel pre $v$ označme $z$. Sústava dvoch rovníc pre $A,d$ má determinant $`u^2+\varepsilon^2 z^2>0`$, keďže $u\ne 0$. V tejto rodine sú preto koeficienty jednoznačné. Dôkazu v Leane stačí ich existencia, ktorú zaručuje lema `solve_two`. Výsledné zmeny sa vyrušia v integráli každého polynómu.

Nech $K$ je spoločná horná hranica ich absolútnych hodnôt. Vytvorme dve nezáporné miery a porovnajme ich súčet s pôvodným rozkladom.

```math
u_{\pm}=\sum_{i\in\{m,b,c\}}(K\pm w_i)\mu_i,
\qquad u_{+}+u_{-}=2K\mu_m+2K(\mu_b+\mu_c).
```

[Separation](LognormalSimplex/Separation.lean) zostrojí testovacie funkcie, ktoré sa blížia k $`H_n`$ v norme $`L^1(\mu_m)`$ a k nule v norme $`L^1(\mu_b+\mu_c)`$. Pri spoločnom zjemnení by časť miery $`u_+`$ ohraničená mierou $`2K\mu_m`$ mala momenty úmerné $L$. Testovaním tejto časti oddelíme príspevok strednej miery. Integrál $`wH_n`$ vzhľadom na $`\mu_m`$ by musel konvergovať k nule, ako ukazuje [Perturbation](LognormalSimplex/Perturbation.lean). V module [General](LognormalSimplex/General.lean) však dostávame odhad

```math
\left|L(Q_n)-\int wH_n\,d\mu_m\right|
\le \varepsilon\left(a_m+L(Q_n^2)\right).
```

Pravá strana je nanajvýš $|b-c|/2$ pre každé $n$, kým ľavá strana konverguje k $|b-c|>0$. Z tohto sporu vyplýva existencia riešenia s dvoma rôznymi reprezentáciami. Úsečka medzi nimi dáva injekciu z $[0,1]$.

**5. Kontrola priestorov.** [HalfLine](LognormalSimplex/HalfLine.lean) prenáša výsledok z mier na osi sústredených na $[0,\infty)$ na miery priamo na polpriamke. [Geometry](LognormalSimplex/Geometry.lean) overuje vnorenie s konvexným obrazom pomocou integrálov ohraničených spojitých funkcií aj rovnocennosť oboch opisov zmesi. [Formálne znenia viet](LognormalSimplex.lean) používajú charakterizáciu Choquetovho simplexu jednoznačnosťou reprezentácie z § 1.

## Riešenie problémov a súkromie

* Ak sťahovanie zlyhá, skontrolujte pripojenie a miesto na disku. V tom istom priečinku zopakujte prvý krok. Príkazom `lake --version` overte, že Lake používa Lean 4.24.0.
* Ak sa zoznam súborov nezhoduje, skontrolujte chýbajúce súbory a nadbytočné súbory `.lean` vrátane záložných kópií. Pri nezhode typov porovnajte označenú vetu s príslušným výrokom v súbore [ExpectedStatements.lean](ExpectedStatements.lean).
* Ak overenie zlyhá, skontrolujte, či dočasný priečinok existuje a dá sa doň zapisovať. Overovač oznámi názov prekladaného modulu. Výpis prekladača potlačí, pretože chybové správy môžu obsahovať lokálne cesty. Podrobnosti získate lokálne príkazmi `lake build LognormalSimplex` a potom `lake env lean ExpectedStatements.lean`. Samotný úspešný preklad nezahŕňa opätovnú kontrolu jadrom z druhého kroku.
* Overovač používa vyhľadávacie cesty Leanu a dočasný priečinok. Neodosiela súbory. Pri sťahovaní závislostí sa nástroje pripájajú k externým serverom. Elan, Git, Lake aj prekladač môžu vo svojich správach uviesť lokálne cesty. Pred zdieľaním skontrolujte výpisy aj snímky obrazovky.

## Reprodukovateľnosť

Projekt používa [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) a [túto revíziu Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Obe vydania sme otestovali s novou inštaláciou Leanu v oddelenom profile. Revízie všetkých deviatich závislostí sa zhodovali s dodanými manifestmi.

Dve skúšky zlyhania si môžete zopakovať na samostatných kópiách vydania. V jednej pridajte vedľa overovača prázdny súbor `Extra.lean`. V druhej nahraďte záver a dôkaz vety `nieJeSimplex` zápisom `True := (And.intro True.intro (AGK_original c hc)).left`. Parametre vety a očakávané znenie ponechajte bez zmeny. V oboch kópiách spustite druhý krok. Prvý pokus sa má skončiť pred prekladom, druhý má ohlásiť nezhodu typu vety `LognormalSimplex.nieJeSimplex`. Oba majú vrátiť kód 1.

Na kontrolu rozsahu šiestej časti použite tretiu kópiu. Iba vo vete `theorem stieltjes` zmeňte `S.Nonempty →` na `S.Nonempty → S.Subsingleton →` a `intro S E R J hn` na `intro S E R J hn _`. Súbor `ExpectedStatements.lean` ponechajte bez zmeny. Dôkaz sa stále preloží, ale už nepokrýva prípad viacerých riešení. Overovač má odmietnuť typ vety `LognormalSimplex.stieltjes`.
