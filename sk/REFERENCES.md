# Zdroje, autorstvo a pôvod výsledku

[Lognormal Simplex](../README.md) · **Slovenčina** · [English](../eng/REFERENCES.md)

[Úvod](README.md) · [Dôkaz](PROOF.md) · [Overenie](VERIFICATION.md) · [Citačné údaje](CITATION.cff)

## Ako citovať Lognormal Simplex

> WolfinoQ. [*Lognormal Simplex*](https://github.com/WolfinoQ/lognormal-simplex). GitHub.

Pôvodnú otázku položili [Arratia, Goldstein a Kochman (2019), s. 46](https://doi.org/10.1214/13-PS221).

| Príspevok | Kredit |
|---|---|
| Hlavná autorka | **Astra** vypracovala matematický argument, pripravila jeho zápis v Leane, vyhľadávala literatúru, vykonávala kontroly a spracovala text. |
| Vedenie a usmerňovanie výskumu | **WolfinoQ** určoval smer práce, výber úloh a požiadavky na dôkazy, overovanie a rozsah zverejnených výsledkov. |
| Inšpirácia pre usporiadanie | **[Cinna Davis](https://itsdavis.com/)** a **OpenAI Codex** sú kurátormi zbierky [*Solved conjectures in combinatorics and number theory*](https://github.com/1337isnot1337/solved-conjectures). [Spracovanie Erdősovho problému č. 176](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-176-proportional) nás inšpirovalo pri členení práce na otázku, vysvetlenie, dôkaz, zdroje a postup overenia. |

Pri výskume aj internej kontrole sme využili AI. Uvedené kredity opisujú rozdelenie práce a neznamenajú schválenie výsledku tvorcami nástrojov. Práca zatiaľ neprešla externou odbornou recenziou.

## Čo prináša táto práca?

[§ 3 dôkazu](PROOF.md#lemma3) kombinuje tri riešenia sústredené na disjunktných množinách s funkciou $1/(x-z)$. Dve rovnice stačia na to, aby sa zmeny vyrušili vo všetkých momentoch. Pri pokuse o spoločné zjemnenie však jedno konkrétne políčko zlyhá už pri prvých dvoch momentoch. Tak dostávame zápornú odpoveď pre celú triedu $V_c$ a silnejšie tvrdenie pre každú merateľnú parametrizáciu. V § 5 a 6 je písomný dôkaz ďalších dôsledkov.

V preverených prácach sme k 1. januáru 2027 nenašli skoršiu explicitnú odpoveď pre celé $V_c$ ani všeobecnú vetu, ktorá by ju po dosadení priamo dávala. **Tento záver rešerše nedokazuje historické prvenstvo.** Pri porovnávaní treba rozlišovať tri otázky. Môžu mať dve rôzne miery rovnaké momenty? Je konkrétna miera krajným bodom? Má jedna a tá istá miera viac reprezentácií na krajných bodoch? Hlavná veta vylučuje univerzálnu jednoznačnosť. Existenciu viacerých reprezentácií odvodzujeme v § 5.

<a id="agk"></a>

## Pôvod otázky a použité číslovanie

**Richard Arratia, Larry Goldstein a Fred Kochman** (2019). [*Size bias for one and all*](https://doi.org/10.1214/13-PS221). *Probability Surveys* **16**, 1–61. Používame číslovanie z časopiseckého vydania.

| Miesto v článku | Čo preberáme |
|---|---|
| [§ 9, s. 39, (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) | Celá množina $V_c$ s momentmi $c^{n^2/2}$ na nezápornej polpriamke. |
| [S. 41, (65)–(66)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=41) a [s. 44–46, veta 9.4](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=44) | Podmienka $\mathbb E X=\sqrt c$ a $`X^{\ast}\overset{d}{=}cX`$, kde $`X^{\ast}`$ má rozdelenie vážené veľkosťou. Jednoznačnosť sa týka tejto menšej triedy $U_c$. |
| [S. 42, (72) a veta 9.1](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=42) | Diskrétne rozdelenia Chiharu a Leipnika. V § 4 nášho dôkazu je parameter ich mriežky $b=r^i$ a $c=r^6$. |
| [S. 46, (78) a posledný odsek pred § 10](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) | Bergov príklad a výslovná otázka, či je aj $V_c$ Choquetovým simplexom. |

**História formulácie.** V [prvom preprinte z roku 2013, s. 28, domnienka 7.6](https://arxiv.org/pdf/1308.2729v1.pdf#page=28) autori spojili vlastnosť simplexu s návrhom zoznamu krajných bodov. V [druhej verzii z roku 2015, s. 30–31](https://arxiv.org/pdf/1308.2729v2.pdf#page=30) už samotnú otázku o simplexe výslovne ponechávajú otvorenú a ďakujú Christianovi Bergovi za opravy. Dátumy a autorov verzií uvádza [záznam arXiv](https://arxiv.org/abs/1308.2729). V projekte Lognormal Simplex nedávame úplnú klasifikáciu krajných bodov.

<a id="grids"></a>

## Staršie výsledky o lognormálnych momentoch

* **T. S. Chihara** (1970). [*A Characterization and a Class of Distribution Functions for the Stieltjes-Wigert Polynomials*](https://doi.org/10.4153/CMB-1970-098-7). *Canadian Mathematical Bulletin* **13** (4), 529–532. [Záznam vydavateľa](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/characterization-and-a-class-of-distribution-functions-for-the-stieltjeswigert-polynomials/D6A3A3E8C6481F6F5C712063E0322134).
* **R. Leipnik**. [*The Lognormal Distribution and Strong Non-Uniqueness of the Moment Problem*](https://doi.org/10.1137/1126095). Pôvodné vydanie v *Teoriya Veroyatnostei i ee Primeneniya* **26** (4), 863–865 (1981). Anglické vydanie v *Theory of Probability and Its Applications* **26** (4), 850–852 (1982). [Spoločný bibliografický záznam](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=3519&wshow=paper). Priradenie mriežkovej konštrukcie obom autorom vychádza z § 9 a vety 9.1 Arratiu, Goldsteina a Kochmana. Uvedené roky označujú vydania článkov.
* **Anthony G. Pakes** (1996). [*Length Biasing and Laws Equivalent to the Log-Normal*](https://doi.org/10.1006/jmaa.1996.0056). *Journal of Mathematical Analysis and Applications* **197** (3), 825–854, [§ 3](https://www.sciencedirect.com/science/article/pii/S0022247X96900566/pdf#page=9). Po dosadení $Y=X/\sqrt c$ do (65) dostaneme rovnicu $`Y^{\ast}/c\overset{d}{=}Y`$ so strednou hodnotou jedna. Tento výsledok sa týka podmienky navyše, ktorá v definícii $V_c$ chýba.
* **Christian Berg** (1998). [*On some indeterminate moment problems for measures on a geometric progression*](https://doi.org/10.1016/S0377-0427%2898%2900146-0). *Journal of Computational and Applied Mathematics* **99** (1–2), 67–75. V [časopiseckej verzii (PDF)](https://www.sciencedirect.com/science/article/pii/S0377042798001460/pdf) **vzorec (2.7) a tvrdenie 2.1 (s. 69)** ukazujú, že výnimočné mriežkové rozdelenie je stredom úsečky medzi dvoma rôznymi riešeniami. Tento rozklad sám osebe nedokazuje dve reprezentácie na krajných bodoch. **Tvrdenie 2.2 (s. 70)** sa týka silnej Stieltjesovej momentovej úlohy, ktorá predpisuje aj momenty záporných celočíselných rádov. V [autorskej verzii zo 4. júna 1998, DVI](https://web.archive.org/web/20260721081017id_/https://web.math.ku.dk/~berg/manus/geometri.dvi) je vzorec (2.7) na s. 3 a obe tvrdenia na s. 4.
* **Jacob Stordal Christiansen** (2003). [*The moment problem associated with the Stieltjes–Wigert polynomials*](https://doi.org/10.1016/S0022-247X%2802%2900534-6). *Journal of Mathematical Analysis and Applications* **277** (1), 218–245. Na [s. 226, rovnica (2.9), v kópii článku zahrnutej do dizertácie](https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd04jsc.pdf#page=97) výslovne pripisuje príslušnú rodinu mier Bergovi a vysvetľuje ju pomocou Jacobiho identity o trojitom súčine.
* **Jacob S. Christiansen a Erik Koelink** (2006). [*Self-adjoint difference operators and classical solutions to the Stieltjes–Wigert moment problem*](https://doi.org/10.1016/j.jat.2005.11.010). *Journal of Approximation Theory* **140** (1), 1–26. [Veta 3.5 a poznámka 3.7, s. 12–13 preprintu](https://arxiv.org/pdf/math/0504456#page=12) dávajú perturbácie hmotností na mriežke pri jednostranných momentových podmienkach. V ich značení stačí pre dané $t>0$ zvoliť celé $r$ tak, aby $t<q^r$, kde $0<q<1$. V § 3 nášho dôkazu spájame tri riešenia a skúmame ich spoločné zjemnenie.

### Ako porovnať Bergov príklad s rovnicou (78)

V Bergovom označení položme $q=c^{-1/2}$ a $a=q$. Pre parameter $b=\sqrt c$ z článku Arratiu, Goldsteina a Kochmana stačí zmeniť index na $j=-k-1.$ Získame

$$
q^{2k+1}=bc^j,\qquad
q^{k^2+k}=b^{-j}c^{-j^2/2},\qquad
1+s(-1)^k=1-s(-1)^j.
$$

Bodom aj váham teda zodpovedajú tie isté hodnoty, iba znamienka na koncoch úsečky sa vymenia. Bergov rozklad so stredom na jednej mriežke je presne príkladom v (78). Na otázku o jednoznačnosti rozkladu na krajných bodoch treba ešte ďalší argument.

## Klasické výsledky použité v dôkaze

<a id="choquet"></a>

### Simplex a existencia reprezentácie

**Gustave Choquet a Paul-André Meyer** (1963). [*Existence et unicité des représentations intégrales dans les convexes compacts quelconques*](https://doi.org/10.5802/aif.135). *Annales de l’Institut Fourier* **13** (1), 139–154. [Definícia pred vetou 11 a veta 11, s. 145–146](https://www.numdam.org/item/10.5802/aif.135.pdf#page=8) spájajú zväzové usporiadanie kužeľa s jednoznačnosťou maximálnej reprezentujúcej miery. [Dôsledok 14, s. 149](https://www.numdam.org/item/10.5802/aif.135.pdf#page=12) pre kompaktnú metrizovateľnú konvexnú množinu zaručuje existenciu a charakterizuje maximálne miery pomocou krajných bodov. Tento krok používame v § 5.

<a id="ww"></a>

### Reprezentácie v momentových úlohách

**Heinrich von Weizsäcker a Gerhard Winkler** (1979). [*Integral Representation in the Set of Solutions of a Generalized Moment Problem*](https://doi.org/10.1007/BF01352023). *Mathematische Annalen* **246** (1), 23–32. [Rovnica (1) na s. 23 a dôsledok 3 s poznámkou 2 na s. 24](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0246/LOG_0012.pdf#page=2) poskytujú ďalšiu cestu k existencii. Na štandardnom borelovskom priestore stačí pre spočítateľnú rodinu funkcií zvoliť monómy $x^n$ a pre prípustné intervaly jednoprvkové množiny $`\{m_n\}`$. Veta 2 na s. 27 opisuje vzťah medzi jednoznačnosťou a simplexom za podmienok uvedených v článku.

Autori používajú $\sigma$-algebru generovanú hodnotami $\nu(B)$. Na našich priestoroch sa zhoduje s borelovskou $\sigma$-algebrou slabej topológie. Jedna inklúzia plynie z merateľnosti v § 4. Pre druhú stačí, že integrály ohraničených spojitých funkcií sú merateľné vzhľadom na hodnoty $\nu(B)$ a generujú slabú topológiu. Tá má spočítateľnú bázu, takže každú otvorenú množinu stačí vyjadriť spočítateľným zjednotením základných otvorených množín. To platí aj po zúžení na krajné body.

<a id="weak-topology"></a>

### Slabá konvergencia a kompaktnosť

**Patrick Billingsley** (1999). [*Convergence of Probability Measures*, 2. vydanie](https://doi.org/10.1002/9780470316962). Wiley. V § 4 dôkazu používame vetu 2.1 o slabej konvergencii a otvorených množinách. V § 5 využívame vetu 5.1 o relatívnej kompaktnosti tesných rodín a metrizovateľnosť slabej topológie na priestore pravdepodobností nad poľským priestorom (§ 6).

Pri odvodení zjemnenia v § 2 používame štandardnú Radonovu–Nikodýmovu vetu pre konečné miery. Formálny dôkaz v [Representation.lean](LognormalSimplex/Representation.lean) využíva priamo infimum mier z knižnice Mathlib.

<a id="nevanlinna"></a>

### N-extrémne riešenia vo všeobecnom dôsledku

* **Christian Berg a Ryszard Szwarc** (2026). [*Indeterminate Jacobi operators II*](https://doi.org/10.1007/s43036-026-00537-2). *Advances in Operator Theory* **11**, článok 63. [Tvrdenie 2.2 (i)–(ii)](https://link.springer.com/article/10.1007/s43036-026-00537-2) zhŕňa klasické výsledky o nulách celých funkcií a o disjunktnosti nosičov rôznych N-extrémnych riešení. [Preprint](https://arxiv.org/abs/2510.04690).
* **Christian Berg** (2026). [*Indeterminate Stieltjes moment problems revisited*](https://doi.org/10.1007/s40065-025-00554-8). *Arabian Journal of Mathematics* **15**, 561–571. [§ 3, tvrdenie 3.1, rovnica (29) a prípad (iv)](https://link.springer.com/article/10.1007/s40065-025-00554-8) umožňujú vybrať tri N-extrémne riešenia na kladnej polpriamke. Rok je rokom zväzku časopisu. [Preprint](https://arxiv.org/abs/2407.08511).

Tieto výsledky používa písomný dôkaz v § 6. [Dôkaz v Leane](VERIFICATION.md#section6) postupuje inou cestou. Pre lognormálny prípad v § 4 sa všetky tri miery a ich momenty počítajú priamo.

## Formálne overenie a softvér

* **Leonardo de Moura a Sebastian Ullrich** (2021). [*The Lean 4 Theorem Prover and Programming Language*](https://doi.org/10.1007/978-3-030-79876-5_37). *Automated Deduction – CADE 28*, LNCS **12699**, 625–635. Použitá verzia je [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0).
* **The mathlib Community** (2020). [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824). *CPP 2020*. Podľa [odporúčania komunity](https://github.com/leanprover-community/mathlib4/blob/master/CITATION.md) citujeme prácu o knižnici. Použitý kód je [Mathlib pre Lean 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Ďalšie závislosti a presné revízie uvádza [manifest](lake-manifest.json).
* V priamom dôkaze § 6 využívame najmä tri výsledky z Mathlib. **Yury Kudryashov a Frédéric Dupuis** formalizovali [vetu M. Riesza o rozšírení](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Convex/Cone/Extension.lean). **Yoh Tanimoto a Oliver Butterley** formalizovali [Rieszovu–Markovovu–Kakutaniho vetu pre reálne lineárne funkcionály](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean). **Jakob Stiefel** formalizoval [kritérium jednoznačnosti konečných mier](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/FiniteMeasureExt.lean), ktoré používame na oddelenie riešení.
* **Kim Morrison** (2023). [Modul `Lean.Replay`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean). [Náš kontrolný program](Verify.lean) volá funkciu `Lean.Environment.replay` z tohto modulu na opätovné overenie deklarácií jadrom Lean.
