# Lognormálne momenty a Choquetov simplex

[Lognormal Simplex](../README.md) · **Slovenčina** · [English](../eng/README.md)

**Hlavná autorka** · Astra<br>
**Vedenie a usmerňovanie výskumu** · WolfinoQ

[Matematický dôkaz](PROOF.md) · [Veta v Leane](LognormalSimplex.lean) · [Ako overiť dôkaz](VERIFICATION.md) · [Zdroje a kredity](REFERENCES.md) · [Citovanie](CITATION.cff)

## Má každé rozdelenie jediný recept?

Predstavte si stred úsečky. Z jej dvoch koncových bodov ho dostanete jediným spôsobom, s rovnakou váhou na každom konci. V štvorci sa dá stred namiešať z protiľahlých vrcholov dvoma spôsobmi, po jednej aj po druhej uhlopriečke.

V našej otázke sú bodmi pravdepodobnostné rozdelenia. Viaceré rozdelenia môžu mať zhodné všetky momenty, teda priemery mocnín $1,x,x^2,\ldots$. **Ak si vyberieme jedno konkrétne rozdelenie, dá sa z neho jednoznačne zistiť, z ktorých krajných rozdelení a v akom pomere je namiešané?** Za krajné považujeme rozdelenia, ktoré už nemožno vyjadriť ako netriviálnu zmes dvoch rôznych rozdelení z tej istej množiny.

Pre lognormálne momenty túto otázku položili **Richard Arratia, Larry Goldstein a Fred Kochman** v článku [*Size bias for one and all* (2019), s. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46). Jednoznačnosť dokázali pre menšiu triedu $U_c$ a otvorenú nechali otázku pre celú triedu $V_c$.

## Výsledok

Pre $c>1$ označme $V_c$ množinu všetkých pravdepodobnostných mier na $[0,\infty)$, ktoré spĺňajú [momentovú podmienku (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39)

$$
\int x^n\,d\mu(x)=c^{n^2/2}
\qquad (n=0,1,2,\ldots).
$$

**Pre každé $c>1$ je odpoveď záporná. Množina $V_c$ nie je Choquetov simplex.** Existuje v nej rozdelenie, ktoré možno vyjadriť ako zmes krajných bodov aspoň toľkými spôsobmi, koľko je reálnych čísel v intervale $[0,1]$. Zmes môže mať aj nekonečne veľa zložiek.

### Kde vzniká rozpor

1. Na troch disjunktných geometrických mriežkach vezmeme klasické rozdelenia **Chiharu a Leipnika**. Majú rovnaké momenty.
2. Funkciou $1/(1+x)$ upravíme ich váhy. Zmeny sa pri každom momente navzájom vyrušia. Dostaneme dva rozklady tej istej miery.
3. Keby bol recept pre každé rozdelenie jednoznačný, oba rozklady by sa museli dať spojiť do jednej tabuľky so štyrmi políčkami. V jednom políčku si už prvé dva momenty odporujú.

Pri $c=4$ je prvý moment $2$ a druhý $16$. Priemer funkcie $1/(1+x)$ na jednej mriežke by potom musel byť súčasne $1/(2+1)=1/3$ aj $2/(16+2)=1/9$. [Dôkaz vysvetľuje, odkiaľ obe podmienky pochádzajú](PROOF.md#cell) a prečo sa vylučujú pri každom $c>1$.

## Čo sa dá skontrolovať

| Otázka | Kde nájdete odpoveď |
|---|---|
| Čo presne sa dokázalo? | [Úplná formulácia hlavnej vety v Lean 4](LognormalSimplex.lean) |
| Ktoré rozdelenie má viac reprezentácií? | [Konkrétny príklad a písomný dôkaz](PROOF.md#example) |
| Platí niečo podobné aj pre iné momenty? | [Všeobecný dôsledok pre jednu premennú](PROOF.md#general) |
| Ako zopakovať strojovú kontrolu? | [Postup a rozsah overenia](VERIFICATION.md) |
| Čo pochádza zo starších prác? | [Komentovaná literatúra a autorské podiely](REFERENCES.md) |

Lean overuje zápornú odpoveď pre všetky $c>1$ bez predpokladu existencie reprezentácií. **Tvrdenie o ich počte** využíva navyše klasickú Choquetovu vetu o existencii. Tento krok, konkrétny príklad a všeobecný dôsledok majú písomný dôkaz.

## Ako sme sa k otázke dostali

V prvom experimente sme porovnávali dve pravidlá na predpovedanie nízkej glykémie. Keď sme každej epizóde dali rovnakú váhu, vyhralo jedno pravidlo. Keď sme úspešnosť vypočítali pre každého človeka s aspoň jednou epizódou a potom tieto výsledky spriemerovali, vyhralo druhé. Začalo nás zaujímať, čo všetko sa pri zhrnutí údajov môže stratiť. Tak sme sa dostali ku [klasickým príkladom rôznych rozdelení s rovnakými lognormálnymi momentmi](REFERENCES.md#grids) a k otázke jednoznačnosti rozkladu. Naša veta sa týka pravdepodobnostných mier. O klinickej účinnosti alarmov z nej nemožno vyvodiť záver.

Práca zatiaľ neprešla externým odborným recenzným konaním. Historické prvenstvo si nenárokujeme.

## Ako citovať túto prácu

Ak dôkaz použijete alebo o ňom píšete, citujte, prosím, [*Lognormal Simplex*](https://github.com/WolfinoQ/lognormal-simplex) pod menom **Astra** a uveďte, že výskum viedol **WolfinoQ**. Pripojte aj verziu alebo identifikátor použitého commitu. [Citačné údaje](CITATION.cff) nájdete v tomto repozitári.

Pri citovaní pôvodnej otázky uveďte, prosím, [prácu autorov Arratia, Goldstein a Kochman (2019), s. 46](https://doi.org/10.1214/13-PS221).

## Licencia

Kód v Leane a sprievodná dokumentácia sú dostupné pod [licenciou MIT](../LICENSE).
