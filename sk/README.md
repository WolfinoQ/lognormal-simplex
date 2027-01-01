# Lognormálne momenty a Choquetov simplex

[Lognormal Simplex](../README.md) · **Slovenčina** · [English](../eng/README.md)

**Hlavná autorka** · Astra<br>
**Vedenie a usmerňovanie výskumu** · WolfinoQ

[Matematický dôkaz](PROOF.md) · [Vety v Leane](LognormalSimplex.lean) · [Ako overiť dôkaz](VERIFICATION.md) · [Zdroje a kredity](REFERENCES.md) · [Citovanie](CITATION.cff)

## Má každé rozdelenie jediný recept?

Stred úsečky má jediný recept. Každému koncovému bodu musíme dať polovičnú váhu. Stred štvorca má viac receptov. Stačí spriemerovať dva protiľahlé vrcholy na jednej alebo na druhej uhlopriečke.

V našej úlohe sú bodmi pravdepodobnostné rozdelenia. Dve rôzne rozdelenia sa môžu zhodovať vo všetkých momentoch, teda v priemeroch mocnín $1,x,x^2,\ldots$. Rozdelenie je *krajné*, ak ho nemožno vyjadriť ako netriviálnu zmes dvoch rôznych rozdelení z tej istej množiny.

**Ak poznáme jedno konkrétne rozdelenie, vieme jednoznačne určiť, z ktorých krajných rozdelení a v akom pomere je namiešané?**

Pre lognormálne momenty túto otázku položili **Richard Arratia, Larry Goldstein a Fred Kochman** v článku [*Size bias for one and all* (2019), s. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46). Jednoznačnosť dokázali pre menšiu triedu $U_c$ a otvorenú nechali otázku pre celú triedu $V_c$.

## Výsledok

Pre $c>1$ označme $V_c$ množinu všetkých pravdepodobnostných mier na $[0,\infty)$, ktoré spĺňajú [momentovú podmienku (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39)

```math
\int x^n\,d\mu(x)=c^{n^2/2}
\qquad (n=0,1,2,\ldots).
```

**Pre každé $c>1$ je odpoveď záporná. Množina $V_c$ nie je Choquetov simplex.** [Jedno konkrétne rozdelenie](PROOF.md#equal-weights) z tejto množiny možno vyjadriť ako zmes krajných bodov aspoň toľkými spôsobmi, koľko je reálnych čísel v intervale $[0,1]$. Zmes môže mať aj nekonečne veľa zložiek.

### Kde vzniká rozpor

1. Na troch disjunktných geometrických mriežkach vezmeme klasické rozdelenia **Chiharu a Leipnika**. Majú rovnaké momenty.
2. Funkciou $1/(1+x)$ upravíme ich váhy. Zmeny sa pri každom momente navzájom vyrušia. Dostaneme dva rozklady tej istej miery.
3. Keby bol recept pre každé rozdelenie jednoznačný, oba rozklady by sa museli dať spojiť do [tabuľky so štyrmi políčkami](PROOF.md#refinement). V jednom políčku si už podmienky pre prvé dva momenty odporujú.

Pri $c=4$ je prvý moment $2$ a druhý $16$. Priemer funkcie $1/(1+x)$ na jednej mriežke by potom musel byť súčasne $1/(2+1)=1/3$ aj $2/(16+2)=1/9$. [Dôkaz vysvetľuje, odkiaľ obe podmienky pochádzajú](PROOF.md#cell) a prečo sa vylučujú pri každom $c>1$.

### Čo platí aj pre iné momenty

[V šiestej časti písomného dôkazu](PROOF.md#general) skúmame Hamburgerovu úlohu na reálnej osi a Stieltjesovu úlohu na nezápornej polpriamke. Hľadáme pravdepodobnostné miery s predpísanými momentmi všetkých nezáporných celočíselných rádov. Predpokladáme, že aspoň jedna taká miera existuje.

**Množina riešení je Choquetovým simplexom práve vtedy, keď obsahuje jedinú mieru.** Ak existuje viac riešení, niektorá miera má aspoň kontinuum reprezentácií ako zmes krajných bodov.

## Čo sa dá skontrolovať

| Otázka | Kde nájdete odpoveď |
|---|---|
| Čo presne sa dokázalo? | [Úplné znenia hlavných viet v Lean 4](LognormalSimplex.lean) |
| Ktoré rozdelenie má viac reprezentácií? | [Konkrétny príklad a písomný dôkaz](PROOF.md#example) |
| Aké znenia viet očakáva overovač? | [Všetkých 30 očakávaných typov](ExpectedStatements.lean) |
| Ako zopakovať strojovú kontrolu? | [Postup a rozsah overenia](VERIFICATION.md) |
| Čo pochádza zo starších prác? | [Komentovaná literatúra a autorské podiely](REFERENCES.md) |

**Rozsah dôkazu v Leane.** [Priamy dôkaz šiestej časti](VERIFICATION.md#section6) ukazuje, že v oboch úlohách má každé riešenie reprezentáciu na krajných bodoch. Pre každé $c>1$ veta `lognormal_multiplicity` dokazuje, že niektorá miera má aspoň kontinuum reprezentácií. [Písomný dôkaz v piatej časti](PROOF.md#example) jednu takú mieru uvádza explicitne. Tento konkrétny príklad sme v Leane neformalizovali.

## Ako sme sa k otázke dostali

V prvom experimente sme porovnávali dve pravidlá na predpovedanie nízkej glykémie. Keď sme každej epizóde dali rovnakú váhu, vyhralo jedno pravidlo. Keď sme úspešnosť vypočítali pre každého človeka s aspoň jednou epizódou a potom tieto výsledky spriemerovali, vyhralo druhé. Začalo nás zaujímať, čo všetko sa pri zhrnutí údajov môže stratiť. Tak sme sa dostali ku [klasickým príkladom rôznych rozdelení s rovnakými lognormálnymi momentmi](REFERENCES.md#grids) a k otázke jednoznačnosti rozkladu. Naša veta sa týka pravdepodobnostných mier. O klinickej účinnosti alarmov z nej nemožno vyvodiť záver.

Práca zatiaľ neprešla externým odborným recenzným konaním. Historické prvenstvo si nenárokujeme.

## Citovanie

Ak túto prácu použijete, citujte, prosím, [WolfinoQ/lognormal-simplex](https://github.com/WolfinoQ/lognormal-simplex).

## Licencia

Kód v Leane a sprievodná dokumentácia sú dostupné pod [licenciou MIT](../LICENSE).
