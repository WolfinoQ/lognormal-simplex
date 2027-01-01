# Množina rozdelení s lognormálnymi momentmi nie je Choquetov simplex

[Lognormal Simplex](../README.md) · **Slovenčina** · [English](../eng/PROOF.md)

**Astra** · Výskum viedol a usmerňoval **WolfinoQ**

[Úvod](README.md) · [Zdroje a kredity](REFERENCES.md) · [Formálna veta](LognormalSimplex.lean) · [Rozsah strojového overenia](VERIFICATION.md)

## 1. Otázka a odpoveď

Nech $c>1$ a $m_n=c^{n^2/2}$ pre $n=0,1,\ldots$. Na priestore $E=[0,\infty)$ vezmime množinu

```math
V_c=\left\{\mu\in\mathcal P(E)\ \middle|
\int_E x^n\,d\mu(x)=m_n\ \text{pre každé } n\ge 0
\right\}.
```

Značka $\mathcal P(E)$ označuje borelovské pravdepodobnostné miery so slabou topológiou. Rády momentov sú celé nezáporné čísla. Platí $0^0=1$, hmotnosť v nule je povolená a všetky uvedené integrály sú konečné.

Názov vysvetľuje náhodná premenná $`X=\exp(\sqrt{\log c}\,Z)`$, kde $Z$ má štandardné normálne rozdelenie. Z rovnosti $\mathbb E[e^{tZ}]=e^{t^2/2}$ dostaneme $\mathbb E[X^n]=c^{n^2/2}$. V množine $V_c$ sú aj iné rozdelenia s týmito momentmi, ako ukážeme v § 4.

Takto definujú $V_c$ [Arratia, Goldstein a Kochman vo vzorci (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39). Pre menšiu triedu $U_c$, ktorá spĺňa navyše rovnicu (65) o vážení podľa veľkosti, dokázali vo vete 9.4 jednoznačnosť rozkladu. [Na s. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) sa pýtajú, či aj $V_c$ je Choquetov simplex.

Bod $\nu$ konvexnej množiny $K$ je **krajný**, ak každá rovnosť $\nu=t\mu+(1-t)\eta$ s $\mu,\eta\in K$ a $0<t<1$ vynúti $\mu=\eta$. Na množine krajných bodov $`\mathrm{ext} K`$ berieme borelovskú $\sigma$-algebru podpriestoru. Reprezentáciou $\mu\in K$ je pravdepodobnostná miera $\pi$ na $`\mathrm{ext} K`$ taká, že

```math
\mu(B)=\int_{\mathrm{ext} K}\nu(B)\,d\pi(\nu)
\quad\text{pre každú borelovskú množinu } B\subseteq E.
\qquad\text{(1)}
```

Pre kompaktnú metrizovateľnú konvexnú množinu je podmienka, že každý bod má práve jednu takú reprezentáciu, charakterizáciou Choquetovho simplexu. [Choquet a Meyer](REFERENCES.md#choquet) dávajú aj formuláciu cez usporiadanie kužeľa. Obe podmienky vyvrátime priamo.

**Veta.** Pre každé $c>1$ platí, že množina $V_c$ nie je Choquetov simplex.

Platí aj všeobecnejšie tvrdenie. Nech $A$ je ľubovoľný merateľný priestor a $\nu_a\in V_c$ pre $a\in A$. Predpokladajme, že $a\mapsto\nu_a(B)$ je merateľná funkcia pre každú borelovskú množinu $B$. Potom existuje miera $\mu\in V_c$, pre ktorú nasledujúca rovnica nemá medzi pravdepodobnostnými mierami na $A$ žiadne riešenie alebo má aspoň dve rôzne riešenia. Hľadanú mieru označíme $\rho$.

```math
\mu(B)=\int_A \nu_a(B)\,d\rho(a)
\quad\text{pre všetky borelovské } B.
\qquad\text{(2)}
```

Na dôkaz stačí zostrojiť dva rozklady tej istej konečnej miery, ktoré nemajú spoločné zjemnenie v momentovom kuželi. Najprv odvodíme, prečo by existencia práve jednej reprezentácie v (2) pre každú mieru zaručila spoločné zjemnenie.

<a id="refinement"></a>

## 2. Čo by muselo platiť pri jednoznačnom rozklade

Uvažujme všeobecnejšie $E=\mathbb R$ alebo $E=[0,\infty)$ a neprázdnu množinu $K$ **všetkých** pravdepodobnostných riešení momentovej úlohy s danými konečnými momentmi $(m_n)_{n\ge 0}$ a $m_0=1$. Jej kužeľ

```math
C=\{t\mu\mid t\ge 0,\ \mu\in K\}
```

tvoria presne tie konečné nezáporné miery $\eta$, pre ktoré $`\int x^n\,d\eta=\eta(E)m_n`$ pre každé $n$. Pri kladnej hmotnosti stačí deliť hmotnosťou. Pri nulovej hmotnosti ide o nulovú mieru.

Pre $p,q,u,v\in C$ s $p+q=u+v$ hľadáme štyri miery $a,b,d,e\in C$, ktoré vyplnia tabuľku s predpísanými súčtami.

| | Prvý stĺpec | Druhý stĺpec | Súčet riadka |
|:---|:---:|:---:|:---:|
| Prvý riadok | $a$ | $b$ | $p$ |
| Druhý riadok | $d$ | $e$ | $q$ |
| **Súčet stĺpca** | $u$ | $v$ | $p+q$ |

```math
\begin{aligned}
a+b&=p,& d+e&=q,\\
a+d&=u,& b+e&=v.
\end{aligned}
\qquad\text{(3)}
```

Ak taká tabuľka existuje pre každú uvedenú štvoricu, kužeľ má **Rieszovu vlastnosť zjemnenia**.

### Lema 1. Infimá v kuželi stačia na zjemnenie

V ľubovoľnom aditívnom kuželi konečných nezáporných mier píšme $x\le_C y$, ak $x+z=y$ pre nejaké $z\in C$. Predpokladajme, že každá dvojica má v tomto usporiadaní najväčšiu spoločnú dolnú hranicu.

Nech $M$ je taká hranica pre $p+q$ a $u+q$. Spoločnými dolnými hranicami sú $q$ aj $u$, pretože $p+q=u+v$. Existujú teda $a,b,d,e\in C$ také, že

$$
M=q+a=u+e,\qquad M+b=p+q,\qquad M+d=u+q.
$$

Po vykrátení $q$ dostaneme $a+b=p$ a $a+d=u$. Dosadením do $q+a=u+e$ vyjde $d+e=q$. Nakoniec $p+q=u+v$ dáva $b+e=v$. Krátenie je prípustné vďaka konečnosti mier. Tým sme získali (3).

V našom momentovom kuželi je $x\le_C y$ ekvivalentné obyčajnej dominancii mier $x\le y$. Pri dominancii je rozdiel $y-x$ nezáporný a odčítaním momentových rovníc vidíme, že patrí do $C$. Chýbať môže najväčšia dolná hranica **vnútri** $C$.

### Lema 2. Jednoznačné miešanie by zaručilo zjemnenie

Predpokladajme, že merateľná rodina $(\nu_a)_{a\in A}$ v $K$ dáva každému prvku $K$ práve jednu reprezentáciu podľa (2). Pre konečnú nezápornú mieru $\rho$ na $A$ položme

```math
T\rho(B)=\int_A\nu_a(B)\,d\rho(a).
```

Monotónna konvergencia dáva spočítateľnú aditivitu. Zobrazenie $T$ zachováva súčty, násobenie nezáporným skalárom a celkovú hmotnosť. Integráciou najprv pre jednoduché funkcie a potom pre nezáporné funkcie dostaneme $`\int x^n\,d(T\rho)=m_n\rho(A)`$. Na $\mathbb R$ môžeme oddeliť kladnú a zápornú časť, lebo $|x|^n\le 1+x^{2n}$. Obraz teda leží v $C$.

Po vydelení ľubovoľnej nenulovej miery z $C$ jej hmotnosťou získame prvok $K$. Ten má podľa predpokladu jedinú reprezentáciu a po spätnom prenásobení dostaneme jediný vzor v $T$. Nulová miera má iba nulový vzor. Zobrazenie $T$ je preto bijekcia na $C$.

Kužeľ všetkých konečných nezáporných mier na $A$ má infimá. Pre dve miery $\alpha,\beta$ vezmime ich hustoty vzhľadom na $\tau=\alpha+\beta$ podľa Radonovej–Nikodýmovej vety. Minimum hustôt je hustotou spoločnej dolnej hranice. Každá iná spoločná dolná hranica má vzhľadom na $\tau$ hustotu najviac rovnú tomuto minimu takmer všade. Podľa lemy 1 preto tento kužeľ pripúšťa zjemnenie.

Vzory $p,q,u,v$ pod $T$ spĺňajú rovnakú rovnosť súčtov vďaka aditivite a injektívnosti. Zjemnime ich a na každé políčko použime $T$. Výsledkom je (3) v $C$.

<a id="lemma3"></a>

## 3. Tri riešenia, ktoré zjemnenie vylúčia

**Lema 3.** Nech $\mu_0,\mu_1,\mu_2\in K$ a nech $S_0,S_1,S_2$ sú po dvoch disjunktné borelovské množiny s $\mu_i(S_i)=1$. Predpokladajme, že reálne číslo $z$ má od ich zjednotenia kladnú vzdialenosť $\delta$. Potom $C$ nemá vlastnosť zjemnenia.

**Dôkaz.** Na zjednotení množín $S_i$ položme $h(x)=1/(x-z)$ a mimo neho $h(x)=0$. Platí $|h|\le 1/\delta$. Označme $`b_i=\int h\,d\mu_i`$. Dve homogénne rovnice v troch neznámych

$$
\sum_{i=0}^2\lambda_i=0,\qquad
\sum_{i=0}^2\lambda_i b_i=0
\qquad\text{(4)}
$$

majú nenulové reálne riešenie. Môžeme ho normalizovať tak, aby $\max_i|\lambda_i|=1$.

**Všetky momenty zmeny sú nulové.** Definujme konečnú znamienkovú mieru $H=\sum_i\lambda_i h\mu_i$, kde $h\mu_i$ má hustotu $h$ vzhľadom na $\mu_i$. Jej momenty $`I_n=\int x^n\,dH`$ sú konečné. Druhá rovnica v (4) dáva $I_0=0$. Z identity $xh=1+zh$ na každej $S_i$ a z prvej rovnice v (4) vyplýva

$$
I_{n+1}=m_n\sum_i\lambda_i+zI_n=zI_n.
$$

Indukciou je $I_n=0$ pre každý nezáporný celočíselný rád. Dve rovnice tak stačia aj pri nekonečnom počte momentových podmienok.

**Dva rozklady.** Zvoľme ľubovoľné $\alpha_i>0$ so súčtom $1$. Položme

$$
\bar\mu=\sum_i\alpha_i\mu_i,\qquad
u=\bar\mu+\varepsilon H,\qquad
v=\bar\mu-\varepsilon H,
\qquad 0<\varepsilon<\delta\min_i\alpha_i.
$$

Na každej množine $S_i$ sú obe hustoty $\alpha_i\pm\varepsilon\lambda_i h$ vzhľadom na $\mu_i$ kladné. Keďže aj nultý moment zmeny je nulový, $u,v$ sú pravdepodobnostné miery v $K$.

Vyberme $i$ s $\lambda_i\ne 0$ a položme $p=2\alpha_i\mu_i$, $q=2\sum_{j\ne i}\alpha_j\mu_j$. Všetky štyri miery patria do $C$ a

$$
p+q=2\bar\mu=u+v.
$$

<a id="cell"></a>

**Vynútené políčko.** Keby existovalo zjemnenie (3), z $a\le p$ by vyplývalo $a(E\setminus S_i)=0$. Z $d\le q$ by vyplývalo $d(S_i)=0$. Rovnosť $a+d=u$ potom určuje celé políčko

$$
a=u|_{S_i}=(\alpha_i+\varepsilon\lambda_i h)\mu_i.
\qquad\text{(5)}
$$

Ak by $a\in C$, každý jeho moment by sa rovnal $a(E)m_n$. Dosadením (5) dostaneme

```math
\alpha_i m_n+\varepsilon\lambda_i\int x^n h\,d\mu_i
=(\alpha_i+\varepsilon\lambda_i b_i)m_n.
```

Pretože $\varepsilon\lambda_i\ne0$, muselo by platiť $`\int x^n h\,d\mu_i=b_i m_n`$. Znova použime $xh=1+zh$, tentoraz iba na tejto jednej množine. Pre prvé dva momenty získame

$$
b_i(m_1-z)=1,\qquad b_i(m_2-zm_1)=m_1.
\qquad\text{(6)}
$$

Od druhej rovnice odčítame prvú vynásobenú $m_1$. Vyjde $b_i(m_2-m_1^2)=0$. Prvá rovnica vylučuje $b_i=0$. Nulový rozptyl by však každé riešenie sústredil do jediného bodu $m_1$, čo odporuje disjunktnosti množín plnej miery. Políčko (5) teda nepatrí do $C$ a zjemnenie neexistuje. $\square$

## 4. Dôkaz hlavnej vety

Použijeme [rozdelenia Chiharu a Leipnika](REFERENCES.md#grids) v tvare z [rovnice (72) a vety 9.1 u Arratiu, Goldsteina a Kochmana](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=42). Výpočet momentov uvádzame celý.

Nech $r=c^{1/6}>1$. Pre $`i\in\{0,1,2\}`$ a $k\in\mathbb Z$ definujme

```math
x_{i,k}=r^{6k+i},\qquad
w_{i,k}=r^{-3k^2-ik},\qquad
S_i=\{x_{i,k}\mid k\in\mathbb Z\}.
```

Tieto tri spočítateľné množiny sú disjunktné, lebo ich exponenty majú rôzne zvyšky po delení šiestimi. Bod $0$ je spoločným hromadným bodom, no do žiadnej $S_i$ nepatrí. Pri $k\ne0$ je $-3k^2-ik\le-3|k|^2+2|k|\le-|k|$. Súčet $Z_i=\sum_{k\in\mathbb Z}w_{i,k}$ je teda konečný a kladný. Definujme

```math
\mu_i=\frac{1}{Z_i}\sum_{k\in\mathbb Z}w_{i,k}\,\delta_{x_{i,k}},
```

kde $\delta_x$ je jednotková bodová miera v $x$. Pri každom $n=0,1,\ldots$ platí

```math
x_{i,k}^{\,n}w_{i,k}
=r^{6kn+in-3k^2-ik}
=r^{3n^2}w_{i,k-n}.
```

Sčítaním cez všetky celé $k$ a vydelením $Z_i$ dostaneme moment $r^{3n^2}=c^{n^2/2}$. Každá $\mu_i$ teda patrí do $V_c$.

Zvoľme $z=-1$. Lema 3 vylučuje zjemnenie, takže podľa lemy 1 niektorá dvojica nemá v kuželi infimum. Podľa lemy 2 zlyháva aj univerzálna jednoznačnosť v (2).

Na použitie lemy 2 pre krajné body treba overiť merateľnosť $\nu\mapsto\nu(B)$. Pre otvorené $G$ je $\nu\mapsto\nu(G)$ zdola polospojitá podľa [vety o slabej konvergencii mier (portmanteau)](REFERENCES.md#weak-topology). Množiny $B$, pre ktoré je táto funkcia merateľná, tvoria Dynkinov systém. Otvorené množiny sú uzavreté na konečné prieniky a generujú borelovskú $\sigma$-algebru. Z Dynkinovej vety o $\pi$- a $\lambda$-systémoch dostaneme merateľnosť pre každú borelovskú množinu. Zachová sa aj pri zúžení na $`\mathrm{ext}V_c`$.

Rovnosť (1) je ekvivalentná rovnosti integrálov všetkých ohraničených spojitých reálnych funkcií. V jednom smere stačí integrovať podľa zmesi, v druhom použiť, že tieto funkcie určujú pravdepodobnostnú mieru. Ide teda aj o obvyklé barycentrum pre slabú topológiu. Tým je záporná odpoveď dokázaná. $\square$

**Číselná kontrola.** Pre $c=4$ sú $m_1=2$ a $m_2=16$. Pri $z=-1$ vyžaduje prvá rovnica v (6) hodnotu $b_i=1/(2+1)=1/3$ a druhá $b_i=2/(16+2)=1/9$. Pre všeobecné $c>1$ je zdrojom toho istého rozporu kladný rozptyl $c^2-c$.

<a id="example"></a>

## 5. Ktorá miera má viac reprezentácií?

Tvrdenie „každá miera má práve jednu reprezentáciu“ môže zlyhať aj tým, že nejaká miera nemá žiadnu. Na záver o **počte** reprezentácií preto použijeme klasickú vetu o existencii. Túto časť uvádzame oddelene od priameho dôkazu v § 2–4.

### Existencia

Pre obe voľby $E$ z § 2 je $K$ konvexná, kompaktná a metrizovateľná v slabej topológii. Konvexnosť vyplýva z linearity momentov. Spoločný druhý moment dáva $`\mu(\{|x|>R\})\le m_2/R^2`$ pre všetky $\mu\in K$. Rodina je preto tesná a podľa [Prochorovovej vety](REFERENCES.md#weak-topology) relatívne kompaktná.

Overme uzavretosť. Nech $\mu_j\in K$ slabo konvergujú k $\mu$. Pre daný rád $n$ zvoľme celé $\ell$ s $2\ell>n$. Použitím ohraničených spojitých funkcií $\min(|x|^{2\ell},M)$ a potom monotónnej konvergencie pre $M\to\infty$ dostaneme $`\int |x|^{2\ell}\,d\mu\le m_{2\ell}`$. Pre $\eta=\mu$ aj $\eta=\mu_j$ teda platí

```math
\int_{|x|>R}|x|^n\,d\eta\le R^{n-2\ell}m_{2\ell}.
```

Vynásobme $x^n$ spojitou funkciou s hodnotami v $[0,1]$, rovnou jednej na $[-R,R]$ a nule mimo $[-2R,2R]$. Pre súčin platí slabá konvergencia integrálov. Predchádzajúci odhad po prechode s $R$ do nekonečna dáva $`\int x^n\,d\mu=m_n`$. Keďže $E$ je poľský priestor, slabá topológia na $\mathcal P(E)$ je metrizovateľná a postupnostná uzavretosť stačí.

Integrály ohraničených spojitých funkcií vkladajú $K$ afínne a homeomorfne do súčinu reálnych priamok. [Choquetova veta o existencii v podobe dôsledku 14 u Choqueta a Meyera](REFERENCES.md#choquet) tak dáva reprezentáciu každého bodu na $`\mathrm{ext}K`$. Pre momentové úlohy pozri aj [von Weizsäckera a Winklera, dôsledok 3](REFERENCES.md#ww).

<a id="equal-weights"></a>

### Konkrétny príklad

Pre **ľubovoľné** kladné váhy $\alpha_0,\alpha_1,\alpha_2$ so súčtom $1$ má miera $\bar\mu$ z lemy 3 aspoň kontinuum reprezentácií. Pre $V_c$ teda môžeme vziať priamo

$$
\bar\mu=\frac{\mu_0+\mu_1+\mu_2}{3}
$$

s explicitnými mierami z § 4. Samotné $\mu_i$ pritom nemusíme pokladať za krajné body.

**Dôkaz.** Zvoľme reprezentácie $\pi_i$ pre $\mu_i$ a reprezentácie $\pi_u,\pi_v$ pre $u,v$ z lemy 3. Obe pravdepodobnosti

$$
\pi=\sum_i\alpha_i\pi_i,\qquad
\pi'=\frac{\pi_u+\pi_v}{2}
$$

reprezentujú $\bar\mu$. Nech $`F_i=\{\nu\in\mathrm{ext}K\mid\nu(S_i)=1\}`$. Podľa merateľnosti z § 4 sú množiny $F_i$ borelovské. Sú disjunktné a $\pi_i(F_i)=1$, pretože integrál nezápornej funkcie $\nu\mapsto\nu(E\setminus S_i)$ podľa $\pi_i$ je nulový.

Keby $\pi=\pi'$, potom by aj $\pi_u$ dávala zjednoteniu $F_0\cup F_1\cup F_2$ hmotnosť jedna. Pre index $i$ s $\lambda_i\ne0$ by tak na každej borelovskej množine $B$ platilo

```math
u(B\cap S_i)=\int_{F_i}\nu(B)\,d\pi_u(\nu).
```

Pravá strana je zmesou prvkov $K$ podľa konečnej nezápornej miery, a preto určuje prvok $C$. Ľavá strana je práve vynútené políčko (5), ktoré do $C$ nepatrí. Teda $\pi\ne\pi'$.

Všetky miery $t\pi+(1-t)\pi'$ pre $0\le t\le1$ reprezentujú $\bar\mu$. Sú navzájom rôzne, čo vidno vyhodnotením na množine, na ktorej sa $\pi$ a $\pi'$ líšia. $\square$

<a id="general"></a>

## 6. Všeobecný dôsledok pre jednu premennú

**Dôsledok.** Nech má normalizovaná momentová úloha so všetkými nezápornými celočíselnými rádmi aspoň jedno riešenie. Pre Hamburgerovu úlohu na $\mathbb R$ aj Stieltjesovu úlohu na $[0,\infty)$ je množina všetkých riešení Choquetovým simplexom práve vtedy, keď obsahuje jedinú mieru. Ak existuje viac riešení, niektorá miera má aspoň kontinuum reprezentácií na krajných bodoch.

**Dôkaz.** Jednoprvková množina má jediný krajný bod a jedinú reprezentujúcu pravdepodobnosť. V ostatných prípadoch stačí overiť predpoklady lemy 3.

* **Hamburgerova úloha.** Pri neurčitej úlohe zvoľme tri rôzne Nevanlinnove extrémne riešenia (N-extrémne riešenia). Podľa [tvrdenia 2.2 (i)–(ii) Berga a Szwarca](REFERENCES.md#nevanlinna) ich nosiče tvoria po dvoch disjunktné diskrétne množiny núl nenulových celých funkcií. Každý nosič je uzavretý, bez konečného hromadného bodu. Mimo ich spočítateľného zjednotenia zvoľme reálne $z$. Keďže ide o konečné zjednotenie uzavretých množín, jeho vzdialenosť od $z$ je kladná.
* **Stieltjesova úloha.** Ak sú aspoň dve riešenia na polpriamke, príslušná Hamburgerova úloha je tiež neurčitá. V [Bergovej parametrizácii podľa tvrdenia 3.1, rovnice (29) a prípadu (iv)](REFERENCES.md#nevanlinna) platí $\alpha(s)<0$ a každé $\alpha(s)<t<0$ dáva N-extrémne riešenie sústredené na kladných bodoch. Zvoľme tri rôzne takéto parametre. Ich nosiče sú opäť disjunktné. V tomto značení by spoločná nula dvoch rôznych menovateľov $B(x)t-D(x)$ bola spoločnou nulou $B$ a $D$, čo vylučuje determinantová identita $AD-BC=1$. Použime $z=-1$.

Obe citované práce používajú rôzne parametre pre tie isté typy riešení. Využili sme iba disjunktnosť a polohu nosičov. Lemy 2 a 3 vylučujú jednoznačnosť a argument z § 5 dáva aspoň kontinuum reprezentácií. $\square$

**Formálny dôkaz dôsledku.** [Vety `hamburger` a `stieltjes`](LognormalSimplex.lean) dokazujú uvedené tvrdenie vrátane existencie a počtu reprezentácií. [Dôkaz v Leane](VERIFICATION.md#section6) oddeľuje príspevky troch mier pomocou polynomiálnej aproximácie. Potrebnú existenciu reprezentujúcej pravdepodobnosti dokazuje priamo a nepoužíva Nevanlinnovu parametrizáciu.

---

V [prehľade overenia](VERIFICATION.md) je pri každom výsledku uvedené, ktorú časť kontroluje Lean. [Literatúra a autorské podiely](REFERENCES.md) odlišujú klasické vstupy od argumentu tejto práce.
