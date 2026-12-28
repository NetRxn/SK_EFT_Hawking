# Source Acquisition Register

**Auto-generated** by `scripts/source_acquisition_register.py`. Do not hand-edit —
curated verdicts belong in `docs/source_acquisition_overlay.json`, which survives
regeneration.

Sources cited in the **21 submission bundles** that we do not hold in full text.
Legacy `paperNN` drafts are excluded: they are not the submission surface.

## Priority

| | meaning | budget |
|---|---|---|
| **P0** | load-bearing — a claim, parameter or formula depends on it | buy only if `route` is not free |
| **P1** | cited by 2+ bundles, not load-bearing | do not buy; verify the citation earns its place |
| **P2** | single bundle, not load-bearing | do not buy; likely droppable |
| **—** | our own companion papers | never a budget item |

⚠️ **The load-bearing signal is a FLOOR, not a census.** It fires on sources that
supply a registered parameter value or are named in `formulas.py`. A source
supplying a *closed form*, theorem or convention is invisible to it —
`IrwinHilton2005` is the measured example. Curate those in the overlay; a P1/P2
row is 'not detected as load-bearing', never 'confirmed decorative'.

⚠️ **An unchecked paywall is a guess, not a cost.** `route: paywalled` is honest
only once the free routes named in `route_note` have actually been tried.

## Spend list — P0, not free

| source | held | bundles | route | free routes to exhaust first |
|---|---|---|---|---|
| `MilnorHusemoller1973` | none | D2 | textbook | Symmetric Bilinear Forms, Springer Ergebnisse der Mathematik 73 (1973). Try library lending and archive.org controlled lending BEFORE purchase. Buying this ONE book discharges the vanderBlij1959 attribution as well -- prefer it over the journal article. |

**Candidate spend: 1 source(s).**

## P0 — load-bearing

| source | held | bundles | route | why it is load-bearing |
|---|---|---|---|---|
| `BB84` | none | D9 | open | Referenced by formulas.py. |
| `IrwinHilton2005` | abstract | D12 | repository | Attributed source of D12's diffuse-conduction closed form for the thermal-link gradient factor gamma (F_link). D12:474-475 currently discloses in reader-facing prose that we hold it only as a resolved DOI record -- a non-starter for submission. Either the attribution is verified or it must be re-sourced. |
| `Mather1982` | abstract | D12 | repository | Supplies MATHER_1982_GRADIENT_REDUCTION (0.30). The convention -- whether the quoted 30% is a PSD or an amplitude reduction -- is UNRESOLVED because the body has never been read, and D12:498 discloses that in prose. The body settles it; the abstract cannot. |
| `MilnorHusemoller1973` | none | D2 | textbook | Standing attribution for the classical 8|sigma theorem and the even-unimodular classification, quoted by D2's signatures section (Theorem 1). The theorem itself is PROVED in-tree kernel-pure (eight_dvd_latticeSig), so this source backs a HISTORICAL ATTRIBUTION and the characterisation of the classical proof route, not a load-bearing physical or mathematical claim. It also subsumes vanderBlij1959, which makes it the single best buy of this cluster. |
| `PDG2024` | abstract | D3 | open | Supplies EW.M_H_GEV and EW.M_TOP_GEV. |
| `Rokhlin1952` | none | L2 | repository | Has a bibitem in D2 but NO cached text. D2's section 5.5 quotes the statement of Rokhlin's theorem (16 | sigma for closed smooth spin 4-manifolds) from its standard formulation, unverified against the original. The theorem is universally standard, so the risk is attribution fidelity rather than correctness. |

## P1 — cross-cutting, not detected as load-bearing (28)

`Volovik2024Vestigial`, `FormalPapers2026`, `FreedmanLarsenWang2002`, `Sakharov1968`, `ABP1967`, `Adams1974`, `Adler1980`, `BardeenCarterHawking1973`, `Hawking1971`, `Hawking1972`, `Hawking1975`, `Hietala2020VOQC`, `Israel1986`, `KitaevShenVyalyi2002`, `KuprelQuantum2026`, `LeanDFT2026`, `Lewis2021VerifQC`, `NayakSimonSternFreedmanDasSarma2008`, `PastawskiYoshidaHarlowPreskill2015`, `QICLean2026`, `ReshetikhinTuraev1991`, `Stepanov2019`, `TauCeti2026`, `Weinberg1989`, `Wen2003`, `Will2014`, `Witten1989`, `coqq2022`

## P2 — single bundle, not detected as load-bearing (134)

`ADM1962`, `AaronsonGottesman2004`, `AharonovArad2011`, `Alberti1983`, `AllanachGripaiosToobySmith2020`, `ArnoldMcLerran1987`, `AxQMLib2026`, `Baandi2026`, `BakerBellini2017`, `Berry1984`, `Berry1989`, `Bhatia1997`, `BoldoLaxMilgram2016`, `Brylinski2002`, `Buballa2005`, `CSDLean2026`, `Carter1971`, `Caves1982`, `Choi1975`, `ChristensenDuff1978`, `CompanionCompilation`, `CompanionFaultTolerance`, `CordovaOhmori2020`, `CostaDobrescuFox2019`, `CreminelliVernizzi2017`, `Davies1990`, `Degenne2025Kernels`, `DemboZeitouni1998LDT`, `DesmondFerreira2020`, `DolanGrady1982`, `Drinfeld1986`, `EchenimMhalla2021`, `Eddington1919`, `Englib2026`, `EzquiagaZumalacarregui2017`, `FordFulkerson1956`, `FormalPapers2025Corpus`, `FormalSymplectic2026`, `FouresBruhat1952`, `FriedrichRendall2000`, `FukuiHatsugaiSuzuki2005`, `GellMannOakesRenner1968`, `GrossJackiw1972`, `Haldane1988`, `HashinShtrikman1962`, `HashinShtrikman1963`, `HawkingPenrose1970`, `Heading1962`, `Helstrom1976`, `Hsieh2018`, `HuSawicki2007`, `InonuWigner1953`, `Israel1967`, `Jimbo1986`, `KaratzasShreve1991BMSC`, `Kitaev1997`, `KlinkhamerManton1984`, `KobayashiNomizu1963`, `KraussTremaine1988`, `Lean4`, `LeanBosonic2026`, `LeanLJ2025`, `LiPaulson2018`, `LiWang2025`, `LjungstromMortberg2024`, `Longo1988`, `Lovelock1971`, `LuccioliDegenne2024`, `Majumdar2025`, `Maldacena1997`, `MaxwellGarnett1904`, `MeiburgLessaSoldati2025`, `Milton2002`, `Nielsen1981a`, `Nielsen1981b`, `Niemeier1973`, `Onsager1944`, `PaperIV`, `Penrose1965`, `PretkoRadzihovsky2018`, `Purelib2026`, `Qatlib2026`, `RashidHasan2017`, `RayaEberl2019`, `ReadRezayi1999`, `Reuss1929`, `RevuzYor1999CMSM`, `Robinson1975`, `RoehmD4Topological`, `RoehmD6FaultTolerant`, `RoehmD8Compilation`, `RoehmD9Certification`, `SaksteinJain2017`, `Son2002`, `Stelle1977`, `TKNN1982`, `TNLean2026`, `ThiemannYamada2015`, `Touboul2022`, `TyagiHaridasuBasak2024`, `Uhlmann1976`, `UnruhCBO2025`, `Voigt1889`, `Volovik2022Counting`, `Volovik2024VacuumDecay`, `Volovik2026SecondSound`, `Wagner2012`, `WanWang2025`, `WangHuiKhoury2012`, `Watrous2018`, `WernerState1989`, `Witten1982`, `Yerokhin2026`, `Zaremba1999`, `bakalov2001`, `buttiker1986`, `datta1995`, `denHollander2000LDPs`, `diFrancesco1997`, `gksl1976`, `hohenbergKohn1964`, `isabelleCBO`, `kato1995`, `landauer1957`, `lean4`, `leanQI2025`, `levy1979`, `lieb1983`, `lindblad1976`, `mathlib4_2020`, `meirWingreen1992`, `reedSimon2`, `survey2021`, `turaev2010`

## Our own companion papers (12) — not purchasable

`Roehm2026D2`, `Roehm2026D3`, `Roehm2026D4`, `Roehm2026E1`, `Roehm2026E2`, `Roehm2026I1`, `Roehm2026Modular`, `Roehm2026Strategy`, `Roehm2026D1`, `Roehm2026D5`, `Roehm2026LinearizedEFE`, `Roehm2026TQC`

---

*180 bundle-cited sources not held in full text: 6 P0, 28 P1, 134 P2, 12 internal.*
