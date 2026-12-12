<div align="center">

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/frontispiece.jpg">
  <img src="docs/assets/scroll.svg" width="100%" alt="Atlas Coelestis · The universe is a proof in progress.">
</picture>

# A Lean knowledge graph for the physical sciences

An independent project by [Lixue Cheng](https://github.com/sherrylixuecheng)

[中文](README.zh-CN.md)　·　[User manual](docs/user-manual.md)　·　[A grain of salt](#first-visit)　·　[Launch the atlas](#launch)　·　[VR plans](#vr)　·　[Read a proof](#proof)　·　[The Almanac](#almanac)　·　[Check the evidence](#evidence)　·　[Contribute](#build)

</div>

> *omnis ut est igitur per se natura duabus*<br>
> *constitit in rebus; nam corpora sunt et inane …*<br>
> — Lucretius, [*De rerum natura*, I.419–420](https://la.wikisource.org/wiki/De_rerum_natura_%28Titus_Lucretius_Carus%29/Liber_I)

The stars had been burning for billions of years when we wrote our first equation.

Far away, gravity draws a cloud of gas into a star. Close at hand, brine evaporates in a glass dish and leaves behind a scattering of tiny cubes. With a few marks on paper we try to read the fate of a star or the shape of a grain of salt.

Hold that grain up to a beam of X-rays. Where the waves meet in phase, a bright spot appears. How much of the crystal’s hidden geometry can we recover from the angle at which it shines?

*I’m an idealist in the world of matter.*<br>
I believe in beauty, in order, and in connections no one has yet put into words.<br>
So I’ve taken up the precise language of proof<br>
to draw a portrait of the universe I fell in love with.

I’m compiling Atlas Coelestis as an open database of theories in the physical sciences. Each star is a theory, each constellation a field of inquiry. Together they form a knowledge graph that connects related ideas to one another and to their proofs in Lean, where available.

I hope that in a classroom or reading on your own, you can start with a grain of salt, follow a beam of light to an equation, and keep asking questions. Under what conditions does it hold? Which steps have been proved? What must we still learn from experiment?

<!-- database-summary -->

**55 research directions · 662 entries · 666 catalogue links**<br>
[**151 entries have Lean proofs for their stated scope**](#evidence). Of these, 150 are credited to upstream libraries and 1 to local declarations (1 wrapped from upstream).<br>
[**432 numbered propositions**](docs/proposition-candidates/) across **219 entries**. Independent human reviews recorded for 0.

<!-- /database-summary -->

<img src="docs/assets/chapter-1.svg" width="100%" alt="">

## I  ·  The chart

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/sky-en.jpg">
  <img src="docs/assets/tour-en.webp" width="100%" alt="A rotating planisphere opens onto the pages of QM-02">
</picture>

[Still image](docs/assets/sky-en.jpg)

<a id="first-visit"></a>
### Start with a grain of salt

Try this on paper first. Two X-rays reflected from adjacent crystal planes travel paths that differ by $2d\sin\theta$. Take a plane spacing of $d=1$ Å and a wavelength of $\lambda=1$ Å. Measure the angle from the plane. **Which angle meets the first-order Bragg condition, 30° or 60°?**

<details>
<summary>Check the arithmetic in real and reciprocal space</summary>

First order calls for a path difference of one wavelength. In reciprocal space the condition reads $q=2\pi/d$, where $q=4\pi\sin\theta/\lambda$.

| Glancing angle | Path difference (Å) | Scattering vector magnitude (Å⁻¹) | First order? |
|---|---:|---:|---|
| 30° | 1 | $2\pi$ | Yes |
| 60° | $\sqrt{3}$ | $2\sqrt{3}\pi$ | No |

Find the `↔` in [FormalChem’s proof](vendor/FormalChem/ChemPaperLib/MaterialsAndSolidState/Crystallography.lean#L88-L94). Under the stated assumptions, multiplying both sides of the path equation by $2\pi/(d\lambda)$ gives the reciprocal-space equation. Lean’s `Real.sin` takes radians, so 30° becomes $\pi/6$.

The equivalence tells us when the two conditions agree. Whether a particular crystal produces a visible spot also depends on its structure factor and other physical conditions.

</details>

<a id="launch"></a>

### Turn the chart on your own computer

Run this from the repository root. All you need is Python 3 and the bundled data.

```bash
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

Leave the terminal open, visit [the sky](http://127.0.0.1:8731/?lang=en) and search for `SS-01`. Press Ctrl+C when you finish.

<details>
<summary>First visit? From downloading the atlas to highlighting λ</summary>

Clone the repository or download and unzip it. Open a terminal in the folder containing `site/` and run the command above.

If the port is busy, change `8731` in both the command and the local links.

1. Open [the sky](http://127.0.0.1:8731/?lang=en) and search for `SS-01`, or open the [Bragg diffraction folio](http://127.0.0.1:8731/?lang=en&star=SS-01) directly.
2. In **Experimentum**, keep the spacing at 1 Å and drag the glancing angle from 30° to 60°. Watch the equals sign below the diagram change to ≠.
3. Open **Formula & Lean** and select λ to find `lam` in the theorem. The browser runs a numerical model. A [local build](#build) checks the Lean proofs.

</details>

<details>
<summary>One star, four ways to read it · Chart, Almanac, Library and Study</summary>

Open the crescent or choose **Observatory** on a folio. Your selected entry travels with you. **Search the chart for theories and the Observatory for tools.** Hover over an unfamiliar control or focus it with Tab. On a phone, tap **?** for a guide arranged by space.

| Question | Where to look |
|---|---|
| Which theories build on this one? | [The Celestial Atlas](http://127.0.0.1:8731/?lang=en&space=atlas&star=SS-01) → **Ripples of thought**. Trace catalogue dependencies one layer at a time. |
| When did the cited paper appear? | [The Celestial Almanac](http://127.0.0.1:8731/?lang=en&space=almanac&star=SS-01) → choose a year, then select a title to carry that entry forward. |
| Who proved what, under which assumptions? | [Bibliotheca](http://127.0.0.1:8731/?lang=en&space=library&star=SS-01) → choose the open manuscript to enter the Lean proof room. |
| Where did I leave off? | [The Study](http://127.0.0.1:8731/?lang=en&space=study&star=SS-01) → open the manuscript for recent reading or use the quill for notes. You can export notes from this browser. |

| Bibliotheca · Shelves, folio, moonlit window and sphere | The Study · A page for today's question |
|:---:|:---:|
| [![The library gallery with four marked objects](docs/assets/shelves-en.jpg)](docs/assets/shelves-en.jpg) | [![The desk and journal in the private study](docs/assets/study-en.jpg)](docs/assets/study-en.jpg) |

[How to read the dates](#almanac) · [Preview the crescent menu](docs/assets/hall-en.jpg) · [Read the symbols and tool names](site/README.md#guide) · [Find a familiar tool](docs/design/navigation-review.md) · [Explore the roadmap](ROADMAP.md)

</details>

<a id="vr"></a>

### Theatrum Coeleste · A future VR extension

I’d like to take that grain of salt into the observatory. Imagine looking up at the bright spots cast by a crystal, reaching for one of them, and finding Bragg’s law open on the desk before you.

The 2D chart already uses a [shared scene interface](docs/spatial-extension.md). I plan to try it in 3D on a desktop first, then build a seated WebXR prototype. My first test with a headset will be a small reading exercise. Can I follow a proposition to its Lean source, read the assumptions comfortably, and look up to find the same star again?

**Headset support is still ahead.** You can try the route on the [2D chart today](#launch).

<a id="proof"></a>

<img src="docs/assets/chapter-2.svg" width="100%" alt="">

## II  ·  A leaf from the manuscript

**The Rayleigh–Ritz principle**　For a finite-dimensional Hermitian matrix $H$, any nonzero trial state $\psi$ gives an upper bound on the ground-state energy. Some state attains the bound.

$$
\lambda_{\min}(H) \leq
\frac{\operatorname{Re}\langle\psi,H\psi\rangle}{\lVert\psi\rVert^2}
$$

[Read the Lean proof](Coelestis/QuantumFoundations/Variational.lean#L26-L41) · `QM-02` wraps a result from FormalChem.

One folio holds two questions. [`QM-02.1`](Coelestis/QuantumFoundations/Variational.lean#L26) states the variational bound. [`QM-02.2`](Coelestis/QuantumFoundations/Variational.lean#L33) establishes its attainment. Statement review remains pending.

<details>
<summary>Follow a concept or a line of proof</summary>

[Start the atlas locally](#turn-the-chart-on-your-own-computer) and open [`QM-02`](http://127.0.0.1:8731/?lang=en&star=QM-02). Under **Reading notes → Related concepts**, follow **Ground-state energy** to `DF-05.1`. See how the same physical quantity appears in another folio. Concept definitions and explanations carry separate review labels.

To see who uses a result, open [`MB-05.1`](http://127.0.0.1:8731/?lang=en&star=MB-05.1). Choose **Trace references → Numbered proofs citing this directly** to find the natural-orbitals proof `MB-06.1`. These links come from Lean proof terms. The chart’s curated prerequisites suggest a reading order.

</details>

<details>
<summary>Open the folio and compare the statement, tests and upstream proof</summary>

![The Rayleigh–Ritz manuscript with the formula and Lean source on facing pages](docs/assets/folio-en.jpg)

This is the finite-dimensional Rayleigh–Ritz variational principle. Compare the [statement](CoelestisStatements/QuantumFoundations/Variational.lean), [tests](CoelestisTest/QuantumFoundations/Variational.lean) and [proof](Coelestis/QuantumFoundations/Variational.lean). The local proof identifies [FormalChem’s minimum eigenvalue](vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean) with an infimum and reuses the upstream result. The catalogue credits that contribution as a `wrapper`.

What do the [molecular orbitals of the hydrogen molecular ion](catalog/11_Bonding.toml) and the [Hartree–Fock equations](catalog/03_MeanField.toml) have in common? In **The Celestial Atlas → Gemini**, choose `CB-01` and `MF-02`. Read the folios side by side, then switch to [Genealogy](docs/assets/pair-en.jpg). Both paths in the hand-curated catalogue lead to the same inequality, `QM-02`.

</details>

<details>
<summary>Can the quotient drop below the lowest eigenvalue while the spectrum stays fixed?</summary>

checked.

Fix the unit vector $\psi=(1,1)/\sqrt{2}$. With $H=\mathrm{diag}(0,1)$ we get $H\psi=(0,1)/\sqrt{2}$ and a quotient of ½. Replace the upper-right zero by −2. The matrix remains upper triangular with eigenvalues 0 and 1. Now $H\psi=(-2,1)/\sqrt{2}$ and the quotient is −½.

In [`rayleigh_ritz`](Coelestis/QuantumFoundations/Variational.lean#L26-L31), `hψ` requires a nonzero state and `hH` requires a Hermitian matrix. The second matrix fails `hH`. Dropping Hermiticity can invalidate the bound.

Read [`rayleigh_ritz_attained`](Coelestis/QuantumFoundations/Variational.lean#L33-L41) next. The first theorem bounds the quotient for every nonzero state. The second proves that some unit vector attains that bound.

</details>

<a id="almanac"></a>

<img src="docs/assets/chapter-3.svg" width="100%" alt="">

## III  ·  The Celestial Almanac

In the [family view](docs/assets/annual-en.jpg), some lights travel upstream. A star’s date comes from its earliest cited publication, while light travels from a prerequisite to a theory that uses it. A textbook explaining a principle may appear decades after a paper that applies it.

<details>
<summary>Open the plate and trace the dates and connections from 1913</summary>

![The Celestial Almanac places SS-01 at the year of its cited publications, 1913](docs/assets/river-en.jpg)

Start in [1913 with `SS-01`](http://127.0.0.1:8731/?lang=en&star=SS-01&space=almanac). Along the river, equal distances represent equal spans of time. Choose **Play by year** to linger equally over each year with a cited publication, even in the sparsely documented early years.

When did a theory enter the atlas? Open [Project history](docs/assets/history-en.jpg). **Two chronologies** places publication dates beside catalogue records. **Editions** lets you compare revisions and export a plate.

The [catalogue](catalog/) records dependencies, generalizations, approximations and equivalences by hand. The [graph tools](scripts/graph.py) trace these relationships. In **Bibliotheca → Lean proof room**, [Within a proof](site/README.md#at-the-desk) follows a different set of connections. Its [offline snapshots](scripts/export_interior.py) reach up to two layers into the theorem and axiom references of selected Lean proof terms.

</details>

<a id="evidence"></a>

<img src="docs/assets/chapter-4.svg" width="100%" alt="">

## IV  ·  Catalogue progress

<!-- catalogue-counts -->

![Catalogued 662, Reviews recorded 0, Local proofs 1, Upstream proofs 150](docs/assets/progress-en.svg)

<details>
<summary>Explore the database counts and how to read them</summary>

| Catalogue entries | Local statement reviews | Local proofs¹ | Upstream proofs² |
|:---:|:---:|:---:|:---:|
| **662** | **0** | **1** | **150** |

| Remaining entries | Count |
|---|---:|
| Partial upstream coverage | 64 |
| Statements only, including upstream | 9 |
| Awaiting formalization | 438 |
| Disputed | 0 |

Each catalogue ID counts once. Local `proved` entries name **2 distinct Lean theorems**. An entry may cite several declarations or libraries. Some upstream references identify only a file or module, so the total number of distinct theorems across all sources is unknown.

The catalogue cites **719 [bibliographic records](catalog/refs/)**, counted by citation key. Each recorded dependency, generalization, approximation or equivalence counts as one link. Of **312 [bilingual explanations](catalog/explain/)**, **0** have a recorded review. Explanations and formal statements are reviewed separately.

Numbered mappings include **430 theorems or lemmas** and **2 statement-only Prop definitions**. One entry may have several propositions. Indexing a conditional or partial result does not establish the full theory.

The [proof snapshot](site/README.md#proof-snapshot) contains **430 distinct numbered Lean declarations** and **30 direct references** between them. Each ordered pair counts once. The [bilingual glossary](concepts/) contains **8 concepts**, of which **0** have an independent review record.

</details>

<!-- /catalogue-counts -->

Each star has a stable [catalogue ID](catalog/) for a theory or result in a particular setting. Proof coverage refers to that setting. Statement reviews are counted separately.

<details>
<summary>How do I interpret the counts, proof statuses and edges?</summary>

In the [solid-state catalogue](catalog/48_SolidState.toml#L10-L13), `SS-04` lists `SS-01` as a prerequisite but still has status `todo`. The edge suggests a reading order. Each entry records its own proof coverage.

| `status` | What to inspect |
|---|---|
| `todo` · `stated` | Work is pending or a statement exists. A `sorry` in a statement file is a placeholder. |
| `imported-statement` · `imported-partial` | Follow `from` to see whether the source states the claim or proves part of it. |
| `imported` | Check the upstream theorem’s assumptions and scope against your application. |
| `proved` | Read `contribution` and `by` to distinguish direct proofs, derivations, wrappers and earlier work. |
| `disputed` | Read the concern recorded in `note` first. |

Lean checks that the proof establishes the formal statement. To assess how faithfully it captures the physics, consult the original literature and look for a human review in `reviewed`.

Each dial runs from zero to the catalogue total. Counts may overlap. Reviews count stated or proved entries with a `reviewed` record. ¹ Local `proved` entries include wrappers and earlier work. ² Upstream counts include only `imported`, excluding partial results and statements alone. Run `bash scripts/check.sh` to refresh both editions. See [provenance](docs/provenance.md), the [survey](docs/census.md) and the [library list](docs/libraries.md).

</details>

<details>
<summary>Browse the shelf · Lean libraries in use and under consideration</summary>

The Lean libraries this atlas builds on. Each bar counts the catalogue entries a library supplies. The libraries below the line have been surveyed but not imported; the [import notes](docs/imports.md) record every change made while porting.

<!-- library-shelf -->

![9 libraries imported or being ported; not yet imported: next 12, later 33, selective or reference 43, awaiting licence 27](docs/assets/libraries-en.svg)

<details>
<summary>Read the chart as a table</summary>

| Library | How | proved upstream | partial | statement only | Fields |
|:--|:--|--:|--:|--:|--:|
| FormalChem | vendored | 91 | 7 | 10 | 23 |
| lean_dft | vendored | 39 | 20 | 0 | 12 |
| physlib | vendored | 13 | 31 | 0 | 10 |
| stoodfast-lean | vendored | 6 | 9 | 0 | 8 |
| fqchem | vendored | 2 | 5 | 0 | 6 |
| Mathlib | Lake require | 4 | 3 | 0 | 4 |
| Englib | vendored | 0 | 1 | 0 | 1 |
| LeanCondensedMatter | vendored | 0 | 1 | 0 | 1 |
| wallpaper-groups | vendored | 1 | 0 | 0 | 1 |

Not yet imported: next 12, later 33, selective or reference 43, awaiting licence 27

</details>

<!-- /library-shelf -->

</details>

## Standing on other shores

Atlas Coelestis grew from reading and learning alongside many generous open projects. I am grateful to the people who have shared their mathematics, code, ideas and patient work with the community. Their projects have helped shape both what I hope to build and how I think about recording a proof.

[Mathlib](https://github.com/leanprover-community/mathlib4) gives this atlas much of its mathematical language. [FormalChem](vendor/FormalChem/), [lean_dft](vendor/lean_dft/), [Physlib](vendor/physlib/) and other libraries have already formalized results that the atlas can connect and make easier to explore. The distinction between a statement and its proof was also shaped by [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and Lean’s comparator.

The [library survey](docs/libraries.md) is an invitation to discover many more projects. The [import notes](docs/imports.md) and individual entries record the sources, revisions, licences and changes for work used here. I hope this atlas can lead readers back to the people and projects behind each result.

<a id="build"></a>

## Build and contribute

The atlas is an invitation to contribute carefully. A useful contribution might clarify a hypothesis, check a reference, find an existing formalization, review a statement, or prove a theorem.

<details>
<summary>Set up Lean, build the project and check the catalogue</summary>

The project uses Lean and Mathlib `v4.37.0-rc2` and Python 3.11 or later. See [setup](docs/setup.md) for prerequisites.

```bash
lake exe cache get
lake build
python3 scripts/check_catalog.py
python3 scripts/graph.py ready
```

The first Lean build can take considerable time. [AGENTS.md](AGENTS.md) describes statement review, proof admission and the checks for each kind of change. The [import notes](docs/imports.md) document third-party work and its licences.

</details>

## License

Atlas Coelestis is licensed under [Apache-2.0](LICENSE). Vendored projects retain their own licences and attribution.

<p align="center">
  <img src="docs/assets/ex-libris.svg" width="440" alt="Ex Libris · Atlas Coelestis">
</p>
