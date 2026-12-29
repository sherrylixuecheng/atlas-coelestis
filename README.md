<div align="center">

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/frontispiece.jpg">
  <img src="docs/assets/scroll.svg" width="100%" alt="Atlas Coelestis · The universe is a proof in progress.">
</picture>

*To the world and people I love.*

<details>
<summary>✉　A letter from the developer</summary>

<p align="center">☙　☾　❧</p>

<div align="left">

**Dear reader,**

Perhaps you have come across a line like this in a textbook.

<p align="center"><em>“It follows immediately that…”</em></p>

On the page, the two lines are barely half an inch apart. Sometimes it takes us a very long time to travel that distance.

I wanted to draw a map of that journey. Follow it back and you might meet someone waiting in a darkroom for an image to appear, or someone who found another proof of the same result. Look ahead and much of the page is still blank.

If you find yourself lingering here, leave a question mark in the margin. Perhaps the next reader will bring the very line you have been waiting for.

<em>In a universe made of matter,<br>I still believe that thought can reach the stars.</em>

</div>

<p align="right"><em>— Sherry Cheng<br>
An idealist in the physical world,<br>and the first reader of Atlas Coelestis.</em></p>

</details>

# Atlas Coelestis · A formal knowledge graph for research and education in the physical sciences

An independent project by [Lixue Cheng](https://github.com/sherrylixuecheng)

[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-455d83)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.0--rc2-455d83)](lakefile.toml)
[![Python](https://img.shields.io/badge/Python-3.11%2B-4b6f8a)](docs/setup.md)
[![CI](https://github.com/sherrylixuecheng/atlas-coelestis/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/sherrylixuecheng/atlas-coelestis/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-Apache--2.0-b59661)](LICENSE)
[![Test coverage](https://img.shields.io/badge/test_coverage-not_measured-777777)](docs/setup.md)

<h3>✦ <a href="https://atlas-coelestis.stream/?lang=en">Launch the Interactive Star Chart — atlas-coelestis.stream</a> ✦</h3>

<a href="https://atlas-coelestis.stream/?lang=en&guide=1">Four-step tour (SS-01)</a>　·　<a href="https://atlas-coelestis.stream/?lang=en&star=QM-02">Rayleigh–Ritz folio (QM-02)</a>　·　<a href="https://atlas-coelestis.stream/?lang=en&space=almanac">The Celestial Almanac</a>

<br>

[中文](README.zh-CN.md)　·　[User manual](docs/guides/user-manual.md)　·　[A grain of salt](#first-visit)　·　[Run locally](#launch)　·　[VR preview](#vr)　·　[Read a proof](#proof)　·　[The Almanac](#almanac)　·　[Check the evidence](#evidence)　·　[Contribute](#build)

</div>

> *omnis ut est igitur per se natura duabus*<br>
> *constitit in rebus; nam corpora sunt et inane …*<br>
> — Lucretius, [*De rerum natura*, I.419–420](https://la.wikisource.org/wiki/De_rerum_natura_%28Titus_Lucretius_Carus%29/Liber_I)

Long before we set down our first equation, the stars had already kept their courses for billions of years.

In the farthest abysses of space, gravity gathers a cloud of dust and kindles it into a star; close at hand, brine evaporates in a shallow dish and leaves behind a scatter of tiny cubes. With a few frail marks upon paper, we dare to read the destiny of a star—or the hidden architecture of a grain of salt.

Hold that grain to a beam of X-rays. Wherever the scattered waves conspire in phase, a bright point wakes upon the plate. From the mere angle of that apparition, how much of the crystal’s secret geometry may we recover?

**Atlas Coelestis** connects theories in the physical sciences to their sources and available proofs in **Lean 4**. Each star marks a theory. Follow a numbered proposition back to the people who formalized it, examine the assumptions behind the argument, and ask what still holds when one of them changes.

| At a glance | Where to look |
|---|---|
| **Browse without installing Lean** | Open [atlas-coelestis.stream](https://atlas-coelestis.stream/?lang=en) or run `python3 scripts/serve_site.py --port 8731`. Follow the [hands-on tutorial](docs/guides/tutorial.md) or consult the [user manual](docs/guides/user-manual.md). |
| **Two distinct graphs** | Curated scientific relations (`depends`, `generalizes`, `approximates`, `equivalent` in `catalog/`) are kept separate from compiled Lean proof-term references ([knowledge graph](docs/knowledge-graph.md)). |
| **Three-tree Lean contract** | Formal statements (`CoelestisStatements/`), non-vacuity and known-answer tests (`CoelestisTest/`), and machine-checked proofs (`Coelestis/`, `CoelestisShared/`), compared via `lake comparator`. |
| **Four independent trust signals** | Proof coverage (`status`), statement match (`fidelity`, e.g. `faithful`, `labelled-version`, `key-step-assumed`), Linux sandbox verification, and human expert review (`reviewed`) are tracked separately ([provenance](docs/provenance.md)). |

**Watch the film in English** · 2:08

https://github.com/user-attachments/assets/42113894-72ce-466a-8983-57c789737b8e

### Two questions that guide us

> **Now that AI can solve problems at the frontiers of mathematics, how can we build an equally rigorous body of knowledge for the physical sciences that others can verify and build on?**
>
> **And how can we ensure that the next generation of scientists can still understand that knowledge and make discoveries of their own?**

### Five core aims

- **Preserve** — Gather the scattered theorems and formalizations of those who laboured before us, keeping every author and provenance in sight.
- **Formalize** — Render the theories of matter into Lean 4, with every hypothesis laid bare and every proof sealed by the kernel.
- **Discover** — Follow the threads of proof across neighbouring provinces, to spy out hidden kinships, frame conjectures, and prove new theorems.
- **Connect** — Raise a traceable atlas of knowledge wherein every claim, dependency, and boundary of validity may be examined.
- **Educate** — Leave an open chart for those who come after, that they may learn, question a premise, and inscribe discoveries of their own.

### When AI writes the next line

**When an engine can furnish a seamless derivation in an instant, where shall a young natural philosopher learn to doubt one link in the chain?**

We hope that one day, reading an argument that seems beyond reproach, you will pause, circle a single word, and set about building a counterexample of your own. Your first entry in this atlas may be no more than a quiet marginal note: *one hypothesis is wanting here.*

[How does a young scientist learn to do research?](docs/vision.md#learning-en)

**Our course is set for the stars and the open sea.**　[Where we came from, where we might go](docs/vision.md#english)

<!-- database-summary -->

**55 research directions · 2674 entries · 1985 catalogue links**<br>
**1982** local proofs (including 3 wrapped from upstream), **619** imported entries and **73** pending. With 510 fully covered imports, [**2492 entries have Lean proofs for their stated scope**](#evidence).<br>
[**11595 numbered propositions**](docs/proposition-candidates/) across **2621 entries**. Independent human reviews recorded for 0.<br>
✦ **175 imported entries extended** with **568 Atlas propositions**. Both figures are included above.

<!-- /database-summary -->

The figures above are a generated snapshot and may lag ongoing catalogue edits. Entries with numbered propositions (`2190`) include both full-scope proofs (`2055`) and entries with partial local or upstream coverage; statement scope and faithfulness are rated independently in `fidelity` (see [provenance](docs/provenance.md#four-verification-axes)).

> **Formalization and expert review**
>
> We continue to add Lean proofs to the atlas. We have yet to begin a systematic, independent review of the formal statements by subject specialists.
>
> The Lean kernel checks whether a proof establishes its conclusion from the stated assumptions. Domain experts must also assess whether the assumptions, model and scope faithfully represent the original scientific question. We expect to start with theoretical chemistry and physics and gradually extend the review to other fields. Reading the original sources and checking each definition and derivation will take time.

An *upstream project* is the original Lean project whose code we cite or include. Source links in each entry identify the authors, version and licence of an upstream proof.

<img src="docs/assets/chapter-1.svg" width="100%" alt="">

## I  ·  The chart

<a href="https://atlas-coelestis.stream/?lang=en">
<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/sky-en.jpg">
  <img src="docs/assets/tour-en.webp" width="100%" alt="A rotating planisphere opens onto the pages of QM-02">
</picture>
</a>

[**Open the live chart at atlas-coelestis.stream**](https://atlas-coelestis.stream/?lang=en)　·　[Still image](docs/assets/sky-en.jpg)　·　[Run locally](#launch)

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

The equivalence tells us precisely when the two conditions agree. Yet Bragg’s law governs only the geometry of constructive interference; whether a particular crystal actually produces a visible spot—or vanishes in a systematic absence—still depends on its structure factor and scattering physics.

</details>

<a id="launch"></a>

### Turn the chart on your own computer

Run this from the repository root. All you need is Python 3 and the bundled data.

```bash
python3 scripts/serve_site.py --port 8731
```

Leave the terminal open and follow the [four-step guide](http://127.0.0.1:8731/?lang=en&guide=1) from searching for `SS-01` to reading its Lean proof. Press Ctrl+C when you finish.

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
| Which theories build on this one? | [The Celestial Atlas](https://atlas-coelestis.stream/?lang=en&space=atlas&star=SS-01) → **Ripples of thought**. Trace catalogue dependencies one layer at a time. |
| When did the cited paper appear? | [The Celestial Almanac](https://atlas-coelestis.stream/?lang=en&space=almanac&star=SS-01) → choose a year, then select a title to carry that entry forward. |
| Who proved what, under which assumptions? | [Bibliotheca](https://atlas-coelestis.stream/?lang=en&space=library&star=SS-01) → choose the open manuscript to enter the Lean proof room. |
| Where did I leave off? | [The Study](https://atlas-coelestis.stream/?lang=en&space=study&star=SS-01) → open the manuscript for recent reading or use the quill for notes. You can export notes from this browser. |

| Bibliotheca · Shelves, folio, moonlit window and sphere | The Study · A page for today's question |
|:---:|:---:|
| [![The library gallery with four marked objects](docs/assets/shelves-en.jpg)](docs/assets/shelves-en.jpg) | [![The desk and journal in the private study](docs/assets/study-en.jpg)](docs/assets/study-en.jpg) |

[How to read the dates](#almanac) · [Preview the crescent menu](docs/assets/hall-en.jpg) · [Read the symbols and tool names](site/README.md#guide) · [Find a familiar tool](docs/design/experience.md#finding-a-familiar-tool) · [Explore the roadmap](ROADMAP.md)

</details>

### A page left open for thought

Selected manuscripts offer Read, Explore and Reconstruct, with room to write before opening hints and answers. The mathematical laboratory invites a conjecture before a change of assumptions is revealed. Uncharted stars distinguish missing formalizations in the catalogue from open questions in science.

The research journal in the private study keeps conjectures, failed proofs and counterexamples in the current browser and supports backup export and import. The [Scholar’s Satchel](docs/guides/user-manual.md#scholars-satchel-export-format) exports selected notes and learning preferences as a portable archive. Browser data can be cleared, so export important entries. The Almanac offers two historical learning paths, and selected folios include Lean exercises that can be exported for local checking. The website does not run Lean or an AI companion. See the [user manual](docs/guides/user-manual.md) and [discovery design](docs/design/experience.md#discovery) for details and future plans.

<a id="vr"></a>

### Theatrum Coeleste · Experimental VR preview

**[Open the VR preview](https://atlas-coelestis.stream/xr-preview?lang=en)** · Open this link in a compatible headset browser, then select “Enter headset”.

Imagine carrying that grain of salt into an observatory. Diffraction spots scatter across the dome like unfamiliar constellations; reach up to touch one, and the manuscript on the desk turns to Bragg’s law.

The 2D chart links to a desktop 3D view, which also links to the [WebXR preview](site/xr-preview.html). Readers can explore stars, proposition orbits, proof references and the observatory rooms using the [shared spatial interface](docs/design/experience.md#theatrum-coeleste). In the headset preview, controller rays select stars and reading cards can lead back to the 2D atlas. These interactions remain experimental and have not yet been checked on a physical headset.

The card shows catalogue metadata. It may show a short explanation only for an exact theory-ID match whose `explain.json` record has a non-empty `reviewed` field and both Chinese and English text. No current record meets that condition, so no scientific summary appears yet; the page does not generate summaries with a model.

**Headset validation is still ahead.** The WebXR route requires a compatible device/browser and a secure context; automated tests do not replace a real-headset check. You can still follow the reading route on the [2D chart](#launch).

<a id="proof"></a>

<img src="docs/assets/chapter-2.svg" width="100%" alt="">

## II  ·  A leaf from the manuscript

Light reveals the lattice of a crystal; behind that lattice, quantum mechanics governs the electrons that bind it. To ask how low a system’s energy can fall is to step from geometry into variational analysis.

**The Rayleigh–Ritz principle**　For a finite-dimensional Hermitian matrix $H$, any nonzero trial state $\psi$ yields an expectation value no lower than the ground-state energy, and some unit state attains that bound.

$$
\lambda_{\min}(H) \leq
\frac{\mathrm{Re}\langle\psi,H\psi\rangle}{\lVert\psi\rVert^2}
$$

[Read the Lean proof](Coelestis/QuantumFoundations/Variational.lean#L26-L41) · `QM-02` wraps a result from FormalChem.

One folio holds two questions. [`QM-02.1`](Coelestis/QuantumFoundations/Variational.lean#L26) states the variational bound. [`QM-02.2`](Coelestis/QuantumFoundations/Variational.lean#L33) establishes its attainment. Statement review remains pending.

<details>
<summary>Follow a concept or a line of proof</summary>

Open [`QM-02`](https://atlas-coelestis.stream/?lang=en&star=QM-02). Under **Reading notes → Related concepts**, follow **Ground-state energy** to `DF-05.1`. See how the same physical quantity appears in another folio. Concept definitions and explanations carry separate review labels.

To see who uses a result, open [`MB-05.1`](https://atlas-coelestis.stream/?lang=en&star=MB-05.1). Choose **Trace references → Numbered proofs citing this directly** to find the natural-orbitals proof `MB-06.1`. These links come from Lean proof terms. The chart’s curated prerequisites suggest a reading order.

</details>

<details>
<summary>Open the folio and compare the statement, tests and upstream proof</summary>

![The Rayleigh–Ritz manuscript with the formula and Lean source on facing pages](docs/assets/folio-en.jpg)

This is the finite-dimensional Rayleigh–Ritz variational principle. Compare the [statement](CoelestisStatements/QuantumFoundations/Variational.lean), [tests](CoelestisTest/QuantumFoundations/Variational.lean) and [proof](Coelestis/QuantumFoundations/Variational.lean). The local proof identifies [FormalChem’s minimum eigenvalue](vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean) with an infimum and reuses the upstream result. The catalogue credits that contribution as a `wrapper`.

What do the [molecular orbitals of the hydrogen molecular ion](catalog/11_Bonding.toml) and the [Hartree–Fock equations](catalog/03_MeanField.toml) have in common? In **The Celestial Atlas → Gemini**, choose `CB-01` and `MF-02`. Read the folios side by side, then switch to [Genealogy](docs/assets/pair-en.jpg). Both paths in the hand-curated catalogue lead to the same inequality, `QM-02`.

</details>

<details>
<summary>Can the quotient drop below the lowest eigenvalue while the spectrum stays fixed?</summary>

In the [`QM-02` folio](https://atlas-coelestis.stream/?lang=en&star=QM-02), open **Experimentum**, set the trial angle to 45°, and switch to **Quid Si**. Uncheck **Hermiticity** while keeping **Nonzero state** active.

Fix the unit vector $\psi=(1,1)/\sqrt{2}$. With $H=\mathrm{diag}(0,1)$ we get $H\psi=(0,1)/\sqrt{2}$ and a quotient of ½. Replace the upper-right zero by −2. The matrix remains upper triangular with eigenvalues 0 and 1. Now $H\psi=(-2,1)/\sqrt{2}$ and the quotient is −½.

In [`rayleigh_ritz`](Coelestis/QuantumFoundations/Variational.lean#L26-L31), `hψ` requires a nonzero state and `hH` requires a Hermitian matrix. The second matrix fails `hH`. Dropping Hermiticity can invalidate the bound.

Read [`rayleigh_ritz_attained`](Coelestis/QuantumFoundations/Variational.lean#L33-L41) next. The first theorem bounds the quotient for every nonzero state. The second proves that some unit vector attains that bound.

</details>

<a id="almanac"></a>

<img src="docs/assets/chapter-3.svg" width="100%" alt="">

## III  ·  The Celestial Almanac

In the [family view](docs/assets/annual-en.jpg), some lights travel upstream. A star’s date comes from its earliest cited publication, whereas light flows from a logical prerequisite to the theory that builds upon it. Scientific discovery rarely unfolds in axiomatic order: a textbook codifying a foundational principle may appear decades after the papers that first put it to work. The Almanac lets you read both the river of historical time and the directed graph of deduction side by side.

<details>
<summary>Open the plate and trace the dates and connections from 1913</summary>

![The Celestial Almanac places SS-01 at the year of its cited publications, 1913](docs/assets/river-en.jpg)

Start in [1913 with `SS-01`](https://atlas-coelestis.stream/?lang=en&star=SS-01&space=almanac). Along the river, equal distances represent equal spans of time. Choose **Play by year** to linger equally over each year with a cited publication, even in the sparsely documented early years.

When did a theory enter the atlas? Open [Project history](docs/assets/history-en.jpg). **Two chronologies** places publication dates beside catalogue records. **Editions** lets you compare revisions and export a plate.

The [catalogue](catalog/) records dependencies, generalizations, approximations and equivalences by hand. The [graph tools](scripts/graph.py) trace these relationships. In **Bibliotheca → Lean proof room**, [Within a proof](site/README.md#at-the-desk) follows a different set of connections. Its [offline snapshots](scripts/export_interior.py) reach up to two layers into the theorem and axiom references of selected Lean proof terms.

</details>

<a id="evidence"></a>

<img src="docs/assets/chapter-4.svg" width="100%" alt="">

## IV  ·  Catalogue progress

<!-- catalogue-counts -->

![Catalogue 2674, Local 1982, Imported 619, Pending 73, Full coverage 510, Partial coverage 109, Statement only 0](docs/assets/progress-en.svg?v=2674-1982-619-73-510-109-0)

**Recorded human reviews** · 0 local statements · 0 numbered propositions.

<details>
<summary>Explore the database counts and how to read them</summary>

| Catalogue | Local | Imported | Pending |
|:---:|:---:|:---:|:---:|
| **2674** | **1982** | **619** | **73** |

| Imported entries | Count |
|---|---:|
| Full coverage | 510 |
| Partial coverage | 109 |
| Statement only | 0 |

Pending entries include 0 awaiting work, 0 with source ports pending verification, 2 with drafts pending verification, 71 with partial local proofs, 0 with local statements only and 0 disputed entries.

Of these imports, **7** have upstream statements and local extensions, counted by coverage above.

Each catalogue ID counts once. Local `proved` entries name **8913 distinct Lean theorems**. An entry may cite several declarations or libraries. Some upstream references identify only a file or module, so the total number of distinct theorems across all sources is unknown.

The catalogue cites **1635 [bibliographic records](catalog/refs/)**, counted by citation key. Each recorded dependency, generalization, approximation or equivalence counts as one link. Of **488 [bilingual explanations](catalog/explain/)**, **0** have a recorded review. Explanations and formal statements are reviewed separately.

Numbered mappings include **11590 theorems or lemmas** and **5 statement-only Prop definitions**. One entry may have several propositions. Indexing a conditional or partial result does not establish the full theory.

The [proof snapshot](site/README.md#proof-snapshot) contains **11590 distinct numbered Lean declarations** and **7583 direct references** between them. Each ordered pair counts once. The [bilingual glossary](concepts/) contains **15 concepts**, of which **0** have an independent review record.

</details>

<!-- /catalogue-counts -->

Each star carries a permanent [catalogue ID](catalog/) for a theory or result in a stated setting. Proof coverage is measured within that setting, while human review of the statement is tracked separately.

<details>
<summary>How do I interpret the counts, proof statuses and edges?</summary>

In the [solid-state catalogue](catalog/48_SolidState.toml#L10-L13), the edge from `SS-01` to `SS-04` suggests a reading order. The `imported` status of `SS-04` points to the proof of Bloch’s theorem for a finite periodic lattice in `lean_dft`.

| `status` | What to inspect |
|---|---|
| `port-pending` | [Upstream source](docs/provenance.md#drafts) is in the repository. Atlas verification and admission are pending. |
| `proof-written` | A [local draft](docs/provenance.md#drafts) exists for a specified scope. Verification or admission is pending. |
| `proved-partial` | Follow the numbered links to proved special cases or intermediate results. The full target remains open in Atlas. |
| `todo` · `stated` | Work is pending or a statement exists. A `sorry` in a statement file is a placeholder. |
| `imported-statement` · `imported-partial` | Follow `from` to see whether the source states the claim or proves part of it. |
| `imported-improved` · ✦ Imported & extended | [Atlas extensions](docs/provenance.md#extensions) add scientific results to an upstream proof. Check `coverage` for remaining gaps and follow `extensions` to the credited Lean declarations. |
| `imported` | Check the upstream theorem’s assumptions and scope against your application. |
| `proved` | `by` credits the local proof model. `contribution` distinguishes direct proofs, derivations, wrappers and earlier work. |
| `disputed` | Read the concern recorded in `note` first. |

Each imported source retains its library credit. Where a file needed a local fix, [the porting credits](catalog/ports/fixes.toml) identify the model when known. A compatibility edit can leave the mathematical result unchanged.

Lean’s kernel guarantees that a proof establishes the formal statement as written. Independently of `status`, the optional `fidelity` field records whether that statement captures the full named theory (`faithful`), a narrower named regime (`labelled-version`), or an intermediate step assuming a physical input (`key-step-assumed`). A local build and an unsandboxed comparator run are development checks. Linux sandbox admission requires the sandboxed comparator gate, and whether the statement faithfully captures the physical theory requires the original literature and a recorded human review in `reviewed`.

The last three dials add up to the catalogue total. Local proofs include wrappers and earlier work. An entry credited to a local proof stays in that category even when it cites upstream work. The bar divides imported entries by coverage. Human review is recorded separately in `reviewed`. Run `bash scripts/check.sh` to refresh both editions. See [provenance](docs/provenance.md), the [survey](docs/generated/census.md) and the [library list](docs/generated/libraries.md).

</details>

**What does a citation establish?** Open a source in the manuscript to see the passage and its scope. In the library, filter the bibliography by [seven citation roles](literature/README.md). A paper may pose the question that a later Lean proof answers.

### Sources of formalized results

We start from a scientific proposition and select the Lean files that establish it, together with their required dependencies. We preserve attribution, licences, pinned revisions and porting notes.

The [GitHub candidate screen](census/survey/screen-merged.csv) tracks import progress. Each repository counts once across disciplines. An indexed repository has at least one theory linked in the catalogue. Among unindexed repositories, we count those marked `review` in at least one discipline. Some others are on hold or excluded.

The [complete list of Lean libraries used by Atlas](census/survey/used-libraries.csv) is exported from this screen with source links, recorded licences and exact commits. Supplemental rows cover libraries such as Mathlib that the search missed. Only search hits enter the survey counts.

The [GitHub survey](scripts/survey/README-sweep.md) follows public Lean work in chemistry, physics (including quantum computing) and materials science. Before a result joins the atlas, we check the exact statement, its source and the licence.

We propose weekly release checks and a monthly full search. Neither is scheduled yet. A [local refresh](scripts/survey/README-sweep.md#repeatable-runs) can show what has entered the catalogue since the last search, even offline.

<details>
<summary>Show the top 20 sources by scientific propositions</summary>

Each active proposition ID counts once toward its recorded source. The table separates theorems and lemmas from statements without proofs. Sources are ranked by total propositions, then alphabetically. Retired IDs and unnumbered helpers are excluded. A source may contribute a single Lean file. The [library register](docs/generated/libraries.md) preserves source links, licences and versions. See the [porting notes](docs/imports.md) and [licence records](docs/generated/source-licenses.md).

<!-- library-shelf -->

**[GitHub survey](census/survey/screen-merged.csv)** · found 1916, indexed 256, unindexed 1660, of those marked review 3

![Top 20 sources by numbered scientific propositions](docs/assets/libraries-en.svg?v=1916-256-1660-3-1413)

| Source | How | Propositions | theorems / lemmas | statements only | Fields |
|:--|:--|--:|--:|--:|--:|
| [FormalChem](https://github.com/FormalChem/FormalChem) | local files | **331** | 326 | 5 | 23 |
| [physlib](https://github.com/leanprover-community/physlib) | local files | **274** | 274 | 0 | 18 |
| [lean_dft](https://github.com/hyllios/lean_dft) | local files | **267** | 267 | 0 | 15 |
| [stoodfast-lean](https://github.com/mark-hallam/stoodfast-lean) | local files | **136** | 136 | 0 | 20 |
| [fqchem](https://github.com/the-matter-lab/fqchem) | local files | **48** | 48 | 0 | 11 |
| [Lightlike](https://github.com/LightLikeProject/lightlike) | local files | **45** | 45 | 0 | 3 |
| [crnt-lean](https://github.com/marpaia/crnt-lean) | local files | **41** | 41 | 0 | 2 |
| [LeanCondensedMatter](https://github.com/naoki-cpp/LeanCondensedMatter) | local files | **36** | 36 | 0 | 11 |
| [lean-mechanics](https://github.com/raphos-com/lean-mechanics) | local files | **32** | 32 | 0 | 6 |
| [GravBootstrap](https://github.com/tin0d0/grav-smatrix-bootstrap-lean) | local files | **24** | 24 | 0 | 1 |
| [CutCellSymmetry](https://github.com/Fastaxx/cutcell-symmetry-lean) | local files | **23** | 23 | 0 | 1 |
| [Ripple](https://github.com/zinan-huang/Ripple) | local files | **23** | 23 | 0 | 1 |
| [AxQMLib](https://github.com/Axiomatic-AI/AxQMLib) | local files | **20** | 20 | 0 | 4 |
| [openmaterials-ai](https://github.com/openmaterials-ai/openmaterials-ai) | local files | **20** | 20 | 0 | 5 |
| [CrooksJarzynskiLean](https://github.com/kiyo-e/CrooksJarzynskiLean) | local files | **19** | 19 | 0 | 2 |
| [crystallographic-restriction](https://github.com/JD-Jones-ASES/crystallographic-restriction-lean) | local files | **17** | 17 | 0 | 1 |
| [Englib](https://github.com/englib-community/Englib) | local files | **16** | 16 | 0 | 4 |
| [hilbert6](https://github.com/hilbert6/hilbert6) | local files | **15** | 15 | 0 | 2 |
| [LeanSolid](https://github.com/AI4Solid/LeanSolid) | local files | **13** | 13 | 0 | 1 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Lake require | **13** | 13 | 0 | 5 |

<!-- /library-shelf -->

</details>

<img src="docs/assets/chapter-5.svg" width="100%" alt="">

## V  ·  The Art of Formalization

A library passes on the books it holds. What would it take to pass on the craft of writing them?

[**atlas-lean**](skills/atlas-lean/) is an **Agent Skill** for formalizing the physical sciences in Lean. Its instructions and scripts guide AI agents as they help researchers examine physical assumptions, write Lean proofs, check declarations and prepare catalogue entries.

The companion bilingual guide opens with a question in the margin of a proof. *If the energy has a lower bound, can any state attain it?* Two short Lean declarations show exactly where the second claim begins.

[Read the field guide](skills/atlas-lean/README.md) · [Read the skill instructions (SKILL.md)](skills/atlas-lean/SKILL.md) · [Visit the Study](https://atlas-coelestis.stream/?space=study&lang=en)

For existing proofs, [**atlas-lean-maintenance**](skills/atlas-lean-maintenance/README.md) helps researchers check assumptions, trace reuse and connections between theories, assess the impact of changes and prepare questions for expert review. It defaults to a read-only audit.

<details>
<summary><strong>Install and invoke atlas-lean · Codex / Claude Code</strong></summary>

**Install from GitHub** · Use the [Skills CLI](https://github.com/vercel-labs/skills) with Node.js and npx to install in your personal skills directories. For one client, keep only `codex` or `claude-code` after `-a`.

```sh
npx skills add sherrylixuecheng/atlas-coelestis --skill atlas-lean -g -a codex claude-code --copy
```

Install the maintenance skill from the checkout root. Invoke it with `$atlas-lean-maintenance` in Codex or `/atlas-lean-maintenance` in Claude Code. Try “Trace the theories citing QM-06.1 and check how each uses the nondegeneracy assumption.”

```sh
npx skills add ./skills/atlas-lean-maintenance -g -a codex claude-code --copy
```

The command installs the skill only. Start your client at the root of a local Atlas Coelestis checkout. The reading exercise needs no Lean build. For proof checks, follow the [toolchain setup](docs/setup.md).

**[Codex](https://developers.openai.com/codex/skills/)**

```text
$atlas-lean Compare the two Lean statements in QuantumFoundations/Variational. Which one proves that the bound is attained? Identify the quantifier. Read only, without compiling or editing files.
```

**[Claude Code](https://code.claude.com/docs/en/skills)**

```text
/atlas-lean Compare the two Lean statements in QuantumFoundations/Variational. Which one proves that the bound is attained? Identify the quantifier. Read only, without compiling or editing files.
```

Check the answer against the [original statements](CoelestisStatements/QuantumFoundations/Variational.lean). In the second one, `rayleigh_ritz_attained`, the quantifier `∃ ψ` introduces a normalized state that attains the bound.

</details>

> *I’m an idealist in the physical world.*<br>
> I believe in beauty, in order, and in connections no one has yet put into words.<br>
> — Lixue Cheng, founder of Atlas Coelestis

## Standing on other shores

No observatory is built on a single island. Atlas Coelestis owes its foundations to the authors of open projects who entrusted their mathematics, code, and patience to strangers.

[Mathlib](https://github.com/leanprover-community/mathlib4) supplies much of our shared mathematical language. [FormalChem](vendor/FormalChem/), [lean_dft](vendor/lean_dft/), [Physlib](vendor/physlib/), and many sibling libraries have already formalized results that this atlas can connect, cross-reference, and illuminate. Our separation between a reviewed statement and its machine-checked proof also draws inspiration from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and Lean’s comparator.

The [library survey](docs/generated/libraries.md) is an invitation to explore those neighboring shores. Both the [import notes](docs/imports.md) and individual catalogue entries preserve upstream revisions, licences, and porting changes—follow them back to the people behind every theorem.

<a id="build"></a>

## Build and contribute

An atlas grows by careful hands. Clarifying a hypothesis, verifying a bibliographic reference, surfacing an existing formalization, reviewing a statement against its source paper, or closing a `sorry` in Lean—each contribution sharpens the chart.

Read the [contributing guide](CONTRIBUTING.md) or browse the [documentation index](docs/README.md) to find a place to begin.

<details>
<summary>Set up Lean, build the project and check the catalogue</summary>

The project uses Lean and Mathlib `v4.37.0-rc2` and Python 3.11 or later. Allow **76–90 GiB** of free disk space for a full `.lake/` build cache. See [setup](docs/setup.md) for prerequisites.

```bash
lake exe cache get
lake build && lake build CoelestisShared
python3 scripts/check_catalog.py
python3 scripts/graph.py ready
```

The first Lean build can take considerable time. The [contribution guide](CONTRIBUTING.md) describes statement review, proof admission and the checks for each kind of change. The [import notes](docs/imports.md) document third-party work and its licences.

</details>

## Citation

If you use **Atlas Coelestis** in your research or teaching, please cite this repository (also available via GitHub’s **Cite this repository** button from [CITATION.cff](CITATION.cff)):

```bibtex
@software{cheng2026atlascoelestis,
  author  = {Cheng, Lixue},
  title   = {{Atlas Coelestis}: A formal knowledge graph for research and education in the physical sciences},
  year    = {2026},
  url     = {https://github.com/sherrylixuecheng/atlas-coelestis},
  note    = {Interactive star chart at https://atlas-coelestis.stream}
}
```

When referencing a specific theory or imported proof indexed in the atlas, please also cite the original scientific papers and upstream Lean libraries recorded in that entry and [docs/imports.md](docs/imports.md).

## License

Atlas Coelestis is licensed under [Apache-2.0](LICENSE). Vendored projects retain their own licences and attribution.

<p align="center">
  <img src="docs/assets/ex-libris.svg" width="440" alt="Ex Libris · Atlas Coelestis">
</p>
