<div align="center">

# Atlas Coelestis

<img src="docs/assets/atlas-coelestis-lean.png" width="360" alt="A golden crescent with a crystal lattice. Stardust trails from := by into the night sky.">

*The universe is a proof in progress.*

[中文](README.zh-CN.md) · [The catalogue](catalog/) · [Star map](site/README.md) · [Roadmap](ROADMAP.md) · [Design notes](docs/visual-identity.md) · [Visual design system](docs/visual-design-system.md)

</div>

---

> *omnis ut est igitur per se natura duabus*<br>
> *constitit in rebus; nam corpora sunt et inane …*<br>
> — Lucretius, [*De rerum natura*, I.419–420](https://la.wikisource.org/wiki/De_rerum_natura_%28Titus_Lucretius_Carus%29/Liber_I)

Lucretius imagined nature as bodies and the void in which they move. Centuries later, Galileo wrote of the universe as a great book “written in the language of mathematics” in [*The Assayer*](https://w2.inters.org/Galilei-book-of-nature). Atlas Coelestis begins with a desire to read carefully: to follow mathematical ideas through the sciences of matter, and to make the steps of an argument open to inspection. These historical images inspire the project, while the physical theories we study rest on their own assumptions and evidence.

Theories are not islands. A result in quantum chemistry may rest on linear algebra; a statement about reactions may lead us toward thermodynamics. Atlas Coelestis is an attempt to chart these connections: to collect theories of the material world, make their assumptions visible, and give their mathematical arguments a precise form.

The name borrows from the tradition of celestial atlases. Here, the stars are ideas, the constellations are fields of inquiry, and the lines between them are relationships we must take care to understand. Lean is our present instrument for checking proofs; the catalogue is intended to remain independent of any one formal language.

On the crescent above, a small crystal lattice recalls the matter we study. The inscription `:= by` opens a tactic proof in Lean. Its trail of stardust gestures toward the work still ahead, one definition and one proof at a time. The universe is a proof in progress is our invitation to explore, not a claim that nature itself is a mathematical proof.

## The atlas today

This is an early-stage formalization project, beginning with theoretical chemistry and reaching outward toward general chemistry, physics, and materials science. All 55 directions now have a catalogue, 662 theories in all; most are still to be formalized. The [roadmap](ROADMAP.md) describes the intended directions; a direction in the roadmap or catalogue is **not** necessarily a completed formalization.

- [`catalog/`](catalog/) records theories, their mathematical settings, formalization status, and links to other theories. Authors, years and links remain drafts until they are checked.
- [`scripts/graph.py`](scripts/graph.py) reads those links as a typed knowledge graph. A theory may *depend* on another, *generalize* it, *approximate* it, or be *equivalent* to it. The script checks that the derivation order has no cycles, traces what a theory rests on and what grows from it, and lists the theories whose prerequisites are already formalized.
- [`Coelestis/`](Coelestis/) contains the project's Lean modules. As one concrete example, [the DMET bath-dimension bound](Coelestis/Embedding/BathDimension.lean) proves a finite-dimensional result under explicit Hermitian and idempotence assumptions.
- [`CoelestisStatements/`](CoelestisStatements/) holds the statements reviewed by people, and [`CoelestisTest/`](CoelestisTest/) their tests. A proof in `Coelestis/` is admitted when `lake comparator` confirms it proves exactly the reviewed statement; [`AGENTS.md`](AGENTS.md) describes the workflow. [The variational principle](Coelestis/QuantumFoundations/Variational.lean) (QM-02) is a wrapper over FormalChem.
- [`docs/census.md`](docs/census.md) surveys existing Lean work across the sciences of matter, direction by direction, and [`docs/libraries.md`](docs/libraries.md) turns it into an import list: 123 libraries with licence, Lean version, priority and import plan.
- [`vendor/FormalChem/`](vendor/FormalChem/) contains the vendored and ported FormalChem sources. The catalogue also points to external work such as lean_dft, which has **not** yet been vendored here. See [import notes](docs/imports.md) for provenance and limitations.
- [`ROADMAP.md`](ROADMAP.md) organizes the three fields around eight shared directions; [`docs/design.md`](docs/design.md) sets out the technical route (in Chinese).

The [provenance guide](docs/provenance.md) distinguishes proof coverage, local contributions and unchanged or modified upstream files. A local proof can wrap an existing theorem or come from an earlier project. An `imported` entry is a catalogue claim about a source, not a guarantee that its code is present in this repository or that every version of a physical theory has been proved. Read the linked source and its hypotheses. Mathematical proofs are conditional on their stated assumptions; they do not by themselves establish that a physical model describes nature.

## Explore the sky

[Open the map locally](site/README.md), turn the brass rim and zoom into a constellation. Search for `QM-02`, the Rayleigh–Ritz variational principle. From this single star, paths lead into valence bond theory, self-consistent fields and density functional theory.

![The Celestial Almanac, showing branches of the Rayleigh–Ritz variational principle](docs/assets/almanac-en.png)

- **The Celestial Almanac** lays these branches along a winding river of stars. Choose **Branches** to follow another theory or **All entries** to browse by year. Dates mark the earliest publication cited for each entry. Light travels from prerequisites to dependents. Neither establishes historical priority.
- **Genesis, Chronos and Veritas** let you trace prerequisites one layer at a time, move through the bibliography by year, or find local wrappers, upstream proofs and open work.
- **The manuscript and source reader** take you from a formula to a complete Lean file where available. Choose **Open book** to turn the pages and inspect the sources. [QM-02](Coelestis/QuantumFoundations/Variational.lean) wraps a FormalChem result. The [EM-02 bath-dimension bound](Coelestis/Embedding/BathDimension.lean) comes from an earlier project.
- **The compass** offers an unread star, a route between two theories and a commemorative chart to download. Bookmark stars to draw a constellation of your own. Favorites and reading history stay in your browser.

Each constellation represents a research direction, each star a theory. Quantum foundations sit between Chemistry and Physics, condensed matter between Physics and Materials science. All three fields lead to the same constellation of statistical mechanics near the centre. Each constellation appears just once.

The [roadmap](ROADMAP.md) opens with eight shared directions and retains all 55 direction numbers. Physics (32–47) and materials science (48–55) have 55 and 32 searchable topics in fundamental science, respectively. Try “superconductivity” or “spinodal decomposition”. Topics help you navigate. Only catalogue entries appear as stars. Dotted circles mark directions awaiting catalogues.

Solid lines sketch the constellations. Select a star to see dashed lines for the links recorded in the catalogue. `python3 scripts/graph.py export OUT` writes the same graph as JSON for graph tools. A future layer extracted from Lean could show which definitions and theorems each proof actually uses, kept apart from the curated links.

## Build and explore

The project pins Lean and Mathlib to `v4.37.0-rc2`. Python **3.11 or later** is needed for the scripts (`tomllib`); they use no third-party packages. [Requirements and setup](docs/setup.md) lists everything else, and `scripts/doctor.sh` checks this machine. From the repository root:

```bash
lake exe cache get
lake build
python3 scripts/check_catalog.py
python3 scripts/graph.py ready  # theories whose prerequisites are formalized
scripts/check.sh --lean        # everything CI checks
```

The first build of the vendored FormalChem may take considerable time. For the catalogue schema and imported sources, see [the import notes](docs/imports.md) and the checker in [`scripts/`](scripts/).

## License and attribution

The project is licensed under [Apache-2.0](LICENSE). Vendored work retains its own licence and attribution files; see [FormalChem](vendor/FormalChem/) and [the import notes](docs/imports.md).
