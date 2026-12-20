# Source-first audit of all `proved-partial` parents

Checked 2026-12-20 from the catalogue records, local `Coelestis`/`CoelestisStatements`/`CoelestisTest` trees, `vendor`, `docs/imports.md`, and the existing partial-upgrade handoffs. No proof, catalogue, import, or generated file was changed.

## Matching levels

- **L1 exact parent match** means a local or upstream declaration has the same theorem statement and scope as the catalogue parent. None of the 87 parents reaches L1.
- **L2 exact scoped child** means local declarations match a restricted finite, conditional, or model-specific version. These are registered in `crosslist`/`draft_modules` or documented by a handoff. They are usable as child propositions, not as parent promotion.
- **L3 reference only** means an upstream theorem is relevant but has not passed proposition-level selection, licence/build/axiom checks, or has a materially different statement.

All 87 parents have L2 local candidates. Remaining gaps are the parent-level hypotheses, limits, domains, globality, or physical derivations stated in the catalogue notes. No additional vendored theorem was found that closes a parent at L1.

## Direction inventory

| Catalogue | Parents | Match | Main residual gap / source note |
|---|---|---|---|
| QuantumDynamics | QD-11 | L2 | Magnus drafts are active; convergence/global operator version open. |
| Microstructure | MK-12, MK-14, MK-15 | L2 | Active finite/model-specific assemblies; continuum/global closures open. |
| ContinuumMechanics | FL-06, FL-07, FL-20 | L2 | Stokes sphere, vorticity and remaining continuum assembly are scoped children. |
| SolidElectronic | BS-09, BS-10, BS-16, BS-20 | L2 | Finite stress/eigenbranch results only; periodic many-electron/continuum and Pulay gaps remain. |
| Astrophysics | AC-16 | L2 | Bondi normalized/transonic profile results; physical reconstruction and far-field matching open. |
| Nonequilibrium | NE-16 | L2 | Network moment/current bound assumes generator equations; Markov derivation open. |
| Plasma | PL-05, PL-06, PL-08, PL-10, PL-11, PL-12, PL-13, PL-15 | L2 | Restricted periodic, box, Hilbert, waterbag, moment and flux-function results. General domains, kinetic derivations, weak/global solutions open. |
| ClassicalMechanics | CM-14, CM-25 | L2 + L3 | Separable KAM and Moser/product results local. KAM-dev `kam_positive_measure` and `aposteriori_kam` are relevant L3 upstream candidates, not admitted. General Darboux manifold theorem open. |
| Thermodynamics | TH-35 | L2 | Cooling-work ladder drafts, quantitative third-law global statement open. |
| AMOPhysics | AM-24, AM-28, AM-29 | L2 | Restricted Sisyphus, GP lattice/positive stationary, and Fano effective-channel results. Full elimination/continuum derivations open. |
| CriticalPhenomena | CP-03, CP-05, CP-06, CP-11, CP-18, CP-19, CP-22 | L2 + L3 | Ising strip/Szego and finite critical models local. CP-03 has upstream GibbsMeasure theorem with related but non-identical hypotheses and unverified tag mapping, so L3 only. |
| QuantumFieldTheory | QF-01, QF-02, QF-03, QF-07, QF-08, QF-09, QF-11, QF-20, QF-21, QF-22, QF-24, QF-25, QF-27, QF-29, QF-31, QF-32, QF-33 | L2 | Elitzur, Källén–Lehmann, Klein–Gordon and related restricted assemblies; full QFT analytic/domain claims open. |
| GeneralRelativity | GR-14, GR-15, GR-16, GR-27 | L2 | Lovelock/null-cut/finite geometric assemblies; physical field equations, horizons and general domains open. |
| SoftMatter | PS-11, PS-13, PS-14, PS-15, PS-20, PS-21 | L2 | Fixed-tube, trial-family, finite atlas/box, and Baxter-core results. General distributions/domains and derivations open. |
| Electromagnetism | EL-10, EL-45, EL-46 | L2 | Concentrated-source and restricted boundary/field assemblies; half-space/Sommerfeld/general-domain closure open. |
| Spectroscopy | SP-13 | L2 | Finite-window Wiener–Khinchin/Kubo identities; stationary driven-dipole covariance link open. |
| SolidState | SS-03, SS-11 | L2 | Restricted lattice/Bravais cases; complete classification and continuum limits open. |
| MaterialsResponse | MR-15 | L2 | Finite-cutoff/fixed-gap Planck and diode optimization; unbounded global optimum and numerical limit open. |
| QuantumInformation | QI-125 | L2 | Stabilizer synthesis chain; parent-level generality still under active edits. |
| Surface | SF-09 | L2 | Wulff parallel-body restricted results; full Wulff construction/regularity open. |
| Elasticity | EA-14 | L2 | Eshelby finite ellipsoid model; general inclusion/domain result open. |
| CondensedMatter | CD-04, CD-07, CD-09, CD-11, CD-14, CD-20, CD-22 | L2 | Bethe/Nagaoka/Anderson/LSM/Haldane/GL restricted models; parent thermodynamic/general results open. |
| AdvancedQuantum | QA-07, QA-11, QA-15, QA-19 | L2 | Landau-level/toroidal and related finite constructions; physical domain/completeness links open. |
| ParticlePhysics | PP-10, PP-14, PP-23, PP-24 | L2 | Restricted algebraic/model results; full scattering/continuum claims open. |
| ChemicalEngineering | CE-10 | L2 | Graetz radial/finite-mode bounds; full tube eigenfunction/Nusselt limit open. |

## Existing report coverage

The handoffs `catalog-low-search-round5`, `catalog-mid-search-round5`, `classical-search-round2`, `quantum-search-round2`, `nuclear-amo-search-round3`, `materials-search-round3`, `condensed-search`, `other-search`, `relativity-astro-search-round4`, `search-partial-round6`, `chem-search-round2`, `foundations-search-round3`, `PL-11`, `PS-15`, `FL-06`, `BS-20`, `AC-16`, `GR-27`, and `MR-15` cover the inventory above. Every report records active concurrent edits for the relevant catalogue or assembly files. Therefore no candidate is currently safe to promote without a fresh clean-tree review and the normal statement/proof/test/comparator gates.
