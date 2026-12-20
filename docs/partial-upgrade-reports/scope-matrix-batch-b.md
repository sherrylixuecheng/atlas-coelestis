# Batch B scope freeze and coverage matrix

Date checked: 2026-12-20. This report freezes an auditable finite or conditional scope for BS-20, GR-27, AC-16 and MR-15. It records the current statement, proof and test artifacts. It does not promote any parent catalogue entry or substitute for targeted builds, comparator runs, scientific review or source verification.

## BS-20 · Nielsen–Martin stress

### Frozen scope

The closed candidate is the finite-dimensional directional Hellmann–Feynman stress result on a fixed finite-dimensional complex Hilbert space. `H` is an explicit local `C²` family of bounded self-adjoint operators, `Ev` is a continuous eigenvalue branch, the selected level has a uniform positive isolation gap, and the normalized eigenvector is supplied at zero strain. The theorem gives directional strain derivatives, symmetric tensor components, trace and pressure identities, and the dilation/virial corollaries when the isotropic Hamiltonian derivative is supplied as a hypothesis. The periodic-ring and finite-mode files are separate discrete model descendants.

This scope does not construct the periodic many-electron Hamiltonian, unbounded domains, coordinate-scaled/Ewald operators, thermodynamic limit, general occupancy, finite-temperature stress, or Pulay stress. Homogeneity and virial scaling are explicit model assumptions.

| Component | Proposition(s) / declaration(s) | Lean files | Status | Gap or upgrade gate |
|---|---|---|---|---|
| Finite-dimensional statement | BS-26.1–BS-26.17, including `nm_hellmann_feynman_local`, `nm_stress_theorem`, tensor/trace/pressure and dilation results | `CoelestisStatements/SolidElectronic/QuantumStress.lean` | statement present | Freeze child boundary and distinguish arbitrary isolated level from ground-state specialization |
| Proof | Same declarations, including `nm_stress_theorem`, `nm_stress_tensor_component`, `nm_stress_trace`, `nm_pressure_virial`, `nm_dilation_pressure` | `Coelestis/SolidElectronic/QuantumStress.lean` | proof present | Targeted build, permitted-axiom audit and comparator receipt pending |
| Hypothesis/non-vacuity and known answers | one-dimensional complex-operator dilation and strain toys, unit-strain values and virial checks | `CoelestisTest/SolidElectronic/QuantumStress.lean` | test present | Add one assembled child-level test if a new child declaration is registered |
| Variational fixed-domain branch | `form_domain_stress` declarations | `CoelestisStatements/SolidElectronic/FormDomainStress.lean`; `Coelestis/SolidElectronic/FormDomainStress.lean`; `CoelestisTest/SolidElectronic/FormDomainStress.lean` | present | Keep minimization and differentiability as explicit assumptions |
| Discrete descendants | BS-29.1–BS-29.2 periodic ring; BS-55.1–BS-55.2 finite-mode dilation/virial | corresponding `PeriodicRingStress.lean` and `PeriodicDilationVirial.lean` files under statement/proof/test trees | present | Do not treat either discrete model as the continuum parent |

**Upgrade threshold:** a versioned finite-dimensional child can be considered scope-closed only after the exact proposition set is registered without duplicating BS-26, all declarations have statement/proof/test builds, comparator and axiom checks pass, and the catalogue records the exclusions above. BS-20 itself remains `proved-partial` while the continuum sectors are absent.

## GR-27 · Hawking area theorem

### Frozen scope

The closed candidate is a prescribed-horizon transport theorem. Two measurable generator-label spaces carry supplied cut measures and supplied integrable densities. The old-generator density obeys an explicit almost-everywhere transport inequality and the new-generator density is nonnegative. The conclusion is monotonicity of the later-cut area integral, with equality rigidity and strictness under positive old growth or positive new-generator mass. Chart and clock variants additionally assume supplied injective charts or a continuous monotone generator clock.

This scope does not derive an event horizon from strong asymptotic predictability, construct null cuts or joining generators from spacetime geometry, derive area Jacobians/densities, or derive the transport laws from Einstein equations, the null energy condition or Raychaudhuri. It is a conditional model theorem, not the full global Hawking theorem.

| Component | Proposition(s) / declaration(s) | Lean files | Status | Gap or upgrade gate |
|---|---|---|---|---|
| Prescribed transport statement | `prescribed_horizon_transport_area` | `CoelestisStatements/GeneralRelativity/PrescribedHorizonTransport.lean` | statement present | Review exact measure/density hypotheses and equality convention |
| Prescribed transport proof | `prescribed_horizon_transport_area` | `Coelestis/GeneralRelativity/PrescribedHorizonTransport.lean` | proof present | Targeted build, comparator and axiom checks pending |
| Restricted measure assembly | `null_cut_restricted_area_assembly`, `null_cut_area_assembly_with_new_generators`, `null_cut_area_assembly_rigidity` | `CoelestisStatements/GeneralRelativity/NullCutAreaAssembly.lean`; `Coelestis/GeneralRelativity/NullCutAreaAssembly.lean` | statement/proof present | Current files are concurrent worktree artifacts. Review declaration by declaration before any catalogue promotion |
| Equality and strictness | `null_cut_area_eq_iff_ae`, strict old/new cohort lemmas | `NullCutAreaEquality.lean`, `NullCutAreaAssembly.lean` under statement/proof trees | present | Verify integrability and positivity assumptions are not hidden |
| Chart/clock bridges | chart parent assembly and strictness, global clock transport monotonicity; GR-55.1–GR-55.2 | `NullCutChartJacobian.lean`, `NullCutClockCoordinates.lean`, `NullCutAreaAssembly.lean` under statement/proof/test trees | present/conditional | Supplied chart, clock and transport laws remain assumptions |
| Tests | restricted assembly and witness checks, including a zero-gain Dirac-measure case | `CoelestisTest/GeneralRelativity/NullCutAreaAssembly.lean` and related null-cut tests | test present | Targeted build and comparator receipt pending |

**Upgrade threshold:** register a distinct conditional child with all assembly declarations and explicit source/assumption notes, then pass statement/proof/test builds and comparator checks. Keep GR-27 `proved-partial` unless the spacetime-to-transport construction is separately formalized.

## AC-16 · Bondi accretion

### Frozen scope

The closed candidate is a fixed-parameter transonic profile model. In the isothermal route, positive constants and a supplied differentiable positive density/velocity profile satisfy continuity, Bernoulli and regular sonic-crossing hypotheses. In the polytropic route, fix `1 < γ < 5/3` and use the supplied normalized Mach profile/Bernoulli relation. The conclusions are the sonic radius and speed, sonic density relation, and the Bondi mass-flux formula. The normalized global branch results provide a unique positive Mach root at each positive normalized radius under their stated assumptions.

This scope does not prove existence or uniqueness of global physical density/velocity fields from the original boundary-value problem, far-field matching, the `γ = 5/3` endpoint, radiation feedback, Bondi–Hoyle–Lyttleton motion, or relativistic accretion. Smooth profile and physical normalization are inputs to the conditional assembly.

| Component | Proposition(s) / declaration(s) | Lean files | Status | Gap or upgrade gate |
|---|---|---|---|---|
| Isothermal local relations | AC-25.1–AC-25.7, including wind equation, sonic crossing, density and mass flux | `CoelestisStatements/Astrophysics/BondiAccretion.lean`; `Coelestis/Astrophysics/BondiAccretion.lean` | statement/proof present | Assemble a parent-facing child without hiding profile hypotheses |
| Polytropic local relations | AC-27.1–AC-27.2 and AC-39.1 | `BondiPolytropic.lean` under statement/proof trees | proof present | Keep `1 < γ < 5/3` explicit and exclude endpoint |
| Normalized profile | AC-31.1–AC-31.2, `bondi_polytropic_mach_unique`, `bondi_polytropic_mach_bernoulli` | `BondiPolytropicGlobalBranch.lean`, `BondiTransonicProfiles.lean` under statement/proof trees | proof present | This is a dimensionless profile theorem, not physical-field reconstruction |
| Physical reconstruction interface | AC-16.8–AC-16.9, `bondi_reconstruction_continuity`, `bondi_global_solution_exists_unique` | `BondiPhysicalFields.lean`, `BondiGlobalBranchAssembly.lean` under statement/proof trees | conditional interface present | Existence/uniqueness assumptions remain explicit and need child-level review |
| Tests | isothermal witnesses and known sonic answers, plus selected `γ = 4/3` branch test | `CoelestisTest/Astrophysics/BondiAccretion.lean`, `BondiPolytropicGlobalBranch.lean` | test present | Add a test for the chosen assembled conditional child |

**Upgrade threshold:** choose one fixed route, preferably isothermal or `1 < γ < 5/3`, register a child with a supplied smooth transonic profile and normalization, and pass targeted builds, comparator and axiom checks. Keep AC-16 `proved-partial` because global physical existence, uniqueness and matching remain unproved.

## MR-15 · Shockley–Queisser limit

### Frozen scope

The closed candidate is an assumption-based radiative diode model. Positive source/cell temperatures and Planck-tail flux data are supplied, with step absorptance, radiative recombination only, and diode current represented by `G − D (e^v − 1)` in thermal-voltage units. The finite-cutoff route optimizes over closed bounded band-gap and voltage windows and obtains a joint maximum. Fixed-gap results give the unique positive maximum-power voltage below open circuit. Infinite-cutoff results establish convergence for each fixed positive gap and voltage, plus large-gap bounds and fixed-voltage gap derivative/stationarity under explicit FTC assumptions.

This scope does not derive photon-flux prefactors from the full device model, prove a global band-gap optimizer over unbounded domains, provide the numerical one-third efficiency value or optimal gap, or include nonradiative recombination. The finite-cutoff result is the honest scope-closed candidate. Infinite-window parent claims remain partial.

| Component | Proposition(s) / declaration(s) | Lean files | Status | Gap or upgrade gate |
|---|---|---|---|---|
| Diode voltage relations | MR-27.1–MR-27.2, `radiative_diode_voltage_relations`, `radiative_diode_optimum` | `ShockleyQueisserDiode.lean` under statement/proof trees | proof present | Check theorem signatures and optimizer domain in targeted build |
| Finite spectral-window optimization | MR-29.1, `radiative_spectral_window_optimum` | `ShockleyQueisserSpectralWindow.lean` under statement/proof trees | proof present | Assemble finite-cutoff child with explicit bounded windows and supplied positive flux factors |
| Infinite cutoff limit | MR-34.1, `spectralWindowEfficiency_tendsto` and Planck-tail integrability | `ShockleyQueisserInfiniteSpectrum.lean` under statement/proof trees | proof present | Limit is fixed-gap/fixed-voltage only |
| Open-circuit and large-gap tail | MR-33.1–MR-33.2 | `ShockleyQueisserOpenCircuitTail.lean` under statement/proof trees | proof present | Does not select a maximizing gap |
| Gap derivative/stationarity | MR-44.1 and two-sided derivative declarations | `ShockleyQueisserBandGapDerivative.lean`, `ShockleyQueisserTwoSidedDerivative.lean` under statement/proof trees | present | FTC and interior critical-point assumptions remain explicit |
| Restricted assembly | `shockley_queisser_restricted_assembly` | `ShockleyQueisserRestrictedAssembly.lean` under statement/proof/test trees | draft assembly present | Resolve concurrent-file signature consistency and duplicate `sq_gap_maximizer_dichotomy` before build |
| Tests | finite/fixed-gap witnesses and known optimizer checks | `CoelestisTest/MaterialsResponse/ShockleyQueisserFixedGap.lean`, `ShockleyQueisserRestrictedAssembly.lean` | test present | Targeted builds, comparator and permitted-axiom audit pending |

**Upgrade threshold:** after resolving the concurrent assembly files, verify statement/proof/test signatures, run targeted builds and comparator checks, and register a finite-cutoff bounded-window child. Keep MR-15 `proved-partial` for the original infinite-domain detailed-balance theorem.

## Common verification gate

For each proposed child, the scope is not considered admitted until the statement, proof and test files build together, `#print axioms` permits only the project-approved axioms, the local comparator accepts the proof, and catalogue/source/review records are updated. The parent entries remain `proved-partial` whenever any listed physical or geometric construction is absent.
