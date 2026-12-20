# Batch C partial-upgrade audit

**Audited IDs:** GR-27, AC-16, MR-15, CD-11, PS-11, PS-21  
**Model:** GPT-6.2 Sol medium  
**Basis:** current catalogue entries, plan scope, and checked-in statement/proof/test source files. No Lean build, comparator run, or generated snapshot was run for this audit.

## GR-27 — Hawking area theorem

**Current coverage.** The catalogue remains `proved-partial`. The checked-in `NullCut*` family supplies a restricted measure-theoretic area assembly for prescribed first/later/new cut densities, almost-everywhere monotonicity and nonnegative new-generator density, with an equality criterion. Supporting files cover generator hitting, clock coordinates, chart Jacobians, new generators, area equality/rigidity, and the restricted assembly.

**Exact gaps.** The formalization does not derive a horizon or null-cut family from an asymptotically predictable spacetime, Einstein equations, energy condition, or Raychaudhuri equation. Cut regularity, generator joining/caustics and the relation between geometric area forms and the supplied measures/densities are hypotheses. The result is therefore a transport/measure theorem, rather than the general Hawking area theorem.

**Proposed finite/conditional scope.** Register a conditional “prescribed horizon transport” version. Take measurable cut measures and integrable densities as explicit inputs, require old-density monotonicity and nonnegative density for newly joined generators, and conclude area monotonicity plus the stated equality rigidity. Keep generator-family and cut-chart hypotheses explicit.

**Upgrade recommendation.** Do not upgrade GR-27 itself to full `proved`. A versioned conditional child can be upgraded after its statement, test witness, catalogue proposition map, comparator and source/review records are closed. Retain the parent as `proved-partial` because the geometric construction and Raychaudhuri-to-transport derivation remain absent.

## AC-16 — Bondi accretion

**Current coverage.** The catalogue is `proved-partial`. Isothermal transonic relations derive the wind equation, sonic radius/speed/density, and accretion-rate formula under differentiability and sonic-crossing assumptions. Polytropic modules derive the wind and sonic relations, global normalized two-power branch for `1 < gamma < 5/3`, and a selected Mach profile with sonic slope. Tests exist for the listed modules.

**Exact gaps.** No theorem constructs the physical density/velocity fields from the reduced Mach profile with the required global regularity, positivity, continuity and far-field rest/matching conditions. The isothermal and polytropic branches are not assembled into a uniqueness theorem for the physical transonic solution. The `gamma = 5/3` endpoint, Bondi-Hoyle-Lyttleton motion, radiation feedback and relativistic accretion are outside the files.

**Proposed finite/conditional scope.** Freeze a normalized-profile version. For isothermal flow, or fixed `1 < gamma < 5/3`, assume a positive smooth transonic Mach profile satisfying the normalized Bernoulli relation and sonic slope, then prove sonic relations and the dimensionless mass-flux formula. Treat reconstruction of physical fields and far-field matching as explicit hypotheses or a separate theorem.

**Upgrade recommendation.** Upgrade only a versioned “given smooth transonic profile” child once the profile, sonic and mass-flux statements are assembled and verified. Keep AC-16 `proved-partial`; the global physical existence/uniqueness claim is still unproved.

## MR-15 — Shockley–Queisser detailed balance

**Current coverage.** The catalogue is `proved-partial`. Diode modules prove open-circuit and stationary voltage relations and unique maximum-power voltage. Spectral-window modules prove attainment on finite cutoffs and bounded gap/voltage windows. Infinite-spectrum modules establish Planck-tail limits, open-circuit bounds, vanishing large-gap power, and a restricted assembly that gives an unbounded-gap joint maximum under its model assumptions and a gap-stationarity equation for an interior maximizer.

**Exact gaps.** Photon-flux prefactors and the detailed-balance reduction are input data, not derived from the radiative cell model. The full unbounded-gap result lacks a completed optimality/characterization theorem for the maximizing band gap, and no numerical optimum or limiting efficiency is formalized. Nonradiative recombination and other cell losses are absent. The finite-cutoff theorem does not close the owner-fixed full Planck-integral scope.

**Proposed finite/conditional scope.** A finite-cutoff child may state the complete model with positive supplied source/cell flux data and compact gap/voltage windows, proving existence of a maximum and voltage stationarity. A separate conditional infinite-spectrum child may assume the Planck integrals and an interior maximizer, then conclude voltage and gap stationarity, while explicitly excluding numerical optimization and flux derivation.

**Upgrade recommendation.** Upgrade the finite-cutoff, bounded-window version if its catalogue entry and all proposition/test/comparator records are complete. Keep MR-15 `proved-partial` for the full Shockley–Queisser limit until band-gap optimality, numerical value, and the model-to-flux derivation are addressed or deliberately split into explicit conditional entries.

## CD-11 — Nagaoka one-hole ferromagnetism

**Current coverage.** The catalogue is `proved-partial`. `NagaokaOneHole` proves a Tasaki-form CAR one-hole energy comparison for finite sites and modes, site-major orbital order, symmetric nonnegative zero-diagonal hopping, nonempty fixed-population sector, and explicit site/configuration-graph connectivity. It proves real hole-gauge ground-ray uniqueness and maximal spin for the formalized fiber operator. `NagaokaCompleteGraphAssembly` discharges configuration connectivity for strictly positive hopping on every distinct site pair.

**Exact gaps.** Identification of the fiber `totalSpinSq` with the physical CAR total-spin operator is missing. Uniqueness is only for real amplitudes in the hole gauge, and vectors outside the one-hole fixed-population sector, complex phase uniqueness, general-lattice connectivity, and thermodynamic/many-hole statements are absent. The complete-positive-graph bridge remains conditional on orbital order, sector enumeration and finite hypotheses.

**Proposed finite/conditional scope.** Register a finite CAR/Tasaki child with one hole, fixed spin population, explicit orbital order, symmetric nonnegative zero-diagonal hopping and configuration connectivity as hypotheses. Register a complete-positive-graph specialization that supplies connectivity. State maximal spin only for the currently defined fiber operator unless the CAR operator identification is separately proved.

**Upgrade recommendation.** The conditional finite child is close to scope closure, but the parent must remain `proved-partial`. Upgrade after registering the assembly and complete-graph propositions, adding tests and source/provenance records, and clearly naming the fiber-spin conclusion. Do not claim the general Nagaoka theorem.

## PS-11 — Reptation

**Current coverage.** The catalogue is `proved-partial`. Fixed-tube modules formalize an absorbing walk/exit-time model, finite-horizon limit, renewal rate, and net diffusivity. `ReptationScalingAssembly` combines a prescribed exit-mean law with centered, integrable, pairwise-uncorrelated tube increments to derive an exact cubic exit-time expression and inverse-square diffusivity. Separate first-mode bounds support cubic asymptotics for a specified finite absorbing walk.

**Exact gaps.** The renewal law, Rouse curvilinear friction, Gaussian-chain reduction and independence/correlation prescriptions are assumed rather than derived from microscopic polymer dynamics. Contour-length fluctuations, constraint release, and the experimental approximately `N^3.4` relaxation law are excluded. The formalized results do not establish the original physical reptation mechanism or its regime of validity.

**Proposed finite/conditional scope.** Create a “prescribed fixed-tube renewal model” version. Explicitly define the tube clock, exit mean proportional to `N^3`, centered increment covariance, integrability and renewal assumptions, then conclude the cubic and inverse-square scaling identities. Keep the absorbing-walk finite-size theorem as a supporting proposition and state the continuum/polymer interpretation as outside scope.

**Upgrade recommendation.** Upgrade the prescribed renewal-model child after assembly and provenance checks. Keep PS-11 `proved-partial` because the dynamical derivation and experimentally observed exponent remain open.

## PS-21 — Percus–Yevick hard spheres

**Current coverage.** The catalogue is `proved-partial`. Baxter-core modules derive the cubic core direct-correlation polynomial from explicit reduced Baxter integral equations. Compressibility modules derive the rational pressure derivative, and `PercusYevickParentAssembly` joins the core formula with that derivative for `eta < 1`, positive radius, and explicit integral/direct-correlation hypotheses.

**Exact gaps.** The Ornstein–Zernike reduction, the physical hard-sphere closure and the thermodynamic identification of the compressibility route are assumptions. The virial route and equality of routes are not formalized. Other potentials, dimensions and closure-validity/error analysis are outside scope.

**Proposed finite/conditional scope.** Register a hard-sphere compressibility-route child in which the reduced Baxter equations, core polynomial and zero-wavevector compressibility identity are explicit hypotheses or definitions. Conclude the rational pressure derivative and core formula below `eta < 1`. Label the result algebraic/conditional and separate any future OZ derivation.

**Upgrade recommendation.** This is the clearest Batch C conditional upgrade candidate. Promote a versioned `PS-21-hard-sphere-compressibility-route` entry only after proposition numbering, tests, comparator and catalogue/source records are complete. Keep PS-21 `proved-partial` because closure physics and the virial route are not proved.
