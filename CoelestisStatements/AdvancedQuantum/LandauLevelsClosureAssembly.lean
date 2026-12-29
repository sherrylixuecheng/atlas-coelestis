import CoelestisStatements.AdvancedQuantum.LandauLevelsAssembly
import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum
import CoelestisStatements.AdvancedQuantum.LandauTorusDegeneracy
import CoelestisStatements.AdvancedQuantum.LandauTorusRegularity
import CoelestisStatements.AdvancedQuantum.WeylOneDimensional
import CoelestisStatements.AdvancedQuantum.LandauTorusWeakCoefficient
import CoelestisStatements.AdvancedQuantum.LandauTorusCellSpectrum
import CoelestisStatements.AdvancedQuantum.LandauTorusL2Completeness
import CoelestisStatements.AdvancedQuantum.LandauTorusCellL2Basis
import CoelestisStatements.AdvancedQuantum.LandauTorusSelfAdjoint
import CoelestisStatements.AdvancedQuantum.LandauTorusEssentialSelfAdjoint
import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslationL2
import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslationGroup
import CoelestisStatements.AdvancedQuantum.LandauGaugeCovariance
import CoelestisStatements.AdvancedQuantum.LandauGaugeCoreStone
import CoelestisStatements.AdvancedQuantum.LandauPseudoMomentumCore
import CoelestisStatements.AdvancedQuantum.LandauPseudoMomentumStrongCommute
import CoelestisStatements.AdvancedQuantum.LandauLevelEigenspace
import CoelestisStatements.AdvancedQuantum.LandauCompactSupportCore
import CoelestisStatements.AdvancedQuantum.LandauLevelJointSpectral
import CoelestisStatements.AdvancedQuantum.HermiteSchwartzDensity
import CoelestisStatements.AdvancedQuantum.LandauModeSchwartzDensity

/-!
# Landau levels: closing assembly (QA-19)

Theory. Fock (1928) and Landau (1930): a spinless nonrelativistic particle of charge `e > 0` and
mass `m > 0` in the plane, in a uniform field `B > 0`, has the magnetic Schrödinger operator
`H = (Πₓ² + Π_y²)/(2m)` (QA-37 conventions: `Πₓ = −iħ∂ₓ + αeBy`, `Π_y = −iħ∂_y − (1 − α)eBx`),
self-adjoint with pure point spectrum `ħω_c(n + 1/2)`, `ω_c = eB/m`, each level infinitely
degenerate on the plane and of degeneracy `eB/h` per unit area on an integer-flux torus.

This module only imports. Every result is anchored directly in the module that proves it; there
are no wrappers. It is the comparator root that gathers, under one module:

* `LandauLevelsAssembly` (QA-19.1–.33, .35): Hermite and planar Landau bases of `L²(ℝ²)`, the
  Schwartz-core Hamiltonian, its essential self-adjointness and the closure identification.
* `LandauClosureSpectrum` (QA-19.36–.42): domain, action and spectrum (as a set) of the closure.
* Torus, integer flux `eBLxLy = 2πħN`, Landau gauge: `LandauTorusDegeneracy` (QA-19.43–.45,
  dimension `N` of every smooth level, degeneracy `eB/h` per unit area), `LandauTorusRegularity`
  (QA-19.46–.48, C² eigenfunctions), `LandauTorusWeakCoefficient` (QA-19.49–.50, coefficient-wise
  weak eigenfunctions; helper `WeylOneDimensional`), `LandauTorusCellSpectrum` (QA-19.51–.53),
  `LandauTorusL2Completeness` (QA-19.54), `LandauTorusCellL2Basis` (QA-19.55–.56),
  `LandauTorusSelfAdjoint` (QA-19.57–.58, the self-adjoint torus Hamiltonian, spectrum and
  `N`-dimensional eigenspaces), `LandauTorusEssentialSelfAdjoint` (QA-19.59–.60).
* Plane, every gauge: `LandauMagneticTranslationL2` (QA-19.61–.65) and
  `LandauMagneticTranslationGroup` (QA-19.66–.70: projective representation, the core
  `C_c^∞(ℝ²)`), `LandauGaugeCovariance` (QA-19.71–.74), `LandauGaugeCoreStone` (QA-19.75–.76),
  `LandauPseudoMomentumCore` (QA-19.77–.78), `LandauPseudoMomentumStrongCommute` (QA-19.79–.80,
  infinite degeneracy), `LandauLevelEigenspace` (QA-19.81–.84), `LandauCompactSupportCore`
  (QA-19.85–.86), `LandauLevelJointSpectral` (QA-19.87), `HermiteSchwartzDensity` (helpers) and
  `LandauModeSchwartzDensity` (QA-19.88–.89: Landau modes dense in `𝓢(ℝ²)`, tempered
  eigenfunctionals vanish off the Landau levels).

Hypotheses are those of the anchored theorems: `m, e, B > 0`, plus `Lx, Ly > 0` and the integer
flux on the torus; an auxiliary oscillator labels the planar degeneracy index.

Not covered: the spin Zeeman term and the motion along the field; the spectral measure of the
part of the pseudo-momentum in a level as a restriction of its spectral measure. Weak solutions of
`(H − E)u = 0` in `𝒟′(ℝ²)` or `L²_loc(ℝ²)` are not a spectral statement: separating
`u = e^{iky} f(x)` gives the Weber equation `−ħ²f'' + (ħk − eBx)² f = 2mE f`, which has a nonzero
entire solution for every `E ∈ ℂ`, so such solutions exist at every energy. The spectral version
is the tempered one (QA-19.89). A Lean proof of the `𝒟′` existence statement is not given here.

Catalogue id: QA-19. Assembly written by Claude Opus 5.5 medium; `LandauClosureSpectrum` is
GPT-6.2 Sol medium's module.
-/
