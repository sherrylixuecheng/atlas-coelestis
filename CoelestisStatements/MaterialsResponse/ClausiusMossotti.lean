import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MR-01 · Clausius–Mossotti relation (statement)

Take one real component of the static fields in an isotropic linear dielectric in SI units.
Let `E` be the nonzero macroscopic field, `Eloc` the local field, `P` the polarization density,
`ε₀ > 0` the vacuum permittivity, and `εr` the relative permittivity. The hypotheses are the
Lorentz local-field law `Eloc = E + P/(3 ε₀)`, the induced-dipole law `P = N α Eloc` for number
density `N` and SI molecular polarizability `α`, and the macroscopic law `P = ε₀ (εr − 1) E`.
The algebra applies to real `N, α` and uses no sign restrictions on them.

Eliminating `P` and `Eloc` yields the Clausius–Mossotti ratio and proves its denominator nonzero.
The local-field law is a model input. The result covers induced polarization in this scalar model.
-/

namespace Coelestis.MaterialsResponse

/-- Clausius–Mossotti relation from the Lorentz local field and the two polarization laws. -/
theorem clausius_mossotti {N α ε₀ εr E Eloc P : ℝ}
    (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (hLocal : Eloc = E + P / (3 * ε₀))
    (hInduced : P = N * α * Eloc)
    (hMacro : P = ε₀ * (εr - 1) * E) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) := by
  sorry

/-! ## MR-01 restore: the Lorentz local field at a cubic site, derived

Added 2026-12-25 by Claude Opus 5.5 medium (host proof by GPT-6.2 Sol medium unchanged). Lorentz's
construction splits the local field at a lattice site into the macroscopic field `E`, the field
of the bound charge on the wall of a spherical cavity around the site, and the field of the
dipoles inside the cavity. The decomposition (the continuum treatment of the dipoles outside the
cavity) is an explicit hypothesis. Derived here:
* the cavity-wall field is `P/(3ε₀)` for every radius `R > 0` (iterated surface integral in
  spherical coordinates);
* the field of identical point dipoles on any cubic-symmetric finite set of simple-cubic sites
  (for example the sites inside the sphere, `latticeBall`) vanishes at the centre site;
* hence `E_loc = E + P/(3ε₀)`, and with `p = α E_loc`, `P = N p`, `P = ε₀(εᵣ − 1)E` the
  Clausius–Mossotti relation via `clausius_mossotti`. -/

section MR01Restore

open Real

/-- Outward radial unit vector `n̂(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def radialUnit (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Field at the centre of a spherical cavity of radius `R` cut out of a dielectric of uniform
polarization `P` (SI). The dielectric's outward normal on the cavity wall is `−n̂`, so the bound
surface charge is `σ = P·(−n̂)`; the charge `σ R² sin θ dθ dφ` at `R n̂` contributes the Coulomb
field `σ dA (0 − R n̂)/(4π ε₀ R³)` at the centre. Component `i`, as an iterated integral over
`θ ∈ [0, π]`, `φ ∈ [0, 2π]`. -/
noncomputable def lorentzCavityField (ε₀ R : ℝ) (P : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    (-(∑ j, P j * radialUnit θ φ j)) * (R ^ 2 * Real.sin θ) * (-(R * radialUnit θ φ i)) /
      (4 * π * ε₀ * R ^ 3)

/-- A finite set of lattice vectors with the symmetry of a cubic site: closed under reversing
any one coordinate and under exchanging any two coordinates. -/
def CubicSymmetric (S : Finset (Fin 3 → ℤ)) : Prop :=
  (∀ k : Fin 3, ∀ r ∈ S, Function.update r k (-r k) ∈ S) ∧
    (∀ k l : Fin 3, ∀ r ∈ S, r ∘ Equiv.swap k l ∈ S)

/-- Field at the origin of identical point dipoles `p` placed at the simple-cubic sites `a r`,
`r ∈ S` (SI): the dipole field `(3 (p·x) x − |x|² p)/(4π ε₀ |x|⁵)` at `x = a r`, summed. -/
noncomputable def nearDipoleField (ε₀ a : ℝ) (S : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  ∑ r ∈ S, (3 * (∑ j, p j * (a * r j)) * (a * r i) - (∑ j, (a * r j) ^ 2) * p i) /
    (4 * π * ε₀ * Real.sqrt (∑ j, (a * r j) ^ 2) ^ 5)

/-- Sites `r ≠ 0` of the simple-cubic lattice `ℤ³` inside the Lorentz sphere `|r|² ≤ L²` (in units
of the lattice constant). -/
def latticeBall (L : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L).filter
    fun r => r ≠ 0 ∧ ∑ j, r j ^ 2 ≤ (L : ℤ) ^ 2


/-- Outward unit normal of the sphere at polar angle `θ` and azimuth `φ`. -/
noncomputable def sphereNormal (θ φ : ℝ) : Fin 3 → ℝ :=
  ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- Coulomb field at the centre of a sphere carrying surface charge density `σ θ φ`:
`E_i = −(1/(4πε₀)) ∫₀^{2π} ∫₀^π σ(θ, φ) n̂_i(θ, φ) sin θ dθ dφ`
(the `R²` of the area element cancels the `1/R²` of Coulomb's law). -/
noncomputable def sphereCentreField (ε₀ : ℝ) (σ : ℝ → ℝ → ℝ) (i : Fin 3) : ℝ :=
  -(1 / (4 * π * ε₀)) *
    ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, σ θ φ * sphereNormal θ φ i * sin θ

/-- Squared length `|r|²` of a site vector. -/
def siteNormSq (r : Fin 3 → ℝ) : ℝ := ∑ j, r j ^ 2

/-- Field at the origin of a point dipole `p` at site `r` (SI):
`(3 (p·r) r − |r|² p) / (4π ε₀ |r|⁵)`. -/
noncomputable def dipoleFieldAtOrigin (ε₀ : ℝ) (p r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (3 * (∑ j, p j * r j) * r i - siteNormSq r * p i) /
    (4 * π * ε₀ * siteNormSq r ^ ((5 : ℝ) / 2))

/-- Total field at the origin of identical dipoles `p` at the sites of `S`. -/
noncomputable def nearDipoleFieldReal (ε₀ : ℝ) (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ))
    (i : Fin 3) : ℝ :=
  ∑ r ∈ S, dipoleFieldAtOrigin ε₀ p r i

/-- **Lorentz cavity field.** For `R > 0` and `ε₀ ≠ 0`, the field at the centre of the spherical
cavity is `P/(3ε₀)`, independent of the radius. -/
theorem lorentzCavityField_eq {ε₀ R : ℝ} (hε₀ : ε₀ ≠ 0) (hR : 0 < R) (P : Fin 3 → ℝ) :
    lorentzCavityField ε₀ R P = fun i => P i / (3 * ε₀) := by
  sorry

/-- **Near-field sum at a cubic site.** For a cubic-symmetric set of sites, the field at the
origin of identical dipoles vanishes. -/
theorem nearDipoleField_eq_zero {ε₀ a : ℝ} {S : Finset (Fin 3 → ℤ)} (hS : CubicSymmetric S)
    (p : Fin 3 → ℝ) : nearDipoleField ε₀ a S p = 0 := by
  sorry

/-- The lattice sites inside a sphere centred on a lattice site have cubic symmetry. -/
theorem latticeBall_cubicSymmetric (L : ℕ) : CubicSymmetric (latticeBall L) := by
  sorry

/-- **Lorentz local field at a cubic site.** If the local field is the macroscopic field plus the
field of the cavity wall (radius `R > 0`) plus the near-field sum of identical dipoles `p` over a
cubic-symmetric set of sites, then `E_loc = E + P/(3ε₀)` componentwise. -/
theorem lorentz_local_field_cubic {ε₀ a R : ℝ} {S : Finset (Fin 3 → ℤ)} (hε₀ : ε₀ ≠ 0)
    (hR : 0 < R) (hS : CubicSymmetric S) {E P p Eloc : Fin 3 → ℝ}
    (hDecomp : Eloc = E + lorentzCavityField ε₀ R P + nearDipoleField ε₀ a S p) (i : Fin 3) :
    Eloc i = E i + P i / (3 * ε₀) := by
  sorry

/-- **Clausius–Mossotti on a cubic lattice.** In the Lorentz decomposition with the cavity field
and the near-field dipole sum derived above, identical induced dipoles `p = α E_loc` at number
density `N` (`P = N p`) and the macroscopic law `P = ε₀ (εᵣ − 1) E` with some `Eᵢ ≠ 0` give
`(εᵣ − 1)/(εᵣ + 2) = N α/(3ε₀)`. -/
theorem clausius_mossotti_cubic_lattice {N α ε₀ εr a R : ℝ} {S : Finset (Fin 3 → ℤ)}
    (hVacuum : 0 < ε₀) (hR : 0 < R) (hS : CubicSymmetric S) {E P p Eloc : Fin 3 → ℝ}
    {i : Fin 3} (hField : E i ≠ 0)
    (hDecomp : Eloc = E + lorentzCavityField ε₀ R P + nearDipoleField ε₀ a S p)
    (hDipole : ∀ j, p j = α * Eloc j) (hDensity : ∀ j, P j = N * p j)
    (hMacro : ∀ j, P j = ε₀ * (εr - 1) * E j) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) := by
  sorry

end MR01Restore

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-01.2–MR-01.5 · The Lorentz local field derived for a cubic site

Lorentz's construction splits the field at a molecule into the macroscopic field `E`, the field
of the bound charge on the wall of a spherical cavity cut out around the molecule, and the field
of the point dipoles inside the cavity. This section computes the last two.

* **Cavity field (MR-01.2).** The bound charge on the cavity wall of a dielectric uniformly
  polarized along `z` is `σ = −P cos θ` (the dielectric's outward normal points into the cavity).
  Coulomb's law integrated over the sphere gives the field `(0, 0, P/(3ε₀))` at its centre,
  for every radius (the `R²` of the area element cancels the `1/R²`).
* **Near field (MR-01.3).** For any finite set of sites closed under the sign flip of each
  coordinate and under coordinate swaps (a cubic shell, or any union of them), identical point
  dipoles `p` in any direction produce zero total field at the centre.
* **Lorentz field and Clausius–Mossotti (MR-01.4, MR-01.5).** Hence `E_loc = E + P/(3ε₀)` along
  `z`, and the Clausius–Mossotti ratio follows from MR-01.1.

Version: static fields in SI units; the decomposition `E_loc = E + E_cavity + E_near` (Lorentz's
continuum treatment of the material outside the cavity) is a hypothesis; the cavity is a sphere
and the near sites have cubic point symmetry. -/

open Real

/-- **Cavity field (MR-01.2).** The bound charge `σ = −P cos θ` on the wall of a spherical cavity
in a dielectric polarized along `z` gives the field `(0, 0, P/(3ε₀))` at the centre. -/
theorem lorentz_cavity_field {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (P : ℝ) :
    sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) = ![0, 0, P / (3 * ε₀)] := by
  sorry

/-- **Near field of a cubic site (MR-01.3).** If the finite set of sites `S` is closed under
each coordinate sign flip and each coordinate swap, identical point dipoles `p` at its sites
give zero field at the origin. -/
theorem cubic_nearDipoleFieldReal_eq_zero (ε₀ : ℝ) (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ))
    (hFlip : ∀ r ∈ S, ∀ k : Fin 3, Function.update r k (-r k) ∈ S)
    (hSwap : ∀ r ∈ S, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ S) :
    nearDipoleFieldReal ε₀ p S = 0 := by
  sorry

/-- **Lorentz local field (MR-01.4).** At a cubic site, the decomposition
`E_loc = E + E_cavity + E_near` (`z` components, dielectric polarized along `z`) gives
`E_loc = E + P/(3ε₀)`. -/
theorem lorentz_local_field_cubic_real {ε₀ E P Eloc : ℝ} (hε₀ : ε₀ ≠ 0) (p : Fin 3 → ℝ)
    (S : Finset (Fin 3 → ℝ))
    (hFlip : ∀ r ∈ S, ∀ k : Fin 3, Function.update r k (-r k) ∈ S)
    (hSwap : ∀ r ∈ S, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ S)
    (hLorentz : Eloc = E + sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 2 +
      nearDipoleFieldReal ε₀ p S 2) :
    Eloc = E + P / (3 * ε₀) := by
  sorry

/-- **Clausius–Mossotti at a cubic site (MR-01.5).** With the Lorentz decomposition at a cubic
site, the induced-dipole law and the macroscopic law, `(εr − 1)/(εr + 2) = N α/(3ε₀)`. -/
theorem clausius_mossotti_cubic {N α ε₀ εr E Eloc P : ℝ} (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ))
    (hFlip : ∀ r ∈ S, ∀ k : Fin 3, Function.update r k (-r k) ∈ S)
    (hSwap : ∀ r ∈ S, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ S)
    (hLorentz : Eloc = E + sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 2 +
      nearDipoleFieldReal ε₀ p S 2)
    (hInduced : P = N * α * Eloc) (hMacro : P = ε₀ * (εr - 1) * E) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) := by
  sorry

end Coelestis.MaterialsResponse
