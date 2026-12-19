import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# EL-24 · Jones and Stokes polarization calculus and Malus's law (statement)

**Theory.** The transverse electric field of a monochromatic plane wave travelling along `z` is,
apart from the common factor `e^{i(kz − ωt)}`, a vector `E = (E_x, E_y) ∈ ℂ²`, its *Jones vector*.
A linear, non-depolarizing optical element (polarizer, wave plate, rotator, …) maps it to `M E` for a
2 × 2 complex *Jones matrix* `M`, and elements traversed one after the other compose by the matrix
product (last element on the left). Light that is only partially polarized (quasi-monochromatic,
an incoherent mixture of polarization states) is described by its 2 × 2 *coherency matrix*
`J = ⟨E E†⟩`, `J_ij = ⟨E_i E_j*⟩`, a positive semidefinite Hermitian matrix, and equivalently by its four
real *Stokes parameters*

  `S₀ = J_xx + J_yy`, `S₁ = J_xx − J_yy`, `S₂ = 2 Re J_yx`, `S₃ = 2 Im J_yx`,

so that for a pure state with `E_x = a₁e^{iδ₁}`, `E_y = a₂e^{iδ₂}`: `S₀ = a₁² + a₂²`, `S₁ = a₁² − a₂²`,
`S₂ = 2a₁a₂ cos(δ₂ − δ₁)`, `S₃ = 2a₁a₂ sin(δ₂ − δ₁)`. `S₀` is the intensity. Then

* a Jones element `M` acts on coherency matrices by `J ↦ M J M†`, preserving positivity;
* `S₀ ≥ 0` and `S₁² + S₂² + S₃² ≤ S₀²` for every physical (positive semidefinite) `J`, with equality
  exactly for completely polarized light, i.e. `J = E E†` for a single Jones vector `E`;
* the ideal linear polarizer with transmission axis at angle `θ` to `x` is the projector
  `P(θ) = u uᵀ`, `u = (cos θ, sin θ)`; it transmits the intensity `(S₀ + S₁ cos 2θ + S₂ sin 2θ)/2`;
* **Malus's law**: linearly polarized light of intensity `I` along angle `φ` leaves the polarizer
  with intensity `I cos²(θ − φ)`; unpolarized light `J = (I/2)·1` leaves it with intensity `I/2`.

**Setting.** Finite-dimensional: Jones vectors are `Fin 2 → ℂ` (component `0` is `x`, `1` is `y`),
Jones and coherency matrices are Mathlib's `Matrix (Fin 2) (Fin 2) ℂ`, positivity is Mathlib's
`Matrix.PosSemidef`, `Mᴴ` is the conjugate transpose. Intensity is `|E_x|² + |E_y|²` in units where
the factor `ε₀ c / 2` of the cycle-averaged Poynting flux is 1 (as in EL-03). The coherency matrix of
a pure state is `vecMulVec E (star E)`; a partially polarized beam is modelled as an incoherent
finite mixture `Σ_k p_k E_k E_k†` with weights `p_k ≥ 0` (time or ensemble average of a finite set of
states) or, more generally, as any positive semidefinite `J`.

Convention: the sign of `S₃` (handedness) follows the Jones-vector phase convention `E_j = a_j e^{iδ_j}`
above, with `S₃ = 2a₁a₂ sin(δ₂ − δ₁)` as in Born & Wolf; authors with the opposite time convention
`e^{+iωt}` get the opposite sign of `S₃`. The Stokes inequality and linear-polarizer
formulas are unchanged by this sign change.

**Not covered here.** The derivation of transverse plane waves from Maxwell's equations (EL-06; the
Physlib harmonic-wave polarization ellipse is not linked formally), Mueller matrices as 4 × 4 real
maps and depolarizing elements, the Poincaré sphere as a geometric object, the explicit Jones matrices
of wave plates and rotators, time averaging of genuinely continuous-spectrum fields (the coherency
matrix is taken as given or as a finite mixture), the decomposition of partially polarized light into
polarized plus unpolarized parts, the degree of polarization as a quantity, and non-ideal (partially
transmitting or absorbing) polarizers.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/JonesStokes.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-24 (propositions
EL-24.1 – EL-24.13).
-/

namespace Coelestis.Electromagnetism

open Matrix Complex
open scoped ComplexOrder

/-- The coherency matrix `E E†` of a completely polarized beam with Jones vector `E`:
`(E E†)_ij = E_i E_j*`. -/
def jonesCoherency (E : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec E (star E)

/-- Stokes parameter `S₀ = J_xx + J_yy`, the intensity. -/
noncomputable def stokesS0 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (J 0 0).re + (J 1 1).re

/-- Stokes parameter `S₁ = J_xx − J_yy` (horizontal minus vertical linear polarization). -/
noncomputable def stokesS1 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (J 0 0).re - (J 1 1).re

/-- Stokes parameter `S₂ = 2 Re J_yx` (+45° minus −45° linear polarization). -/
noncomputable def stokesS2 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (J 1 0).re

/-- Stokes parameter `S₃ = 2 Im J_yx` (circular polarization; sign convention in the module
docstring). -/
noncomputable def stokesS3 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (J 1 0).im

/-- Jones matrix of an ideal linear polarizer with transmission axis at angle `θ` to the `x` axis:
the orthogonal projector `u uᵀ` onto `u = (cos θ, sin θ)`. -/
noncomputable def linearPolarizer (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos θ ^ 2 : ℝ) : ℂ), ((Real.cos θ * Real.sin θ : ℝ) : ℂ);
     ((Real.cos θ * Real.sin θ : ℝ) : ℂ), ((Real.sin θ ^ 2 : ℝ) : ℂ)]

/-- Jones vector of linearly polarized light with complex amplitude `A` (so intensity `|A|²`)
along the direction at angle `φ` to the `x` axis: `A (cos φ, sin φ)`. -/
noncomputable def linearJones (A : ℂ) (φ : ℝ) : Fin 2 → ℂ :=
  ![A * (Real.cos φ : ℂ), A * (Real.sin φ : ℂ)]

/-- **Cascading optical elements.** Passing first through the element with Jones matrix `M₁` and
then through `M₂` is the same as passing through the single element `M₂ M₁`. -/
theorem jones_cascade (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (E : Fin 2 → ℂ) :
    (M₂ * M₁) *ᵥ E = M₂ *ᵥ (M₁ *ᵥ E) := by
  sorry

/-- **Jones matrices act on coherency matrices by congruence.** If `E ↦ M E`, then
`E E† ↦ M (E E†) M†`. -/
theorem jonesCoherency_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (E : Fin 2 → ℂ) :
    jonesCoherency (M *ᵥ E) = M * jonesCoherency E * Mᴴ := by
  sorry

/-- **`S₀` is the intensity.** For a pure state, `S₀ = |E_x|² + |E_y|²`. -/
theorem stokesS0_jonesCoherency (E : Fin 2 → ℂ) :
    stokesS0 (jonesCoherency E) = Complex.normSq (E 0) + Complex.normSq (E 1) := by
  sorry

/-- **Stokes parameters of a pure state.** For `E = (a₁ e^{iδ₁}, a₂ e^{iδ₂})`:
`S₀ = a₁² + a₂²`, `S₁ = a₁² − a₂²`, `S₂ = 2a₁a₂ cos(δ₂ − δ₁)`, `S₃ = 2a₁a₂ sin(δ₂ − δ₁)`. -/
theorem stokes_polarEllipse (a₁ a₂ δ₁ δ₂ : ℝ) :
    let J := jonesCoherency ![(a₁ : ℂ) * Complex.exp (δ₁ * Complex.I),
      (a₂ : ℂ) * Complex.exp (δ₂ * Complex.I)]
    stokesS0 J = a₁ ^ 2 + a₂ ^ 2 ∧ stokesS1 J = a₁ ^ 2 - a₂ ^ 2 ∧
      stokesS2 J = 2 * a₁ * a₂ * Real.cos (δ₂ - δ₁) ∧
      stokesS3 J = 2 * a₁ * a₂ * Real.sin (δ₂ - δ₁) := by
  sorry

/-- **Completely polarized light lies on the Poincaré sphere:** `S₀² = S₁² + S₂² + S₃²` for every
Jones vector. -/
theorem stokes_sq_jonesCoherency (E : Fin 2 → ℂ) :
    stokesS1 (jonesCoherency E) ^ 2 + stokesS2 (jonesCoherency E) ^ 2 +
      stokesS3 (jonesCoherency E) ^ 2 = stokesS0 (jonesCoherency E) ^ 2 := by
  sorry

/-- **Incoherent mixtures are physical coherency matrices.** A nonnegative combination
`Σ_k p_k E_k E_k†` of pure-state coherency matrices is positive semidefinite. -/
theorem mixture_posSemidef {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (E : ι → Fin 2 → ℂ) :
    (∑ k, ((p k : ℝ) : ℂ) • jonesCoherency (E k)).PosSemidef := by
  sorry

/-- **Optical elements map physical states to physical states.** If `J` is positive semidefinite,
so is the transmitted coherency matrix `M J M†`. -/
theorem jones_posSemidef {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : (M * J * Mᴴ).PosSemidef := by
  sorry

/-- **Stokes inequality.** For partially polarized light (`J` positive semidefinite) the intensity
is nonnegative and `S₁² + S₂² + S₃² ≤ S₀²`. -/
theorem stokes_sq_le {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) :
    0 ≤ stokesS0 J ∧ stokesS1 J ^ 2 + stokesS2 J ^ 2 + stokesS3 J ^ 2 ≤ stokesS0 J ^ 2 := by
  sorry

/-- **Equality exactly for completely polarized light.** For positive semidefinite `J`,
`S₁² + S₂² + S₃² = S₀²` if and only if `J = E E†` for some Jones vector `E`. -/
theorem stokes_sq_eq_iff {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) :
    stokesS1 J ^ 2 + stokesS2 J ^ 2 + stokesS3 J ^ 2 = stokesS0 J ^ 2 ↔
      ∃ E : Fin 2 → ℂ, J = jonesCoherency E := by
  sorry

/-- **The ideal linear polarizer is an orthogonal projector:** `P(θ)² = P(θ)` and `P(θ)† = P(θ)`. -/
theorem linearPolarizer_projector (θ : ℝ) :
    linearPolarizer θ * linearPolarizer θ = linearPolarizer θ ∧
      (linearPolarizer θ)ᴴ = linearPolarizer θ := by
  sorry

/-- **Polarizer transmission in Stokes form.** For any Hermitian coherency matrix `J`, the intensity
behind an ideal linear polarizer at angle `θ` is `(S₀ + S₁ cos 2θ + S₂ sin 2θ) / 2`. -/
theorem linearPolarizer_transmission {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.IsHermitian) (θ : ℝ) :
    stokesS0 (linearPolarizer θ * J * (linearPolarizer θ)ᴴ) =
      (stokesS0 J + stokesS1 J * Real.cos (2 * θ) + stokesS2 J * Real.sin (2 * θ)) / 2 := by
  sorry

/-- **Malus's law.** Linearly polarized light of intensity `I = |A|²` with polarization direction at
angle `φ` leaves an ideal linear polarizer at angle `θ` with intensity `I cos²(θ − φ)`. -/
theorem malus_law (A : ℂ) (φ θ : ℝ) :
    stokesS0 (jonesCoherency (linearPolarizer θ *ᵥ linearJones A φ)) =
      stokesS0 (jonesCoherency (linearJones A φ)) * Real.cos (θ - φ) ^ 2 := by
  sorry

/-- **Unpolarized light through a polarizer.** Unpolarized light of intensity `I`, coherency matrix
`(I/2)·1`, leaves an ideal linear polarizer at any angle with intensity `I/2`. -/
theorem unpolarized_transmission (I θ : ℝ) :
    stokesS0 (((I / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = I ∧
      stokesS0 (linearPolarizer θ * (((I / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (linearPolarizer θ)ᴴ) = I / 2 := by
  sorry

end Coelestis.Electromagnetism
