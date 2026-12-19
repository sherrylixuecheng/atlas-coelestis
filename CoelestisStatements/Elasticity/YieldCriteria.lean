import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

/-!
# EA-40 · von Mises (J₂) and Tresca yield criteria (statement)

**Theory.** For a Cauchy stress `σ` (a symmetric real `3 × 3` matrix) let
`s = σ − (tr σ / 3) 1` be the stress deviator and `J₂ = ½ tr(s s)` its second invariant. The
von Mises equivalent stress is `σ_vM = √(3 J₂)`. The Tresca equivalent stress `σ_T` is the largest
difference of two principal stresses, `σ_max − σ_min = 2 τ_max`. Both are invariant under a change of
orthonormal frame `σ ↦ Q σ Qᵀ` and under a superposed hydrostatic stress `σ ↦ σ + c 1`. For uniaxial
stress of magnitude `s` both equal `|s|`, so the two criteria `σ_vM = σ_Y` and `σ_T = σ_Y` agree in a
tensile test. In general
`(√3 / 2) σ_T ≤ σ_vM ≤ σ_T`,
which is the standard ratio bound `1 ≤ σ_T / σ_vM ≤ 2 / √3` (for `σ_vM ≠ 0`), written in product
form so that it also holds for hydrostatic states. The lower bound is attained in pure shear
(principal stresses `τ, −τ, 0`), the upper bound in uniaxial and equibiaxial stress.

**Setting and definitions.** Finite-dimensional, Mathlib matrices over `ℝ`.
* `trescaStress σ` is defined without principal stresses, as the supremum over unit vectors `u, v`
  of the normal-stress difference `uᵀσu − vᵀσv`. This basis-free form is the one whose rotation and
  hydrostatic invariance is proved; `trescaStress_diagonal` identifies it with the principal formula
  `principalTresca p = max(|p₀ − p₁|, |p₁ − p₂|, |p₂ − p₀|)`.
* Principal stresses come from Mathlib's spectral theorem (`Matrix.IsHermitian.spectral_theorem`),
  repackaged in `exists_principal_frame`: every symmetric `σ` is `Q diag(p) Qᵀ` with `Qᵀ Q = 1`.
* "Rotation" means any orthogonal `Q` (`Qᵀ Q = 1`); `det Q = 1` is not needed.
* Uniaxial stress along an arbitrary unit axis is written as `Q diag(s, 0, 0) Qᵀ`, the axis being the
  first column of the orthogonal frame `Q` (this matrix equals `s q qᵀ`).

Symmetry of `σ` is an explicit hypothesis (`hSymm : σᵀ = σ`) wherever it is used: for the bounds and
the principal-stress formulas. The invariance theorems hold for every real `3 × 3` matrix.

**Not covered.** Yield surfaces as sets in stress space and their convexity, plastic flow rules
(associated flow, normality, Prandtl–Reuss / Lévy–Mises equations), hardening, pressure-dependent
criteria (Drucker–Prager, Mohr–Coulomb), anisotropic criteria (Hill), the octahedral-shear and
distortion-energy interpretations of `J₂`, and the identification of `σ_T / 2` with the maximum
shear traction `max |uᵀσv|` over orthonormal `u, v`.

Catalogue id: EA-40 (proposed; direction 52, `catalog/52_Elasticity.toml`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/YieldCriteria.lean` under the same names.
-/

namespace Coelestis.Elasticity

open Matrix

/-- Stress deviator `s = σ − (tr σ / 3) 1`. -/
noncomputable def stressDeviator (σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σ - (trace σ / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Second deviatoric invariant `J₂ = ½ tr(s s)`. -/
noncomputable def deviatoricJ2 (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  trace (stressDeviator σ * stressDeviator σ) / 2

/-- von Mises equivalent stress `σ_vM = √(3 J₂)`. -/
noncomputable def vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (3 * deviatoricJ2 σ)

/-- Normal stress `uᵀ σ u` on the plane with unit normal `u`. -/
noncomputable def normalStress (σ : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  u ⬝ᵥ (σ *ᵥ u)

/-- Tresca equivalent stress: the largest difference of normal stresses on two planes,
`sup {uᵀσu − vᵀσv | ‖u‖ = ‖v‖ = 1}`. For symmetric `σ` this is `σ_max − σ_min`
(`trescaStress_of_principal_frame`). -/
noncomputable def trescaStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ u v : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
    t = normalStress σ u - normalStress σ v}

/-- Tresca equivalent stress of the principal stresses `p₀, p₁, p₂`:
the largest principal stress difference `max(|p₀ − p₁|, |p₁ − p₂|, |p₂ − p₀|)`. -/
noncomputable def principalTresca (p : Fin 3 → ℝ) : ℝ :=
  max (max |p 0 - p 1| |p 1 - p 2|) |p 2 - p 0|

/-! ### Invariance under a change of orthonormal frame -/

/-- `J₂` is unchanged by `σ ↦ Q σ Qᵀ` for orthogonal `Q`. -/
theorem deviatoricJ2_conj_orthogonal (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    deviatoricJ2 (Q * σ * Qᵀ) = deviatoricJ2 σ := by
  sorry

/-- The von Mises stress is unchanged by `σ ↦ Q σ Qᵀ` for orthogonal `Q`. -/
theorem vonMisesStress_conj_orthogonal (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    vonMisesStress (Q * σ * Qᵀ) = vonMisesStress σ := by
  sorry

/-- The Tresca stress is unchanged by `σ ↦ Q σ Qᵀ` for orthogonal `Q`. -/
theorem trescaStress_conj_orthogonal (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    trescaStress (Q * σ * Qᵀ) = trescaStress σ := by
  sorry

/-! ### Invariance under a superposed hydrostatic stress -/

/-- `J₂` is unchanged by `σ ↦ σ + c 1`. -/
theorem deviatoricJ2_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    deviatoricJ2 (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = deviatoricJ2 σ := by
  sorry

/-- The von Mises stress is unchanged by `σ ↦ σ + c 1`. -/
theorem vonMisesStress_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    vonMisesStress (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = vonMisesStress σ := by
  sorry

/-- The Tresca stress is unchanged by `σ ↦ σ + c 1`. -/
theorem trescaStress_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    trescaStress (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = trescaStress σ := by
  sorry

/-! ### Principal stresses -/

/-- Principal frame (Mathlib spectral theorem): a symmetric stress is `Q diag(p) Qᵀ` with
`Qᵀ Q = 1`; `p` are the principal stresses, the columns of `Q` the principal directions. -/
theorem exists_principal_frame (σ : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : σᵀ = σ) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ σ = Q * diagonal p * Qᵀ := by
  sorry

/-- `J₂` of principal stresses: `J₂ = ((p₀ − p₁)² + (p₁ − p₂)² + (p₂ − p₀)²) / 6`. -/
theorem deviatoricJ2_diagonal (p : Fin 3 → ℝ) :
    deviatoricJ2 (diagonal p) = ((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 6 := by
  sorry

/-- von Mises stress of principal stresses: `σ_vM = √(((p₀ − p₁)² + (p₁ − p₂)² + (p₂ − p₀)²) / 2)`. -/
theorem vonMisesStress_diagonal (p : Fin 3 → ℝ) :
    vonMisesStress (diagonal p) =
      Real.sqrt (((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 2) := by
  sorry

/-- The basis-free Tresca stress of a diagonal stress is the largest principal stress difference. -/
theorem trescaStress_diagonal (p : Fin 3 → ℝ) :
    trescaStress (diagonal p) = principalTresca p := by
  sorry

/-- von Mises stress in terms of the principal stresses of `σ = Q diag(p) Qᵀ`. -/
theorem vonMisesStress_of_principal_frame (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ)
    (hOrth : Qᵀ * Q = 1) :
    vonMisesStress (Q * diagonal p * Qᵀ) =
      Real.sqrt (((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 2) := by
  sorry

/-- Tresca stress in terms of the principal stresses of `σ = Q diag(p) Qᵀ`. -/
theorem trescaStress_of_principal_frame (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ)
    (hOrth : Qᵀ * Q = 1) :
    trescaStress (Q * diagonal p * Qᵀ) = principalTresca p := by
  sorry

/-! ### Uniaxial stress -/

/-- Uniaxial stress `s` along the first axis of an orthonormal frame: `σ_vM = |s|`. -/
theorem vonMisesStress_uniaxial (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    vonMisesStress (Q * diagonal ![s, 0, 0] * Qᵀ) = |s| := by
  sorry

/-- Uniaxial stress `s` along the first axis of an orthonormal frame: `σ_T = |s|`. -/
theorem trescaStress_uniaxial (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    trescaStress (Q * diagonal ![s, 0, 0] * Qᵀ) = |s| := by
  sorry

/-! ### Bounds between the two criteria -/

/-- Real-number core of the bounds: with `T = max(|x − y|, |y − z|, |z − x|)`,
`(3/2) T² ≤ (x − y)² + (y − z)² + (z − x)² ≤ 2 T²`. -/
theorem principal_gap_bounds (x y z : ℝ) :
    3 / 2 * (max (max |x - y| |y - z|) |z - x|) ^ 2 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ∧
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ≤ 2 * (max (max |x - y| |y - z|) |z - x|) ^ 2 := by
  sorry

/-- **Upper bound.** For symmetric stress, `σ_vM ≤ σ_T` (equality in uniaxial stress). -/
theorem vonMisesStress_le_trescaStress (σ : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : σᵀ = σ) :
    vonMisesStress σ ≤ trescaStress σ := by
  sorry

/-- **Lower bound.** For symmetric stress, `(√3 / 2) σ_T ≤ σ_vM` (equality in pure shear). -/
theorem sqrt_three_div_two_mul_trescaStress_le_vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : σᵀ = σ) :
    Real.sqrt 3 / 2 * trescaStress σ ≤ vonMisesStress σ := by
  sorry

end Coelestis.Elasticity
