import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# PP-23 · MSW effect: matter-enhanced two-flavour mixing and the resonance condition (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/MSWEffect.lean`, under the same
names and with the same definitions.

Proof sketch:
1. Put `z = (cos 2θ - A/Δm²) + i sin 2θ`, so `‖z‖ = D` (the resonance factor) and
   `2θ_m = arg z`. Mathlib's `Complex.cos_arg` and `Complex.sin_arg` give
   `cos 2θ_m = (cos 2θ - A/Δm²)/D` and `sin 2θ_m = sin 2θ / D` whenever `z ≠ 0`.
2. With `ω = Δm²/(4E)`, `ω_m = Δm²_m/(4E)` and `V = √2 G_F N_e = A/(2E)`:
   `ω_m cos 2θ_m = ω cos 2θ - V/2` and `ω_m sin 2θ_m = ω sin 2θ`, so
   `H = (V/2)·1 + ω_m [[-cos 2θ_m, sin 2θ_m], [sin 2θ_m, cos 2θ_m]]`; the last matrix is
   `R(θ_m) diag(-1, 1) R(θ_m)ᵀ` by the double-angle formulas.
3. The `sin² 2θ_m` formula is the square of step 1; at resonance `cos 2θ - A/Δm² = 0`, so
   `sin² 2θ_m = 1`, and conversely `sin² 2θ_m = 1` forces `(cos 2θ - A/Δm²)² = 0`.
4. At `A = 0`, `D = √(cos² 2θ + sin² 2θ) = 1` and `arg (cos 2θ + i sin 2θ) = 2θ` for
   `2θ ∈ (-π, π]` (`Complex.arg_cos_add_sin_mul_I`).

Catalogue id PP-23 (propositions PP-23.1–PP-23.9).
-/

namespace Coelestis.ParticlePhysics

open Matrix Real

/-- The real two-flavour rotation `R(φ) = [[cos φ, sin φ], [-sin φ, cos φ]]`. Its columns are the
eigenstates written in the flavour basis (`0 = e`, `1 = μ`): `ν₁ = cos φ ν_e - sin φ ν_μ`,
`ν₂ = sin φ ν_e + cos φ ν_μ`; equivalently `ν_e = cos φ ν₁ + sin φ ν₂` as in PP-05. -/
noncomputable def mswRotation (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ]

/-- The charged-current matter potential of the electron neutrino, `V = √2 G_F N_e`. -/
noncomputable def ccPotential (GF Ne : ℝ) : ℝ := √2 * GF * Ne

/-- The Wolfenstein matter term `A = 2√2 G_F N_e E` (same units as `Δm²`). -/
noncomputable def mswA (GF Ne E : ℝ) : ℝ := 2 * √2 * GF * Ne * E

/-- The two-flavour effective Hamiltonian in matter, in the flavour basis, with the part
proportional to the identity common to both flavours dropped:
`H = (Δm²/(4E)) [[-cos 2θ, sin 2θ], [sin 2θ, cos 2θ]] + diag(√2 G_F N_e, 0)`. -/
noncomputable def mswHamiltonian (θ Δm2 E GF Ne : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Δm2 / (4 * E)) • !![-Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), Real.cos (2 * θ)] +
    diagonal ![ccPotential GF Ne, 0]

/-- The resonance factor `D = √((cos 2θ - A/Δm²)² + sin² 2θ)`. -/
noncomputable def mswFactor (θ Δm2 A : ℝ) : ℝ :=
  √((Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2)

/-- The mixing angle in matter, `θ_m = ½ arg((cos 2θ - A/Δm²) + i sin 2θ)`. -/
noncomputable def mswAngle (θ Δm2 A : ℝ) : ℝ :=
  Complex.arg ⟨Real.cos (2 * θ) - A / Δm2, Real.sin (2 * θ)⟩ / 2

/-- The effective mass-squared splitting in matter, `Δm²_m = Δm² · D` (signed like `Δm²`). -/
noncomputable def mswSplitting (θ Δm2 A : ℝ) : ℝ := Δm2 * mswFactor θ Δm2 A

/-! ### Auxiliary lemmas -/

private lemma factor_sq (θ Δm2 A : ℝ) :
    mswFactor θ Δm2 A ^ 2 = (Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma norm_z (θ Δm2 A : ℝ) :
    ‖(⟨Real.cos (2 * θ) - A / Δm2, Real.sin (2 * θ)⟩ : ℂ)‖ = mswFactor θ Δm2 A := by
  rw [Complex.norm_def, Complex.normSq_apply, mswFactor]
  congr 1; ring

private lemma conj_apply (φ a b : ℝ) (i j : Fin 2) :
    (mswRotation φ * diagonal ![a, b] * (mswRotation φ)ᵀ) i j =
      mswRotation φ i 0 * a * mswRotation φ j 0 + mswRotation φ i 1 * b * mswRotation φ j 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

/-! ### Results -/

/-- PP-23.9. The convention: the full flavour-basis Hamiltonian `R(θ) diag(m₁², m₂²)/(2E) R(θ)ᵀ +
diag(V, 0)` equals `mswHamiltonian` plus `(m₁² + m₂²)/(4E)` times the identity, with
`Δm² = m₂² - m₁²`; the identity part only contributes a common phase. -/
theorem mswHamiltonian_convention (θ m1sq m2sq E GF Ne : ℝ) :
    mswRotation θ * diagonal ![m1sq / (2 * E), m2sq / (2 * E)] * (mswRotation θ)ᵀ +
        diagonal ![ccPotential GF Ne, 0] =
      mswHamiltonian θ (m2sq - m1sq) E GF Ne + ((m1sq + m2sq) / (4 * E)) • (1 : Matrix _ _ ℝ) := by
  have hpy := Real.sin_sq_add_cos_sq θ
  ext i j
  rw [Matrix.add_apply, conj_apply]
  fin_cases i <;> fin_cases j <;>
    simp [mswHamiltonian, mswRotation, Real.cos_two_mul', Real.sin_two_mul] <;>
    first | ring1 | linear_combination ((m1sq + m2sq) / (4 * E)) * hpy

/-- `A = 2E·V`: the matter term is twice the energy times the charged-current potential. -/
theorem mswA_eq (GF Ne E : ℝ) : mswA GF Ne E = 2 * E * ccPotential GF Ne := by
  unfold mswA ccPotential; ring

/-- `R(φ)` is orthogonal. -/
theorem mswRotation_orthogonal (φ : ℝ) :
    mswRotation φ * (mswRotation φ)ᵀ = 1 ∧ (mswRotation φ)ᵀ * mswRotation φ = 1 := by
  have hpy := Real.sin_sq_add_cos_sq φ
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mswRotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hpy

/-- PP-23.1. The matter mixing angle: `cos 2θ_m = (cos 2θ - A/Δm²)/D` and
`sin 2θ_m = sin 2θ / D`, whenever `D² > 0`. -/
theorem mswAngle_cos_sin (θ Δm2 A : ℝ)
    (hDenom : 0 < (Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    Real.cos (2 * mswAngle θ Δm2 A) = (Real.cos (2 * θ) - A / Δm2) / mswFactor θ Δm2 A ∧
      Real.sin (2 * mswAngle θ Δm2 A) = Real.sin (2 * θ) / mswFactor θ Δm2 A := by
  have hz : (⟨Real.cos (2 * θ) - A / Δm2, Real.sin (2 * θ)⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at hDenom; norm_num at hDenom
  have h2 : 2 * mswAngle θ Δm2 A =
      Complex.arg ⟨Real.cos (2 * θ) - A / Δm2, Real.sin (2 * θ)⟩ := by
    unfold mswAngle; ring
  rw [h2, Complex.cos_arg hz, Complex.sin_arg, norm_z]
  exact ⟨rfl, rfl⟩

/-- PP-23.2. Matter-enhanced mixing:
`sin² 2θ_m = sin² 2θ / ((cos 2θ - A/Δm²)² + sin² 2θ)`. -/
theorem msw_sin_sq_two_angle (θ Δm2 A : ℝ)
    (hDenom : 0 < (Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    Real.sin (2 * mswAngle θ Δm2 A) ^ 2 =
      Real.sin (2 * θ) ^ 2 / ((Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) := by
  rw [(mswAngle_cos_sin θ Δm2 A hDenom).2, div_pow, factor_sq]

/-- PP-23.3. Diagonalization: with `A = 2√2 G_F N_e E`, the matter Hamiltonian is
`R(θ_m) diag(λ₁, λ₂) R(θ_m)ᵀ` with `λ₁,₂ = √2 G_F N_e / 2 ∓ Δm²_m / (4E)`. -/
theorem mswHamiltonian_diagonalize (θ Δm2 E GF Ne : ℝ) (hE : E ≠ 0) (hΔm2 : Δm2 ≠ 0)
    (hDenom : 0 < (Real.cos (2 * θ) - mswA GF Ne E / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    mswHamiltonian θ Δm2 E GF Ne =
      mswRotation (mswAngle θ Δm2 (mswA GF Ne E)) *
        diagonal ![ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E),
          ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)] *
        (mswRotation (mswAngle θ Δm2 (mswA GF Ne E)))ᵀ := by
  obtain ⟨hc, hs⟩ := mswAngle_cos_sin θ Δm2 (mswA GF Ne E) hDenom
  have hD : mswFactor θ Δm2 (mswA GF Ne E) ≠ 0 := (Real.sqrt_pos.mpr hDenom).ne'
  have hV : ccPotential GF Ne = Δm2 * (mswA GF Ne E / Δm2) / (2 * E) := by
    rw [mswA_eq]; field_simp
  have hcos : Real.cos (2 * θ) = mswA GF Ne E / Δm2 + mswFactor θ Δm2 (mswA GF Ne E) *
      (Real.cos (mswAngle θ Δm2 (mswA GF Ne E)) ^ 2 -
        Real.sin (mswAngle θ Δm2 (mswA GF Ne E)) ^ 2) := by
    rw [← Real.cos_two_mul', hc, mul_div_cancel₀ _ hD]; ring
  have hsin : Real.sin (2 * θ) = mswFactor θ Δm2 (mswA GF Ne E) *
      (2 * Real.sin (mswAngle θ Δm2 (mswA GF Ne E)) *
        Real.cos (mswAngle θ Δm2 (mswA GF Ne E))) := by
    rw [← Real.sin_two_mul, hs, mul_div_cancel₀ _ hD]
  have hpy := Real.sin_sq_add_cos_sq (mswAngle θ Δm2 (mswA GF Ne E))
  ext i j
  rw [conj_apply]
  fin_cases i <;> fin_cases j <;>
    simp [mswHamiltonian, mswRotation, mswSplitting, hcos, hsin, hV] <;>
    first
      | ring1
      | linear_combination (-(Δm2 / (4 * E)) * (mswA GF Ne E / Δm2)) * hpy

/-- PP-23.4. The eigenvectors: `ν₁ᵐ = (cos θ_m, -sin θ_m)` and `ν₂ᵐ = (sin θ_m, cos θ_m)` (flavour
components) are eigenvectors of the matter Hamiltonian with eigenvalues
`√2 G_F N_e / 2 ∓ Δm²_m / (4E)`. -/
theorem mswHamiltonian_mulVec_eigen (θ Δm2 E GF Ne : ℝ) (hE : E ≠ 0) (hΔm2 : Δm2 ≠ 0)
    (hDenom : 0 < (Real.cos (2 * θ) - mswA GF Ne E / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    mswHamiltonian θ Δm2 E GF Ne *ᵥ
        ![Real.cos (mswAngle θ Δm2 (mswA GF Ne E)), -Real.sin (mswAngle θ Δm2 (mswA GF Ne E))] =
      (ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) •
        ![Real.cos (mswAngle θ Δm2 (mswA GF Ne E)), -Real.sin (mswAngle θ Δm2 (mswA GF Ne E))] ∧
    mswHamiltonian θ Δm2 E GF Ne *ᵥ
        ![Real.sin (mswAngle θ Δm2 (mswA GF Ne E)), Real.cos (mswAngle θ Δm2 (mswA GF Ne E))] =
      (ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) •
        ![Real.sin (mswAngle θ Δm2 (mswA GF Ne E)), Real.cos (mswAngle θ Δm2 (mswA GF Ne E))] := by
  rw [mswHamiltonian_diagonalize θ Δm2 E GF Ne hE hΔm2 hDenom]
  set φ := mswAngle θ Δm2 (mswA GF Ne E)
  set l₁ := ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)
  set l₂ := ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)
  have hpy := Real.sin_sq_add_cos_sq φ
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, conj_apply] <;>
    simp [mswRotation]
  · linear_combination (l₁ * Real.cos φ) * hpy
  · linear_combination (-(l₁ * Real.sin φ)) * hpy
  · linear_combination (l₂ * Real.sin φ) * hpy
  · linear_combination (l₂ * Real.cos φ) * hpy

/-- PP-23.5. The effective splitting: `Δm²_m = Δm² √((cos 2θ - A/Δm²)² + sin² 2θ)` and
`(Δm²_m)² = (Δm² cos 2θ - A)² + (Δm² sin 2θ)²`. -/
theorem mswSplitting_eq (θ Δm2 A : ℝ) (hΔm2 : Δm2 ≠ 0) :
    mswSplitting θ Δm2 A =
        Δm2 * √((Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) ∧
      mswSplitting θ Δm2 A ^ 2 =
        (Δm2 * Real.cos (2 * θ) - A) ^ 2 + (Δm2 * Real.sin (2 * θ)) ^ 2 := by
  refine ⟨rfl, ?_⟩
  rw [mswSplitting, mul_pow, factor_sq]
  field_simp

/-- PP-23.6. Characteristic polynomial: `det(λ·1 - H) = (λ - λ₁)(λ - λ₂)`, so `λ₁,₂` are the only
eigenvalues, and their gap is `λ₂ - λ₁ = Δm²_m / (2E)`. -/
theorem mswHamiltonian_det_sub (θ Δm2 E GF Ne : ℝ) (hE : E ≠ 0) (hΔm2 : Δm2 ≠ 0) (l : ℝ) :
    Matrix.det (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - mswHamiltonian θ Δm2 E GF Ne) =
        (l - (ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E))) *
          (l - (ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E))) ∧
      (ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) -
          (ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) =
        mswSplitting θ Δm2 (mswA GF Ne E) / (2 * E) := by
  refine ⟨?_, by field_simp; ring⟩
  have hsq := (mswSplitting_eq θ Δm2 (mswA GF Ne E) hΔm2).2
  have hV : ccPotential GF Ne = mswA GF Ne E / (2 * E) := by
    rw [mswA_eq]; field_simp
  rw [Matrix.det_fin_two]
  simp [mswHamiltonian, hV]
  linear_combination (1 / (16 * E ^ 2)) * hsq

/-- PP-23.7. Resonance: for `Δm² ≠ 0` and `sin 2θ ≠ 0`, mixing in matter is maximal,
`sin² 2θ_m = 1`, exactly when `A = Δm² cos 2θ`; at resonance `Δm²_m = Δm² |sin 2θ|`. -/
theorem msw_resonance (θ Δm2 A : ℝ) (hΔm2 : Δm2 ≠ 0) (hSin : Real.sin (2 * θ) ≠ 0) :
    (Real.sin (2 * mswAngle θ Δm2 A) ^ 2 = 1 ↔ A = Δm2 * Real.cos (2 * θ)) ∧
      (A = Δm2 * Real.cos (2 * θ) → mswSplitting θ Δm2 A = Δm2 * |Real.sin (2 * θ)|) := by
  have hpos : 0 < Real.sin (2 * θ) ^ 2 := by positivity
  have hDenom : 0 < (Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2 := by positivity
  have key : A = Δm2 * Real.cos (2 * θ) ↔ Real.cos (2 * θ) - A / Δm2 = 0 := by
    rw [sub_eq_zero, eq_div_iff hΔm2]; constructor <;> intro h <;> linarith
  refine ⟨?_, fun hres => ?_⟩
  · rw [msw_sin_sq_two_angle θ Δm2 A hDenom, div_eq_one_iff_eq hDenom.ne', key]
    constructor
    · intro h
      have : (Real.cos (2 * θ) - A / Δm2) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · intro h; rw [h]; ring
  · rw [mswSplitting, mswFactor, key.mp hres, ← sq_abs (Real.sin (2 * θ)),
      show (0 : ℝ) ^ 2 + |Real.sin (2 * θ)| ^ 2 = |Real.sin (2 * θ)| ^ 2 by ring,
      Real.sqrt_sq (abs_nonneg _)]

/-- PP-23.8. Vacuum limit `A = 0`: `D = 1`, `Δm²_m = Δm²`, `sin² 2θ_m = sin² 2θ`, and
`θ_m = θ` for `θ ∈ (-π/2, π/2]`; the Hamiltonian with `N_e = 0` is
`R(θ) diag(-Δm²/(4E), Δm²/(4E)) R(θ)ᵀ`. -/
theorem msw_vacuum_limit (θ Δm2 E GF : ℝ) :
    mswFactor θ Δm2 0 = 1 ∧ mswSplitting θ Δm2 0 = Δm2 ∧
      Real.sin (2 * mswAngle θ Δm2 0) ^ 2 = Real.sin (2 * θ) ^ 2 ∧
      (θ ∈ Set.Ioc (-(π / 2)) (π / 2) → mswAngle θ Δm2 0 = θ) ∧
      mswHamiltonian θ Δm2 E GF 0 =
        mswRotation θ * diagonal ![-(Δm2 / (4 * E)), Δm2 / (4 * E)] * (mswRotation θ)ᵀ := by
  have hF : mswFactor θ Δm2 0 = 1 := by
    rw [mswFactor, zero_div, sub_zero, add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hDenom : 0 < (Real.cos (2 * θ) - 0 / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2 := by
    rw [zero_div, sub_zero, add_comm, Real.sin_sq_add_cos_sq]; norm_num
  refine ⟨hF, by rw [mswSplitting, hF, mul_one], ?_, ?_, ?_⟩
  · rw [msw_sin_sq_two_angle θ Δm2 0 hDenom, zero_div, sub_zero, add_comm,
      Real.sin_sq_add_cos_sq, div_one]
  · intro hθ
    have h2 : 2 * θ ∈ Set.Ioc (-π) π := by
      obtain ⟨h1, h2⟩ := hθ; constructor <;> linarith
    have := Complex.arg_cos_add_sin_mul_I h2
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
    rw [mswAngle, zero_div, sub_zero]
    rw [show (⟨Real.cos (2 * θ), Real.sin (2 * θ)⟩ : ℂ) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring, this]
    ring
  · ext i j
    rw [conj_apply]
    fin_cases i <;> fin_cases j <;>
      simp [mswHamiltonian, mswRotation, ccPotential, Real.cos_two_mul', Real.sin_two_mul] <;> ring

end Coelestis.ParticlePhysics
