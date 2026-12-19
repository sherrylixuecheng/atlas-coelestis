import Physlib.Relativity.MinkowskiMatrix
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic

/-!
# PP-08 · Higgs mechanism: gauge-boson mass in the abelian Higgs model

**Theory.** In the abelian Higgs model a complex scalar `φ` of charge `e` couples to a `U(1)` gauge
potential `A_μ` through the covariant derivative `D_μ φ = ∂_μ φ − i e A_μ φ`, with Lagrangian
`|D φ|² − V(φ)` and potential `V(φ) = λ (|φ|² − v²/2)²`. For `λ > 0` the potential is smallest on
the circle `|φ|² = v²/2` (the vacuum). Writing the field in unitary gauge as `φ = (v + h)/√2` with a
real Higgs fluctuation `h`, the kinetic term becomes
`|D φ|² = ½ (∂h)·(∂h) + ½ e² (v + h)² A·A`. Its part quadratic in `A` at `h = 0` is
`½ (e v)² A·A`, a mass term for the gauge boson with `m_A = e v` (for `e, v > 0`; in general
`m_A² = (e v)²`). The potential becomes `V = λ v² h² + λ v h³ + λ h⁴/4`, so the term quadratic in
`h` is `½ m_h² h²` with `m_h² = 2 λ v²`, the second derivative of `V` at `h = 0`.
(Englert–Brout 1964; Higgs 1964; Guralnik–Hagen–Kibble 1964.)

**Setting.** Pointwise algebra at a single space-time point, `ħ = c = 1`. Space-time indices are
`Fin 1 ⊕ Fin 3` and the metric is physlib's `minkowskiMatrix` `η = diag(1, −1, −1, −1)`; with
these Cartesian components `η^{μν} = η_{μν}` numerically, and `a·b = Σ_{μν} η^{μν} a_μ b_ν`. The
field value `φ : ℂ`, its derivatives `∂_μ φ : ℂ` and the gauge potential `A_μ : ℝ` at the point
are given numbers; `|D φ|² := Σ_{μν} η^{μν} conj(D_μ φ) D_ν φ`. Unitary gauge is the explicit
choice `φ = (v + h)/√2` and `∂_μ φ = ∂_μ h / √2` with real `v`, `h`, `∂_μ h` (the chain rule for a
constant `v` is assumed, not derived). The gauge-boson mass is the identification of the
coefficient of the term quadratic in `A` at `h = 0` (proved unique); the Higgs mass is the
coefficient of `h²`, equivalently the second derivative of `h ↦ V((v + h)/√2)` at `0`. The
abelian potential is defined here on `ℂ` with Mathlib's `Complex.normSq`; physlib's
`StandardModel.HiggsField.Potential` is for the SU(2) doublet field on space-time and does not fit
a single complex scalar.

**Not covered here.** The gauge transformation that brings a general `φ = ρ e^{iθ}/√2` to
unitary gauge (and the existence of that gauge where `φ ≠ 0`), the Goldstone mode `θ` being
"eaten" as the longitudinal polarization of `A_μ`, the Maxwell term and the field equations,
fields as functions on space-time (derivatives are given numbers), the non-abelian case and
electroweak theory (PP-09), and quantization or radiative corrections.

**Proof sketch.** Since `η` is diagonal the double sum reduces to `Σ_μ η^{μμ} |D_μ φ|²`, and in
unitary gauge `|D_μ φ|² = (∂_μ h)²/2 + e² A_μ² (v + h)²/2` (the cross terms are purely imaginary
and cancel); `√2² = 2` clears the denominators. Uniqueness of the mass coefficient follows by
testing `A = (1, 0, 0, 0)`, for which `A·A = 1`. The potential is a polynomial in `h`; it is
nonnegative for `λ > 0` and vanishes exactly on `|φ|² = v²/2`, and its derivatives at `h = 0`
come from Mathlib's `HasDerivAt` rules for powers. Catalogue: PP-08.
-/

namespace Coelestis.ParticlePhysics

open scoped minkowskiMatrix

/-- Minkowski product `a·b = Σ_{μν} η^{μν} a_μ b_ν` of two real covectors, `η = diag(1,−1,−1,−1)`. -/
noncomputable def minkowskiDot (a b : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, η μ ν * a μ * b ν

/-- The covariant derivative `D_μ φ = ∂_μ φ − i e A_μ φ` at a point, from the field value `φ`,
its derivatives `dφ μ = ∂_μ φ` and the real gauge potential `A μ`. -/
def covDeriv (e : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ) (A : Fin 1 ⊕ Fin 3 → ℝ)
    (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  dφ μ - Complex.I * e * A μ * φ

/-- The gauge-covariant kinetic term `|D φ|² = Σ_{μν} η^{μν} conj(D_μ φ) D_ν φ`. -/
noncomputable def kineticTerm (e : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) : ℂ :=
  ∑ μ, ∑ ν, (η μ ν : ℂ) * star (covDeriv e φ dφ A μ) * covDeriv e φ dφ A ν

/-- The unitary-gauge field value `φ = (v + h)/√2` (real). -/
noncomputable def unitaryField (v h : ℝ) : ℂ :=
  ((v + h) / Real.sqrt 2 : ℝ)

/-- Its derivatives `∂_μ φ = ∂_μ h / √2` for constant `v`, from the given derivatives `dh μ = ∂_μ h`. -/
noncomputable def unitaryFieldDeriv (dh : Fin 1 ⊕ Fin 3 → ℝ) (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  (dh μ / Real.sqrt 2 : ℝ)

/-- The abelian Higgs potential `V(φ) = λ (|φ|² − v²/2)²`. -/
noncomputable def higgsPotential (lam v : ℝ) (φ : ℂ) : ℝ :=
  lam * (Complex.normSq φ - v ^ 2 / 2) ^ 2

/-- The gauge-boson mass `m_A = |e v|` (equal to `e v` for `e, v ≥ 0`). -/
noncomputable def gaugeBosonMass (e v : ℝ) : ℝ :=
  |e * v|

/-- The squared Higgs mass `m_h² = 2 λ v²`. -/
def higgsMassSq (lam v : ℝ) : ℝ :=
  2 * lam * v ^ 2

/-- Components of the Minkowski product: `a·b = a₀b₀ − a₁b₁ − a₂b₂ − a₃b₃`. -/
lemma minkowskiDot_expand (a b : Fin 1 ⊕ Fin 3 → ℝ) :
    minkowskiDot a b = a (Sum.inl 0) * b (Sum.inl 0) - a (Sum.inr 0) * b (Sum.inr 0)
      - a (Sum.inr 1) * b (Sum.inr 1) - a (Sum.inr 2) * b (Sum.inr 2) := by
  simp only [minkowskiDot, minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]
  simp [Fintype.sum_sum_type, Fin.sum_univ_three]
  ring

/-- **Kinetic term in unitary gauge.** For `φ = (v + h)/√2`,
`|D φ|² = ½ (∂h)·(∂h) + ½ e² (v + h)² A·A`. -/
theorem kineticTerm_unitary (e v h : ℝ) (dh A : Fin 1 ⊕ Fin 3 → ℝ) :
    kineticTerm e (unitaryField v h) (unitaryFieldDeriv dh) A =
      ((1 / 2 * minkowskiDot dh dh + 1 / 2 * e ^ 2 * (v + h) ^ 2 * minkowskiDot A A : ℝ) : ℂ) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [minkowskiDot_expand, minkowskiDot_expand]
  simp only [kineticTerm, minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, covDeriv, unitaryField, unitaryFieldDeriv]
  have hsC : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs
  have hsC0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
  field_simp
  ring_nf
  simp only [Complex.I_sq, hsC]
  ring

/-- **Expansion with the gauge-boson mass term.** In unitary gauge
`|D φ|² = ½ (∂h)² + ½ m_A² A·A + e² v h A·A + ½ e² h² A·A` with `m_A = |e v|`: the term quadratic in
`A` and free of `h` is the mass term `½ m_A² A·A`, the others are `hAA` and `hhAA` couplings. -/
theorem kineticTerm_unitary_massTerm (e v h : ℝ) (dh A : Fin 1 ⊕ Fin 3 → ℝ) :
    kineticTerm e (unitaryField v h) (unitaryFieldDeriv dh) A =
      ((1 / 2 * minkowskiDot dh dh + 1 / 2 * gaugeBosonMass e v ^ 2 * minkowskiDot A A
        + e ^ 2 * v * h * minkowskiDot A A + 1 / 2 * e ^ 2 * h ^ 2 * minkowskiDot A A : ℝ) : ℂ) := by
  rw [kineticTerm_unitary, gaugeBosonMass, sq_abs]
  congr 1
  ring

/-- **Identification of the gauge-boson mass.** At the vacuum (`h = 0`, `∂h = 0`) the kinetic term
is of the form `½ M² A·A` for every gauge potential `A` exactly when `M² = (e v)²`; so the
coefficient is unique and `m_A = |e v|` (`= e v` for `e, v ≥ 0`). -/
theorem gaugeBosonMass_sq_iff (e v M2 : ℝ) :
    (∀ A : Fin 1 ⊕ Fin 3 → ℝ,
        kineticTerm e (unitaryField v 0) (unitaryFieldDeriv 0) A =
          ((1 / 2 * M2 * minkowskiDot A A : ℝ) : ℂ)) ↔
      M2 = (e * v) ^ 2 := by
  constructor
  · intro hA
    have h1 := hA (fun μ => if μ = Sum.inl 0 then 1 else 0)
    rw [kineticTerm_unitary] at h1
    have h2 := Complex.ofReal_injective h1
    simp only [minkowskiDot_expand] at h2
    simp at h2
    linarith
  · rintro rfl A
    rw [kineticTerm_unitary]
    have h0 : minkowskiDot 0 0 = 0 := by simp [minkowskiDot]
    rw [h0]
    congr 1
    ring

/-- `m_A² = (e v)²`. -/
theorem gaugeBosonMass_sq (e v : ℝ) : gaugeBosonMass e v ^ 2 = (e * v) ^ 2 := by
  rw [gaugeBosonMass, sq_abs]

/-- For `e, v ≥ 0` the gauge-boson mass is `m_A = e v`. -/
theorem gaugeBosonMass_of_nonneg {e v : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) :
    gaugeBosonMass e v = e * v := abs_of_nonneg (mul_nonneg he hv)

/-- The potential along the unitary-gauge direction as a polynomial in `h`. -/
private lemma higgsPotential_unitary_poly (lam v h : ℝ) :
    higgsPotential lam v (unitaryField v h) = lam * v ^ 2 * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [higgsPotential, unitaryField, Complex.normSq_ofReal]
  rw [← sq, div_pow, hs]
  ring

/-- **Potential in unitary gauge.** `V((v + h)/√2) = λ v² h² + λ v h³ + λ h⁴/4
= ½ m_h² h² + λ v h³ + λ h⁴/4` with `m_h² = 2 λ v²`. -/
theorem higgsPotential_unitary (lam v h : ℝ) :
    higgsPotential lam v (unitaryField v h) = lam * v ^ 2 * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 ∧
      higgsPotential lam v (unitaryField v h) =
        1 / 2 * higgsMassSq lam v * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 := by
  refine ⟨higgsPotential_unitary_poly lam v h, ?_⟩
  rw [higgsPotential_unitary_poly, higgsMassSq]
  ring

/-- **Vacuum.** For `λ > 0`, `φ` minimizes the potential over all field values exactly when
`|φ|² = v²/2`; the minimum value is `0`. -/
theorem higgsPotential_isMinOn_iff {lam : ℝ} (hLam : 0 < lam) (v : ℝ) (φ : ℂ) :
    IsMinOn (higgsPotential lam v) Set.univ φ ↔ Complex.normSq φ = v ^ 2 / 2 := by
  have hnn : ∀ ψ, 0 ≤ higgsPotential lam v ψ := fun ψ =>
    mul_nonneg hLam.le (sq_nonneg _)
  have hzero : ∀ ψ, higgsPotential lam v ψ = 0 ↔ Complex.normSq ψ = v ^ 2 / 2 := by
    intro ψ
    rw [higgsPotential, mul_eq_zero, or_iff_right hLam.ne', pow_eq_zero_iff two_ne_zero,
      sub_eq_zero]
  -- a point on the vacuum circle
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hvac : Complex.normSq (((v / Real.sqrt 2 : ℝ)) : ℂ) = v ^ 2 / 2 := by
    rw [Complex.normSq_ofReal, ← sq, div_pow, hs]
  constructor
  · intro hmin
    have hle : higgsPotential lam v φ ≤ higgsPotential lam v (((v / Real.sqrt 2 : ℝ)) : ℂ) :=
      hmin (Set.mem_univ _)
    rw [(hzero _).2 hvac] at hle
    exact (hzero φ).1 (le_antisymm hle (hnn φ))
  · intro h ψ _
    show higgsPotential lam v φ ≤ higgsPotential lam v ψ
    rw [(hzero φ).2 h]
    exact hnn ψ

/-- The unitary-gauge vacuum `h = 0` lies on the vacuum circle: `|(v + 0)/√2|² = v²/2`. -/
theorem normSq_unitaryField_zero (v : ℝ) :
    Complex.normSq (unitaryField v 0) = v ^ 2 / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [unitaryField, add_zero, Complex.normSq_ofReal, ← sq, div_pow, hs]

/-- **Higgs mass.** Along the unitary-gauge direction `h ↦ V((v + h)/√2)` the first derivative
vanishes at `h = 0` and the second derivative there is `m_h² = 2 λ v²`. -/
theorem higgsPotential_deriv_at_vacuum (lam v : ℝ) :
    deriv (fun h => higgsPotential lam v (unitaryField v h)) 0 = 0 ∧
      deriv (deriv (fun h => higgsPotential lam v (unitaryField v h))) 0 = higgsMassSq lam v := by
  have hf : (fun h => higgsPotential lam v (unitaryField v h)) =
      fun h => lam * v ^ 2 * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 :=
    funext (higgsPotential_unitary_poly lam v)
  have hd : ∀ x : ℝ, HasDerivAt (fun h => lam * v ^ 2 * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4)
      (2 * lam * v ^ 2 * x + 3 * lam * v * x ^ 2 + lam * x ^ 3) x := by
    intro x
    have := ((((hasDerivAt_pow 2 x).const_mul (lam * v ^ 2)).add
      ((hasDerivAt_pow 3 x).const_mul (lam * v))).add
      (((hasDerivAt_pow 4 x).const_mul lam).div_const 4))
    convert this using 1
    · ring
  have hD : deriv (fun h => higgsPotential lam v (unitaryField v h)) =
      fun x => 2 * lam * v ^ 2 * x + 3 * lam * v * x ^ 2 + lam * x ^ 3 := by
    rw [hf]; exact funext fun x => (hd x).deriv
  have hd2 : HasDerivAt (fun x : ℝ => 2 * lam * v ^ 2 * x + 3 * lam * v * x ^ 2 + lam * x ^ 3)
      (2 * lam * v ^ 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * lam * v ^ 2)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * lam * v))).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul lam))
    convert this using 1
    · funext y; simp
    · simp
  refine ⟨?_, ?_⟩
  · rw [hD]; simp
  · rw [hD, hd2.deriv, higgsMassSq]

end Coelestis.ParticlePhysics
