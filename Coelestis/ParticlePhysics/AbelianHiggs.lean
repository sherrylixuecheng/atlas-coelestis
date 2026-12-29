import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Homotopy.Lifting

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

**Field-level additions (appended block below).** On space-time `ℝ^{1,3}` (fields are functions,
derivatives are Fréchet derivatives along the coordinate axes): a nowhere-zero `C^n` (`n ≥ 1`)
complex field has a global `C^n` polar form `φ = e^{iθ} ρ/√2`, and the gauge transformation
`φ ↦ e^{−iθ}φ`, `A_μ ↦ A_μ − ∂_μθ/e` brings it to unitary gauge `φ' = (v + h)/√2`, `h = ρ − v`,
leaving `|D φ|²` unchanged. With the Maxwell term `−¼ F_{μν}F^{μν}` added, the partial derivatives
of the Lagrangian density are `∂L/∂(∂_μA_ν) = −F^{μν}` and, in unitary gauge,
`∂L/∂A_ν = e²(v + h)² A^ν`, so the Euler–Lagrange equation of `A` is
`∂_μF^{μν} + e²(v + h)² A^ν = 0`; about the vacuum `h = 0` it is the Proca equation
`∂_μF^{μν} + m_A² A^ν = 0`, `m_A = |e v|` (Higgs 1964, eq. (4), there in the variable
`B_μ = A_μ − (eφ₀)⁻¹∂_μ(Δφ₁)`, the linearized unitary-gauge potential).

**Not covered here.** The Goldstone mode `θ` being "eaten" as the longitudinal polarization of
`A_μ` (counting of degrees of freedom), the Lorenz condition `∂_νA^ν = 0` and the wave equation
`(□ + m_A²)A^ν = 0` that follow from the Proca equation, the field equation of `h`, the
non-abelian case and electroweak theory (PP-09), and quantization or radiative corrections.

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

-- ==== appended: R-PP08 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Partial derivative `∂_μ f (x)` of a differentiable field on space-time `ℝ^{1,3}` (Cartesian
coordinates `x^μ`, components indexed by `Fin 1 ⊕ Fin 3`). -/
noncomputable def spacetimePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 1 ⊕ Fin 3 → ℝ) → F) (x : Fin 1 ⊕ Fin 3 → ℝ) (μ : Fin 1 ⊕ Fin 3) : F :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Field strength `F_{μν} = ∂_μ A_ν − ∂_ν A_μ` from the derivatives `dA μ ν = ∂_μ A_ν`. -/
def fieldStrength (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  dA μ ν - dA ν μ

/-- Field strength with raised indices `F^{μν} = η^{μα} η^{νβ} F_{αβ}`. -/
noncomputable def raisedFieldStrength (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ α, ∑ β, η μ α * η ν β * fieldStrength dA α β

/-- Gauge potential with raised index `A^ν = η^{νβ} A_β`. -/
noncomputable def raiseIndex (A : Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ β, η ν β * A β

/-- The Maxwell term `−¼ F_{μν} F^{μν}`. -/
noncomputable def maxwellTerm (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  -(1 / 4) * ∑ μ, ∑ ν, fieldStrength dA μ ν * raisedFieldStrength dA μ ν

/-- The abelian Higgs Lagrangian density `−¼ F_{μν}F^{μν} + |D φ|² − V(φ)` as a function of the
values of `φ`, `∂_μ φ`, `A_μ` and `∂_μ A_ν` at a point. -/
noncomputable def abelianHiggsLagrangian (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  maxwellTerm dA + (kineticTerm e φ dφ A).re - higgsPotential lam v φ

/-- `∂L/∂A_ν`: partial derivative of the Lagrangian density in the value `A_ν`. -/
noncomputable def lagrangianPartialA (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  deriv (fun s => abelianHiggsLagrangian e lam v φ dφ (Function.update A ν s) dA) (A ν)

/-- `∂L/∂(∂_μ A_ν)`: partial derivative of the Lagrangian density in the value `∂_μ A_ν`. -/
noncomputable def lagrangianPartialDA (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  deriv (fun s => abelianHiggsLagrangian e lam v φ dφ A
    (Function.update dA μ (Function.update (dA μ) ν s))) (dA μ ν)

/-- The space-time derivative field `x ↦ (∂_μ A_ν)(x)` of a gauge potential. -/
noncomputable def gaugeGradient (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ)
    (x : Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  spacetimePartial (fun y => A y ν) x μ

/-- The Euler–Lagrange equation for `A_ν` of the abelian Higgs model in unitary gauge,
`∂_μ (∂L/∂(∂_μ A_ν)) = ∂L/∂A_ν`, for a real Higgs field `h` (`φ = (v + h)/√2`) and a gauge
potential `A` on space-time. -/
def gaugeFieldEulerLagrange (e lam v : ℝ) (h : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) : Prop :=
  ∀ x ν, ∑ μ, spacetimePartial (fun y => lagrangianPartialDA e lam v (unitaryField v (h y))
      (unitaryFieldDeriv (spacetimePartial h y)) (A y) (gaugeGradient A y) μ ν) x μ =
    lagrangianPartialA e lam v (unitaryField v (h x)) (unitaryFieldDeriv (spacetimePartial h x))
      (A x) (gaugeGradient A x) ν

/-- The Proca equation `∂_μ F^{μν} + m² A^ν = 0` for a vector field of mass `m`. -/
def procaEquation (m : ℝ) (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) : Prop :=
  ∀ x ν, ∑ μ, spacetimePartial (fun y => raisedFieldStrength (gaugeGradient A y) μ ν) x μ +
    m ^ 2 * raiseIndex (A x) ν = 0

/-! ### Gauge covariance and the unitary gauge -/

/-- **Gauge covariance of `|D φ|²`.** Under `φ = e^{iθ} ψ` (so `∂_μ φ = e^{iθ}(∂_μ ψ + i ∂_μθ ψ)`)
the kinetic term of `φ` with potential `A` equals that of `ψ` with `A_μ − ∂_μ θ / e`. -/
theorem kineticTerm_gauge {e : ℝ} (he : e ≠ 0) (θ : ℝ) (dθ : Fin 1 ⊕ Fin 3 → ℝ) (ψ : ℂ)
    (dψ : Fin 1 ⊕ Fin 3 → ℂ) (A : Fin 1 ⊕ Fin 3 → ℝ) :
    kineticTerm e (Complex.exp (θ * Complex.I) * ψ)
        (fun μ => Complex.exp (θ * Complex.I) * (dψ μ + Complex.I * dθ μ * ψ)) A =
      kineticTerm e ψ dψ (fun μ => A μ - dθ μ / e) := by
  have hcov : ∀ μ, covDeriv e (Complex.exp (θ * Complex.I) * ψ)
      (fun μ => Complex.exp (θ * Complex.I) * (dψ μ + Complex.I * dθ μ * ψ)) A μ =
      Complex.exp (θ * Complex.I) * covDeriv e ψ dψ (fun μ => A μ - dθ μ / e) μ := by
    intro μ
    have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he
    simp only [covDeriv]
    push_cast
    field_simp
    ring
  have hu : star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    have h0 : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, h0, Complex.exp_zero]
  simp only [kineticTerm, hcov]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [star_mul']
  linear_combination (↑(η μ ν) * star (covDeriv e ψ dψ (fun μ => A μ - dθ μ / e) μ) *
    covDeriv e ψ dψ (fun μ => A μ - dθ μ / e) ν) * hu

/-- A continuous logarithm of a nowhere-zero continuous map on space-time (`ℝ⁴` is simply
connected and `exp : ℂ → ℂ ∖ {0}` is a covering map). -/
private lemma exists_continuous_log {φ : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ} (hφ : Continuous φ)
    (hφ0 : ∀ x, φ x ≠ 0) : ∃ L : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = φ x := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨φ, hφ⟩ (a₀ := 0) (e₀ := Complex.log (φ 0)) (Complex.exp_log (hφ0 0))
    (fun x => hφ0 x)
  exact ⟨F, F.continuous, fun x => congrFun hF x⟩

/-- A continuous logarithm of a `C^n` nowhere-zero map is `C^n`: near each point it differs from a
branch `log (φ y / φ x₀)` by a constant. -/
private lemma contDiff_of_exp_eq {n : WithTop ℕ∞} {φ L : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ}
    (hφ : ContDiff ℝ n φ) (hL : Continuous L) (hexp : ∀ x, Complex.exp (L x) = φ x) :
    ContDiff ℝ n L := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have hφ0 : ∀ x, φ x ≠ 0 := fun x => hexp x ▸ Complex.exp_ne_zero _
  set g : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ := fun y => L x₀ + Complex.log (φ y / φ x₀) with hg
  have hslit : (φ x₀ / φ x₀) ∈ Complex.slitPlane := by
    rw [div_self (hφ0 x₀)]; exact Complex.one_mem_slitPlane
  have hφc : ContinuousAt (fun y => φ y / φ x₀) x₀ :=
    (hφ.continuous.div_const _).continuousAt
  have hgc : ContinuousAt g x₀ :=
    continuousAt_const.add ((continuousAt_clog hslit).comp (f := fun y => φ y / φ x₀) hφc)
  have hgx : g x₀ = L x₀ := by simp [hg, div_self (hφ0 x₀)]
  -- `L − g` is continuous at `x₀`, vanishes there and takes values in `2πiℤ`
  have hd : ContinuousAt (fun y => L y - g y) x₀ := hL.continuousAt.sub hgc
  have hev : ∀ᶠ y in nhds x₀, ‖L y - g y‖ < 2 * Real.pi := by
    have h0 : L x₀ - g x₀ = 0 := by rw [hgx, sub_self]
    have hlt : ‖L x₀ - g x₀‖ < 2 * Real.pi := by rw [h0, norm_zero]; positivity
    exact hd.norm.eventually (gt_mem_nhds hlt)
  have hEq : L =ᶠ[nhds x₀] g := by
    filter_upwards [hev] with y hy
    have hexp1 : Complex.exp (L y - g y) = 1 := by
      rw [Complex.exp_sub, hexp, hg]
      simp only
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hφ0 y) (hφ0 x₀)), hexp]
      field_simp [hφ0 x₀, hφ0 y]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp1
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      have hn : ‖L y - g y‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, norm_mul, Complex.norm_intCast]
        simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      have : 2 * Real.pi ≤ ‖L y - g y‖ := by
        rw [hn]; nlinarith [Real.pi_pos]
      linarith
    rw [hk0] at hk
    simpa [sub_eq_zero] using hk
  refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
  refine contDiffAt_const.add ?_
  have hlog : ContDiffAt ℝ n Complex.log (φ x₀ / φ x₀) :=
    (Complex.contDiffAt_log hslit).restrict_scalars ℝ
  exact hlog.comp x₀ ((hφ.div_const _).contDiffAt)

/-- **Existence of the unitary gauge.** A nowhere-zero `C^n` (`n ≥ 1`) complex field on space-time
has a global smooth polar form `φ = e^{iθ} ρ/√2` with `C^n` real `ρ > 0` and `θ`. The gauge
transformation `φ ↦ e^{−iθ} φ`, `A_μ ↦ A_μ − ∂_μθ/e` brings it to unitary gauge
`φ' = (v + h)/√2` with `h = ρ − v`, and leaves `|D φ|²` unchanged. -/
theorem exists_unitaryGauge {n : WithTop ℕ∞} (hn : n ≠ 0) {e : ℝ} (he : e ≠ 0) (v : ℝ)
    {φ : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ} (hφ : ContDiff ℝ n φ) (hφ0 : ∀ x, φ x ≠ 0)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    ∃ ρ θ : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ, ContDiff ℝ n ρ ∧ ContDiff ℝ n θ ∧ (∀ x, 0 < ρ x) ∧
      (∀ x, φ x = Complex.exp (θ x * Complex.I) * unitaryField v (ρ x - v)) ∧
      ∀ x, kineticTerm e (φ x) (spacetimePartial φ x) (A x) =
        kineticTerm e (unitaryField v (ρ x - v)) (unitaryFieldDeriv (spacetimePartial ρ x))
          (fun μ => A x μ - spacetimePartial θ x μ / e) := by
  obtain ⟨L, hLc, hexp⟩ := exists_continuous_log hφ.continuous hφ0
  have hL : ContDiff ℝ n L := contDiff_of_exp_eq hφ hLc hexp
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨fun x => Real.sqrt 2 * Real.exp (L x).re, fun x => (L x).im,
    contDiff_const.mul (Real.contDiff_exp.comp (Complex.reCLM.contDiff.comp hL)),
    Complex.imCLM.contDiff.comp hL, fun x => by positivity, ?_, ?_⟩
  · -- polar form
    have hpol : ∀ x, φ x = Complex.exp ((L x).im * Complex.I) * unitaryField v
        (Real.sqrt 2 * Real.exp (L x).re - v) := by
      intro x
      rw [← hexp x, unitaryField]
      have : (v + (Real.sqrt 2 * Real.exp (L x).re - v)) / Real.sqrt 2 = Real.exp (L x).re := by
        field_simp; ring
      rw [this, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im (L x)]
      ring
    exact hpol
  · intro x
    have hdL : HasFDerivAt L (fderiv ℝ L x) x := (hL.differentiable hn x).hasFDerivAt
    -- derivatives of `φ`, `ρ`, `θ` in direction `μ`
    have hφd : ∀ μ, spacetimePartial φ x μ = φ x * fderiv ℝ L x (Pi.single μ 1) := by
      intro μ
      have : HasFDerivAt (fun y => Complex.exp (L y)) (Complex.exp (L x) • fderiv ℝ L x) x :=
        hdL.cexp
      have hfun : (fun y => Complex.exp (L y)) = φ := funext hexp
      rw [hfun] at this
      simp [spacetimePartial, this.fderiv, hexp x]
    have hρd : ∀ μ, spacetimePartial (fun x => Real.sqrt 2 * Real.exp (L x).re) x μ =
        Real.sqrt 2 * Real.exp (L x).re * (fderiv ℝ L x (Pi.single μ 1)).re := by
      intro μ
      have h1 : HasFDerivAt (fun y => (L y).re) (Complex.reCLM.comp (fderiv ℝ L x)) x :=
        Complex.reCLM.hasFDerivAt.comp x hdL
      have h2 := (h1.exp).const_mul (Real.sqrt 2)
      simp only [spacetimePartial, h2.fderiv]
      simp
      ring
    have hθd : ∀ μ, spacetimePartial (fun x => (L x).im) x μ =
        (fderiv ℝ L x (Pi.single μ 1)).im := by
      intro μ
      have h1 : HasFDerivAt (fun y => (L y).im) (Complex.imCLM.comp (fderiv ℝ L x)) x :=
        Complex.imCLM.hasFDerivAt.comp x hdL
      simp [spacetimePartial, h1.fderiv]
    have hψ : unitaryField v (Real.sqrt 2 * Real.exp (L x).re - v) = Real.exp (L x).re := by
      rw [unitaryField]
      congr 1
      field_simp; ring
    have hφx : φ x = Complex.exp ((L x).im * Complex.I) * (Real.exp (L x).re : ℂ) := by
      rw [← hexp x, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im (L x)]
      ring
    rw [← kineticTerm_gauge he]
    congr 1
    · rw [hψ, hφx]
    · funext μ
      simp only [unitaryFieldDeriv]
      rw [hφd μ, hρd μ, hθd μ, hψ, hφx]
      conv_lhs => rw [← Complex.re_add_im (fderiv ℝ L x (Pi.single μ 1))]
      push_cast
      field_simp

/-- **Kinetic term of a nowhere-zero field in unitary gauge.** With `ρ`, `θ` from
`exists_unitaryGauge`, `h = ρ − v` and `A'_μ = A_μ − ∂_μθ/e`,
`|D φ|² = ½ (∂h)·(∂h) + ½ e² (v + h)² A'·A'`. -/
theorem kineticTerm_eq_unitary_of_ne_zero {n : WithTop ℕ∞} (hn : n ≠ 0) {e : ℝ} (he : e ≠ 0)
    (v : ℝ) {φ : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ} (hφ : ContDiff ℝ n φ) (hφ0 : ∀ x, φ x ≠ 0)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    ∃ h θ : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ, ContDiff ℝ n h ∧ ContDiff ℝ n θ ∧
      (∀ x, φ x = Complex.exp (θ x * Complex.I) * unitaryField v (h x)) ∧
      ∀ x, kineticTerm e (φ x) (spacetimePartial φ x) (A x) =
        ((1 / 2 * minkowskiDot (spacetimePartial h x) (spacetimePartial h x) +
          1 / 2 * e ^ 2 * (v + h x) ^ 2 * minkowskiDot (fun μ => A x μ - spacetimePartial θ x μ / e)
            (fun μ => A x μ - spacetimePartial θ x μ / e) : ℝ) : ℂ) := by
  obtain ⟨ρ, θ, hρ, hθ, -, hpol, hkin⟩ := exists_unitaryGauge hn he v hφ hφ0 A
  have hdh : ∀ x, spacetimePartial (fun y => ρ y - v) x = spacetimePartial ρ x := by
    intro x; funext μ
    simp [spacetimePartial, fderiv_sub_const]
  refine ⟨fun y => ρ y - v, θ, hρ.sub contDiff_const, hθ, hpol, fun x => ?_⟩
  rw [hkin x, hdh x, kineticTerm_unitary]

/-! ### The gauge-field equation and the Proca equation -/

lemma raisedFieldStrength_eq (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) :
    raisedFieldStrength dA μ ν = η μ μ * η ν ν * fieldStrength dA μ ν := by
  simp only [raisedFieldStrength, minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]
  simp [ite_mul, Finset.sum_ite_eq]

lemma raiseIndex_eq (A : Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) :
    raiseIndex A ν = η ν ν * A ν := by
  simp only [raiseIndex, minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]
  simp [ite_mul, Finset.sum_ite_eq]

private lemma update_update_apply (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3)
    (s : ℝ) (α β : Fin 1 ⊕ Fin 3) :
    Function.update dA μ (Function.update (dA μ) ν s) α β =
      dA α β + (s - dA μ ν) * (if α = μ ∧ β = ν then 1 else 0) := by
  by_cases hα : α = μ
  · subst hα
    by_cases hβ : β = ν
    · subst hβ; simp
    · simp [hβ]
  · simp [hα]

/-- **Canonical momentum of the gauge field.** `∂L/∂(∂_μ A_ν) = −F^{μν}` (only the Maxwell term
depends on `∂A`). -/
theorem lagrangianPartialDA_eq (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) :
    lagrangianPartialDA e lam v φ dφ A dA μ ν = -raisedFieldStrength dA μ ν := by
  set c : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ := fun α β =>
    (if α = μ ∧ β = ν then 1 else 0) - (if β = μ ∧ α = ν then 1 else 0) with hc
  have hF : ∀ s α β, fieldStrength (Function.update dA μ (Function.update (dA μ) ν s)) α β =
      fieldStrength dA α β + (s - dA μ ν) * c α β := by
    intro s α β
    simp only [fieldStrength, update_update_apply, hc]
    ring
  have hfun : (fun s => abelianHiggsLagrangian e lam v φ dφ A
      (Function.update dA μ (Function.update (dA μ) ν s))) =
      fun s => -(1 / 4) * ∑ α, ∑ β, η α α * η β β * (fieldStrength dA α β + (s - dA μ ν) * c α β) ^ 2
        + ((kineticTerm e φ dφ A).re - higgsPotential lam v φ) := by
    funext s
    simp only [abelianHiggsLagrangian, maxwellTerm, raisedFieldStrength_eq, hF]
    have : ∀ α β, (fieldStrength dA α β + (s - dA μ ν) * c α β) *
        (η α α * η β β * (fieldStrength dA α β + (s - dA μ ν) * c α β)) =
        η α α * η β β * (fieldStrength dA α β + (s - dA μ ν) * c α β) ^ 2 := fun _ _ => by ring
    simp only [this]
    ring
  have hder : HasDerivAt (fun s => -(1 / 4) * ∑ α, ∑ β, η α α * η β β *
      (fieldStrength dA α β + (s - dA μ ν) * c α β) ^ 2
        + ((kineticTerm e φ dφ A).re - higgsPotential lam v φ))
      (-(1 / 4) * ∑ α, ∑ β, η α α * η β β * (2 * fieldStrength dA α β * c α β)) (dA μ ν) := by
    refine HasDerivAt.add_const _ (HasDerivAt.const_mul _ ?_)
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_
    refine HasDerivAt.const_mul _ ?_
    have h1 : HasDerivAt (fun s => fieldStrength dA α β + (s - dA μ ν) * c α β) (c α β) (dA μ ν) := by
      simpa using (((hasDerivAt_id (dA μ ν)).sub_const (dA μ ν)).mul_const (c α β)).const_add
        (fieldStrength dA α β)
    convert h1.pow 2 using 1
    simp
  rw [lagrangianPartialDA, hfun, hder.deriv, raisedFieldStrength_eq]
  have hFanti : fieldStrength dA ν μ = -fieldStrength dA μ ν := by simp [fieldStrength]
  simp only [hc, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq', hFanti]
  ring

/-- **Current of the Higgs field in unitary gauge.** `∂L/∂A_ν = e² (v + h)² A^ν`; at the vacuum
`h = 0` this is `m_A² A^ν` with `m_A = |e v|`. -/
theorem lagrangianPartialA_unitary (e lam v h : ℝ) (dh A : Fin 1 ⊕ Fin 3 → ℝ)
    (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) :
    lagrangianPartialA e lam v (unitaryField v h) (unitaryFieldDeriv dh) A dA ν =
      e ^ 2 * (v + h) ^ 2 * raiseIndex A ν := by
  have hupd : ∀ s α, Function.update A ν s α = A α + (s - A ν) * (if α = ν then 1 else 0) := by
    intro s α
    by_cases hα : α = ν
    · subst hα; simp
    · simp [hα]
  have hdot : ∀ B : Fin 1 ⊕ Fin 3 → ℝ, minkowskiDot B B = ∑ α, η α α * B α ^ 2 := by
    intro B
    simp only [minkowskiDot, minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
    ring
  have hfun : (fun s => abelianHiggsLagrangian e lam v (unitaryField v h) (unitaryFieldDeriv dh)
      (Function.update A ν s) dA) =
      fun s => 1 / 2 * e ^ 2 * (v + h) ^ 2 * ∑ α, η α α * (A α + (s - A ν) * (if α = ν then 1 else 0)) ^ 2
        + (maxwellTerm dA + 1 / 2 * minkowskiDot dh dh - higgsPotential lam v (unitaryField v h)) := by
    funext s
    simp only [abelianHiggsLagrangian, kineticTerm_unitary, Complex.ofReal_re, hdot, hupd]
    ring
  have hder : HasDerivAt (fun s => 1 / 2 * e ^ 2 * (v + h) ^ 2 *
      ∑ α, η α α * (A α + (s - A ν) * (if α = ν then 1 else 0)) ^ 2
        + (maxwellTerm dA + 1 / 2 * minkowskiDot dh dh - higgsPotential lam v (unitaryField v h)))
      (1 / 2 * e ^ 2 * (v + h) ^ 2 * ∑ α, η α α * (2 * A α * (if α = ν then 1 else 0))) (A ν) := by
    refine HasDerivAt.add_const _ (HasDerivAt.const_mul _ ?_)
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.const_mul _ ?_
    have h1 : HasDerivAt (fun s => A α + (s - A ν) * (if α = ν then (1 : ℝ) else 0))
        (if α = ν then 1 else 0) (A ν) := by
      simpa using (((hasDerivAt_id (A ν)).sub_const (A ν)).mul_const
        (if α = ν then (1 : ℝ) else 0)).const_add (A α)
    convert h1.pow 2 using 1
    simp
  rw [lagrangianPartialA, hfun, hder.deriv, raiseIndex_eq]
  simp only [mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']
  ring

/-- **Field equation of the gauge field.** In unitary gauge the Euler–Lagrange equation for `A_ν`
is `∂_μ F^{μν} + e² (v + h)² A^ν = 0`. -/
theorem gaugeFieldEulerLagrange_iff (e lam v : ℝ) (h : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    gaugeFieldEulerLagrange e lam v h A ↔
      ∀ x ν, ∑ μ, spacetimePartial (fun y => raisedFieldStrength (gaugeGradient A y) μ ν) x μ +
        e ^ 2 * (v + h x) ^ 2 * raiseIndex (A x) ν = 0 := by
  have hL : ∀ x ν, ∑ μ, spacetimePartial (fun y => lagrangianPartialDA e lam v (unitaryField v (h y))
      (unitaryFieldDeriv (spacetimePartial h y)) (A y) (gaugeGradient A y) μ ν) x μ =
      -∑ μ, spacetimePartial (fun y => raisedFieldStrength (gaugeGradient A y) μ ν) x μ := by
    intro x ν
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [spacetimePartial, lagrangianPartialDA_eq, fderiv_fun_neg]
    rfl
  simp only [gaugeFieldEulerLagrange, hL, lagrangianPartialA_unitary]
  constructor
  · intro H x ν; linarith [H x ν]
  · intro H x ν; linarith [H x ν]

/-- **Proca equation at the vacuum.** About the vacuum `h = 0` the gauge-field equation of the
abelian Higgs model is the Proca equation `∂_μ F^{μν} + m_A² A^ν = 0` with `m_A = |e v|`. -/
theorem gaugeFieldEulerLagrange_vacuum_iff_proca (e lam v : ℝ)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    gaugeFieldEulerLagrange e lam v (fun _ => 0) A ↔ procaEquation (gaugeBosonMass e v) A := by
  rw [gaugeFieldEulerLagrange_iff, procaEquation, gaugeBosonMass_sq]
  simp only [add_zero, mul_pow]

end Coelestis.ParticlePhysics
