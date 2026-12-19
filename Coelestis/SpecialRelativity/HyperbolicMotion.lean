import Mathlib

/-!
# SR-16 · Hyperbolic motion under constant proper acceleration and Rindler coordinates (proof)

Proof of the statements in `CoelestisStatements/SpecialRelativity/HyperbolicMotion.lean`, under the
same names. 1+1 Minkowski space with coordinates `(t, x)`, metric `-c² dt² + dx²`, `c > 0`, `a > 0`.

Proof sketch:
1. The explicit worldline `t = (c/a) sinh(aτ/c)`, `x = (c²/a) cosh(aτ/c)`: the hyperbola, unit-speed
   and acceleration identities all reduce to `cosh² - sinh² = 1` after computing the derivatives.
2. Uniqueness: for a `C²` worldline with `-c² ṫ² + ẋ² = -c²`, `ṫ > 0`, define the rapidity
   `θ = arsinh (ẋ / c)`; then `ṫ = cosh θ`, `ẋ = c sinh θ`, and the acceleration condition becomes
   `θ'² = (a/c)²`. `θ'` is continuous, so by the intermediate value theorem it has constant sign,
   `θ' = b/c` with `b = ±a`; integrating twice gives the shifted, boosted hyperbola. Initial data at
   rest at `(0, c²/a)` with `ẍ(0) > 0` then fix `θ(0) = 0`, `b = a` and the constants.
3. Rindler chart: injectivity from `x² - c²t² = ρ²` and injectivity of `sinh`; surjectivity with
   `ρ = √(x² - c²t²)`, `η = (c/a) arsinh (ct/ρ)`; the metric pullback by computing the Fréchet
   derivative with `HasFDerivAt.prodMk` and `cosh² - sinh² = 1`.
4. Horizon: on the worldline `x - ct = (c²/a) e^{-aτ/c} > 0` and `x + ct = (c²/a) e^{aτ/c}`; an event is
   in the causal past of some worldline point iff its `x - ct` exceeds one value and its `x + ct`
   is below the other, which is possible iff `ct < x`. The frontier of the open wedge is computed
   from `closure {|ct| < x} = {|ct| ≤ x}` (approach along `x + ε`).

Catalogue id SR-16 (propositions SR-16.1 … SR-16.11).
-/

namespace Coelestis.SpecialRelativity

open Real Filter Topology

/-- Time coordinate of the uniformly accelerated worldline, proper time `τ`:
`t(τ) = (c/a) sinh(aτ/c)`. -/
noncomputable def hyperbolicTime (c a τ : ℝ) : ℝ := c / a * sinh (a * τ / c)

/-- Space coordinate of the uniformly accelerated worldline: `x(τ) = (c²/a) cosh(aτ/c)`. -/
noncomputable def hyperbolicPos (c a τ : ℝ) : ℝ := c ^ 2 / a * cosh (a * τ / c)

/-- The right Rindler wedge `{(t, x) | |ct| < x}`. -/
def rindlerWedge (c : ℝ) : Set (ℝ × ℝ) := {q | |c * q.1| < q.2}

/-- The Rindler chart `(ρ, η) ↦ (t, x) = ((ρ/c) sinh(aη/c), ρ cosh(aη/c))`. -/
noncomputable def rindlerChart (c a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / c * sinh (a * p.2 / c), p.1 * cosh (a * p.2 / c))

/-- The Minkowski bilinear form `-c² t₁ t₂ + x₁ x₂` on `ℝ × ℝ` (coordinates `(t, x)`). -/
def minkowskiForm (c : ℝ) (v w : ℝ × ℝ) : ℝ := -c ^ 2 * v.1 * w.1 + v.2 * w.2

/-! ### The explicit hyperbolic worldline -/

/-- **SR-16.1 · The worldline lies on a hyperbola.** `x(τ)² - c² t(τ)² = c⁴/a²`. -/
theorem hyperbolic_worldline_on_hyperbola (c a τ : ℝ) :
    hyperbolicPos c a τ ^ 2 - c ^ 2 * hyperbolicTime c a τ ^ 2 = c ^ 4 / a ^ 2 := by
  unfold hyperbolicPos hyperbolicTime
  have key : (c ^ 2 / a * cosh (a * τ / c)) ^ 2 - c ^ 2 * (c / a * sinh (a * τ / c)) ^ 2 =
      c ^ 4 / a ^ 2 * (cosh (a * τ / c) ^ 2 - sinh (a * τ / c) ^ 2) := by ring
  rw [key, cosh_sq_sub_sinh_sq, mul_one]

private theorem hasDerivAt_hyperbolicTime {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    HasDerivAt (hyperbolicTime c a) (cosh (a * τ / c)) τ := by
  have h := (((hasDerivAt_id' τ).const_mul a).div_const c).sinh.const_mul (c / a)
  exact h.congr_deriv (by field_simp)

private theorem hasDerivAt_hyperbolicPos {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    HasDerivAt (hyperbolicPos c a) (c * sinh (a * τ / c)) τ := by
  have h := (((hasDerivAt_id' τ).const_mul a).div_const c).cosh.const_mul (c ^ 2 / a)
  exact h.congr_deriv (by field_simp)

private theorem deriv_hyperbolicTime {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    deriv (hyperbolicTime c a) = fun τ => cosh (a * τ / c) :=
  funext fun τ => (hasDerivAt_hyperbolicTime hc ha τ).deriv

private theorem deriv_hyperbolicPos {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    deriv (hyperbolicPos c a) = fun τ => c * sinh (a * τ / c) :=
  funext fun τ => (hasDerivAt_hyperbolicPos hc ha τ).deriv

private theorem deriv2_hyperbolicTime {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    deriv (deriv (hyperbolicTime c a)) τ = a / c * sinh (a * τ / c) := by
  rw [deriv_hyperbolicTime hc ha]
  have h := (((hasDerivAt_id' τ).const_mul a).div_const c).cosh
  rw [h.deriv]; ring

private theorem deriv2_hyperbolicPos {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    deriv (deriv (hyperbolicPos c a)) τ = a * cosh (a * τ / c) := by
  rw [deriv_hyperbolicPos hc ha]
  have h := ((((hasDerivAt_id' τ).const_mul a).div_const c).sinh).const_mul c
  rw [h.deriv]; field_simp

/-- **SR-16.2 · `τ` is proper time.** The four-velocity `(ṫ, ẋ)` has Minkowski norm
`-c² ṫ² + ẋ² = -c²` and is future-directed (`ṫ > 0`). -/
theorem hyperbolic_worldline_proper_time {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    -c ^ 2 * deriv (hyperbolicTime c a) τ ^ 2 + deriv (hyperbolicPos c a) τ ^ 2 = -c ^ 2 ∧
      0 < deriv (hyperbolicTime c a) τ := by
  rw [deriv_hyperbolicTime hc ha, deriv_hyperbolicPos hc ha]
  refine ⟨?_, cosh_pos _⟩
  linear_combination (-c ^ 2) * cosh_sq_sub_sinh_sq (a * τ / c)

/-- **SR-16.3 · Constant proper acceleration.** The four-acceleration `(ẗ, ẍ)` has constant
Minkowski norm `-c² ẗ² + ẍ² = a²` and is Minkowski-orthogonal to the four-velocity. -/
theorem hyperbolic_worldline_proper_acceleration {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    -c ^ 2 * deriv (deriv (hyperbolicTime c a)) τ ^ 2
        + deriv (deriv (hyperbolicPos c a)) τ ^ 2 = a ^ 2 ∧
      -c ^ 2 * deriv (hyperbolicTime c a) τ * deriv (deriv (hyperbolicTime c a)) τ
        + deriv (hyperbolicPos c a) τ * deriv (deriv (hyperbolicPos c a)) τ = 0 := by
  rw [deriv2_hyperbolicTime hc ha, deriv2_hyperbolicPos hc ha, deriv_hyperbolicTime hc ha,
    deriv_hyperbolicPos hc ha]
  constructor
  · have key : -c ^ 2 * (a / c * sinh (a * τ / c)) ^ 2 + (a * cosh (a * τ / c)) ^ 2 =
        a ^ 2 * (cosh (a * τ / c) ^ 2 - sinh (a * τ / c) ^ 2) := by field_simp; ring
    rw [key, cosh_sq_sub_sinh_sq, mul_one]
  · field_simp; ring

/-! ### Uniqueness: every worldline of constant proper acceleration is hyperbolic -/

/-- **SR-16.4 · Every worldline of constant proper acceleration is hyperbolic.** A `C²` worldline
`τ ↦ (t, x)` parametrized by proper time (`-c² ṫ² + ẋ² = -c²`, `ṫ > 0`) whose four-acceleration has
constant norm `a²` is, for some sign `b = ±a`, rapidity offset `θ₀` and event `(t₀, x₀)`,
`t = t₀ + (c/b) sinh(θ₀ + bτ/c)`, `x = x₀ + (c²/b) cosh(θ₀ + bτ/c)`. -/
theorem constant_proper_acceleration_classification {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {t x : ℝ → ℝ} (hSmoothT : ContDiff ℝ 2 t) (hSmoothX : ContDiff ℝ 2 x)
    (hProper : ∀ τ, -c ^ 2 * deriv t τ ^ 2 + deriv x τ ^ 2 = -c ^ 2)
    (hFuture : ∀ τ, 0 < deriv t τ)
    (hAccel : ∀ τ, -c ^ 2 * deriv (deriv t) τ ^ 2 + deriv (deriv x) τ ^ 2 = a ^ 2) :
    ∃ b θ₀ t₀ x₀ : ℝ, (b = a ∨ b = -a) ∧
      ∀ τ, t τ = t₀ + c / b * sinh (θ₀ + b * τ / c) ∧
        x τ = x₀ + c ^ 2 / b * cosh (θ₀ + b * τ / c) := by
  have hc0 : c ≠ 0 := hc.ne'
  -- regularity
  have hT := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) t from hSmoothT)
  have hX := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) x from hSmoothX)
  have hT' := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv t) from hT.2.2)
  have hX' := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv x) from hX.2.2)
  have dT : Differentiable ℝ t := hT.1
  have dX : Differentiable ℝ x := hX.1
  have dT' : Differentiable ℝ (deriv t) := hT'.1
  have dX' : Differentiable ℝ (deriv x) := hX'.1
  have cT' : Continuous (deriv t) := dT'.continuous
  have cX'' : Continuous (deriv (deriv x)) := hX'.2.2.continuous
  -- rapidity
  set θ : ℝ → ℝ := fun τ => arsinh (deriv x τ / c) with hθ
  have hsqrt : ∀ τ, √(1 + (deriv x τ / c) ^ 2) = deriv t τ := by
    intro τ
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (hFuture τ)]
    have := hProper τ
    field_simp
    linear_combination -this
  have hcoshθ : ∀ τ, cosh (θ τ) = deriv t τ := fun τ => by
    simp only [hθ, cosh_arsinh, hsqrt]
  have hsinhθ : ∀ τ, c * sinh (θ τ) = deriv x τ := fun τ => by
    simp only [hθ, sinh_arsinh]; field_simp
  set ω : ℝ → ℝ := fun τ => deriv (deriv x) τ / (c * deriv t τ) with hω
  have hθd : ∀ τ, HasDerivAt θ (ω τ) τ := by
    intro τ
    have h := ((dX' τ).hasDerivAt.div_const c).arsinh
    refine h.congr_deriv ?_
    rw [hsqrt, smul_eq_mul, hω]
    have := hFuture τ
    field_simp
  have cω : Continuous ω :=
    cX''.div (continuous_const.mul cT') fun τ => mul_ne_zero hc0 (hFuture τ).ne'
  -- second derivatives in terms of the rapidity
  have hT'eq : deriv t = fun τ => cosh (θ τ) := funext fun τ => (hcoshθ τ).symm
  have hTdd : ∀ τ, deriv (deriv t) τ = sinh (θ τ) * ω τ := by
    intro τ; rw [hT'eq]; exact ((hθd τ).cosh).deriv
  have hXdd : ∀ τ, deriv (deriv x) τ = c * cosh (θ τ) * ω τ := by
    intro τ; rw [hω, hcoshθ]; have := hFuture τ; field_simp
  have hωsq : ∀ τ, ω τ ^ 2 = (a / c) ^ 2 := by
    intro τ
    have h := hAccel τ
    rw [hTdd, hXdd] at h
    have key : -c ^ 2 * (sinh (θ τ) * ω τ) ^ 2 + (c * cosh (θ τ) * ω τ) ^ 2
        = c ^ 2 * ω τ ^ 2 * (cosh (θ τ) ^ 2 - sinh (θ τ) ^ 2) := by ring
    rw [key, cosh_sq_sub_sinh_sq, mul_one] at h
    field_simp; linear_combination h
  have hac : 0 < a / c := div_pos ha hc
  have hω01 : ∀ τ, ω τ = a / c ∨ ω τ = -(a / c) := fun τ => sq_eq_sq_iff_eq_or_eq_neg.mp (hωsq τ)
  -- the rapidity rate is constant (intermediate value theorem)
  have hωconst : ∀ τ, ω τ = ω 0 := by
    intro τ
    have noZero : ∀ s, ω s ≠ 0 := fun s hs => by
      have := hωsq s; rw [hs] at this; nlinarith
    rcases hω01 τ with h1 | h1 <;> rcases hω01 0 with h2 | h2
    · rw [h1, h2]
    · obtain ⟨s, hs⟩ := intermediate_value_univ 0 τ cω
        (show (0 : ℝ) ∈ Set.Icc (ω 0) (ω τ) from ⟨by rw [h2]; linarith, by rw [h1]; linarith⟩)
      exact absurd hs (noZero s)
    · obtain ⟨s, hs⟩ := intermediate_value_univ τ 0 cω
        (show (0 : ℝ) ∈ Set.Icc (ω τ) (ω 0) from ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩)
      exact absurd hs (noZero s)
    · rw [h1, h2]
  set b := c * ω 0 with hb
  have hbω : ω 0 = b / c := by rw [hb]; field_simp
  have hbab : b = a ∨ b = -a := by
    rcases hω01 0 with h | h <;> [left; right] <;> rw [hb, h] <;> field_simp
  have hb0 : b ≠ 0 := by rcases hbab with h | h <;> rw [h] <;> [exact ha.ne'; exact neg_ne_zero.mpr ha.ne']
  -- the rapidity is affine
  have hθaff : ∀ τ, θ τ = θ 0 + b * τ / c := by
    intro τ
    have hg : ∀ s, HasDerivAt (fun s => θ s - b * s / c) 0 s := by
      intro s
      have := ((hθd s).sub (((hasDerivAt_id' s).const_mul b).div_const c))
      refine this.congr_deriv ?_
      rw [hωconst, hbω]; ring
    have := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) τ 0
    rw [mul_zero, zero_div, sub_zero] at this
    linarith
  -- integrate once more
  have hφ : ∀ τ, HasDerivAt (fun s => θ 0 + b * s / c) (b / c) τ := fun τ => by
    have := (((hasDerivAt_id' τ).const_mul b).div_const c).const_add (θ 0)
    exact this.congr_deriv (by ring)
  refine ⟨b, θ 0, t 0 - c / b * sinh (θ 0 + b * 0 / c), x 0 - c ^ 2 / b * cosh (θ 0 + b * 0 / c),
    hbab, fun τ => ⟨?_, ?_⟩⟩
  · have hg : ∀ s, HasDerivAt (fun s => t s - c / b * sinh (θ 0 + b * s / c)) 0 s := by
      intro s
      refine ((dT s).hasDerivAt.sub ((hφ s).sinh.const_mul (c / b))).congr_deriv ?_
      rw [← hθaff, ← hcoshθ]; field_simp; ring
    have := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) τ 0
    linarith
  · have hg : ∀ s, HasDerivAt (fun s => x s - c ^ 2 / b * cosh (θ 0 + b * s / c)) 0 s := by
      intro s
      refine ((dX s).hasDerivAt.sub ((hφ s).cosh.const_mul (c ^ 2 / b))).congr_deriv ?_
      rw [← hθaff, ← hsinhθ]; field_simp; ring
    have := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) τ 0
    linarith


/-- **SR-16.5 · Uniqueness from rest.** If in addition the worldline starts at rest at
`(t, x) = (0, c²/a)` and accelerates towards `+x` (`ẍ(0) > 0`), it is the explicit hyperbolic
worldline `t = (c/a) sinh(aτ/c)`, `x = (c²/a) cosh(aτ/c)`. -/
theorem constant_proper_acceleration_unique {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {t x : ℝ → ℝ} (hSmoothT : ContDiff ℝ 2 t) (hSmoothX : ContDiff ℝ 2 x)
    (hProper : ∀ τ, -c ^ 2 * deriv t τ ^ 2 + deriv x τ ^ 2 = -c ^ 2)
    (hFuture : ∀ τ, 0 < deriv t τ)
    (hAccel : ∀ τ, -c ^ 2 * deriv (deriv t) τ ^ 2 + deriv (deriv x) τ ^ 2 = a ^ 2)
    (hStartT : t 0 = 0) (hStartX : x 0 = c ^ 2 / a) (hAtRest : deriv x 0 = 0)
    (hAccelRight : 0 < deriv (deriv x) 0) :
    t = hyperbolicTime c a ∧ x = hyperbolicPos c a := by
  have hc0 := hc.ne'
  obtain ⟨b, θ₀, t₀, x₀, hb, hform⟩ :=
    constant_proper_acceleration_classification hc ha hSmoothT hSmoothX hProper hFuture hAccel
  have hb0 : b ≠ 0 := by rcases hb with h | h <;> rw [h] <;> [exact ha.ne'; exact neg_ne_zero.mpr ha.ne']
  have hφ : ∀ τ, HasDerivAt (fun s => θ₀ + b * s / c) (b / c) τ := fun τ => by
    have := (((hasDerivAt_id' τ).const_mul b).div_const c).const_add θ₀
    exact this.congr_deriv (by ring)
  have hxfun : x = fun τ => x₀ + c ^ 2 / b * cosh (θ₀ + b * τ / c) := funext fun τ => (hform τ).2
  have htfun : t = fun τ => t₀ + c / b * sinh (θ₀ + b * τ / c) := funext fun τ => (hform τ).1
  have hdx : deriv x = fun τ => c * sinh (θ₀ + b * τ / c) := by
    rw [hxfun]; funext τ
    exact (((hφ τ).cosh.const_mul (c ^ 2 / b)).const_add x₀).deriv.trans (by field_simp)
  have hddx : deriv (deriv x) 0 = b * cosh θ₀ := by
    rw [hdx]
    have := ((hφ 0).sinh.const_mul c).deriv
    rw [this]; simp; field_simp
  have hθ₀ : θ₀ = 0 := by
    have := hAtRest; rw [hdx] at this
    simp only [mul_zero, zero_div, add_zero] at this
    exact sinh_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc0)
  have hba : b = a := by
    rcases hb with h | h
    · exact h
    · rw [hddx, h] at hAccelRight
      nlinarith [cosh_pos θ₀]
  subst hθ₀ hba
  have ht₀ : t₀ = 0 := by have := hStartT; rw [htfun] at this; simpa using this
  have hx₀ : x₀ = 0 := by
    have := hStartX; rw [hxfun] at this; simp at this; linarith
  subst ht₀ hx₀
  refine ⟨?_, ?_⟩ <;> [rw [htfun]; rw [hxfun]] <;> funext τ <;>
    simp [hyperbolicTime, hyperbolicPos]

/-! ### The Rindler chart -/

private theorem abs_sinh_lt_cosh_aux (θ : ℝ) : |sinh θ| < cosh θ := by
  have h1 := cosh_sub_sinh θ
  have h2 := cosh_add_sinh θ
  have e1 := exp_pos (-θ)
  have e2 := exp_pos θ
  rw [abs_lt]; constructor <;> linarith

/-- **SR-16.6 · The Rindler chart covers the right wedge.** `(ρ, η) ↦ ((ρ/c) sinh(aη/c), ρ cosh(aη/c))`
is a bijection from `{ρ > 0} × ℝ` onto the wedge `{(t, x) | |ct| < x}`. -/
theorem rindlerChart_bijOn {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Set.BijOn (rindlerChart c a) {p | 0 < p.1} (rindlerWedge c) := by
  have hc0 := hc.ne'
  have ha0 := ha.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [rindlerWedge, rindlerChart, Set.mem_ofPred_eq]
    rw [show c * (p.1 / c * sinh (a * p.2 / c)) = p.1 * sinh (a * p.2 / c) by field_simp,
      abs_mul, abs_of_pos hp]
    exact mul_lt_mul_of_pos_left (abs_sinh_lt_cosh_aux _) hp
  · intro p hp q hq hpq
    simp only [Set.mem_ofPred_eq] at hp hq
    simp only [rindlerChart, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    have h1' : p.1 * sinh (a * p.2 / c) = q.1 * sinh (a * q.2 / c) := by
      field_simp at h1; linarith
    have hsq : p.1 ^ 2 = q.1 ^ 2 := by
      have e1 := cosh_sq_sub_sinh_sq (a * p.2 / c)
      have e2 := cosh_sq_sub_sinh_sq (a * q.2 / c)
      have : p.1 ^ 2 = (p.1 * cosh (a * p.2 / c)) ^ 2 - (p.1 * sinh (a * p.2 / c)) ^ 2 := by
        linear_combination (-p.1 ^ 2) * e1
      rw [this, h2, h1']
      linear_combination q.1 ^ 2 * e2
    have hρ : p.1 = q.1 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.1 + q.1)]
    rw [hρ] at h1'
    have hs := sinh_injective (mul_left_cancel₀ hq.ne' h1')
    have : p.2 = q.2 := by field_simp at hs; exact hs
    exact Prod.ext hρ this
  · intro q hq
    simp only [rindlerWedge, Set.mem_ofPred_eq] at hq
    have hx : 0 < q.2 := lt_of_le_of_lt (abs_nonneg _) hq
    set ρ := √(q.2 ^ 2 - (c * q.1) ^ 2) with hρ
    have hρsq : 0 < q.2 ^ 2 - (c * q.1) ^ 2 := by
      have := sq_lt_sq' (by linarith [neg_abs_le (c * q.1)]) (le_abs_self (c * q.1) |>.trans_lt hq)
      nlinarith [sq_abs (c * q.1), abs_nonneg (c * q.1)]
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρsq
    have hρ2 : ρ ^ 2 = q.2 ^ 2 - (c * q.1) ^ 2 := Real.sq_sqrt hρsq.le
    refine ⟨(ρ, c / a * arsinh (c * q.1 / ρ)), hρpos, ?_⟩
    have harg : a * (c / a * arsinh (c * q.1 / ρ)) / c = arsinh (c * q.1 / ρ) := by
      field_simp
    simp only [rindlerChart, harg, sinh_arsinh, cosh_arsinh]
    refine Prod.ext ?_ ?_
    · simp only; field_simp
    · simp only
      have : 1 + (c * q.1 / ρ) ^ 2 = (q.2 / ρ) ^ 2 := by
        field_simp; linarith
      rw [this, Real.sqrt_sq (div_pos hx hρpos).le]
      field_simp

/-- **SR-16.7 · Rindler metric.** The Rindler chart pulls the Minkowski metric `-c² dt² + dx²` back
to `ds² = -(aρ/c)² dη² + dρ²`: for tangent vectors `v = (dρ, dη)`, `w`, the Minkowski product of
the derivative images is `-(aρ/c)² v_η w_η + v_ρ w_ρ`. With `c = 1` this is `-a²ρ² dη² + dρ²`. -/
theorem rindlerChart_pullback {c a : ℝ} (hc : 0 < c) (p v w : ℝ × ℝ) :
    minkowskiForm c (fderiv ℝ (rindlerChart c a) p v) (fderiv ℝ (rindlerChart c a) p w) =
      -(a * p.1 / c) ^ 2 * v.2 * w.2 + v.1 * w.1 := by
  have hc0 := hc.ne'
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hu := hsnd.const_mul (a / c)
  have h1 := hfst.mul (hu.sinh.const_mul c⁻¹)
  have h2 := hfst.mul hu.cosh
  have h : HasFDerivAt (fun p : ℝ × ℝ =>
      (p.1 * (c⁻¹ * sinh (a / c * p.2)), p.1 * cosh (a / c * p.2))) _ p := h1.prodMk h2
  have hfun : rindlerChart c a = fun p : ℝ × ℝ =>
      (p.1 * (c⁻¹ * sinh (a / c * p.2)), p.1 * cosh (a / c * p.2)) := by
    funext q
    simp only [rindlerChart]
    rw [show a * q.2 / c = a / c * q.2 by ring]
    ext
    · simp only; ring
    · rfl
  rw [hfun, h.fderiv]
  simp [minkowskiForm]
  have e := cosh_sq_sub_sinh_sq (a / c * p.2)
  generalize sinh (a / c * p.2) = S at e ⊢
  generalize cosh (a / c * p.2) = C at e ⊢
  linear_combination (norm := (field_simp; ring)) (v.1 * w.1 - (a * p.1 / c) ^ 2 * v.2 * w.2) * e

/-- **SR-16.8 · Rindler observers.** The Rindler coordinate line `ρ = c²/a` is the hyperbolic
worldline, with `η` its proper time. -/
theorem rindlerChart_hyperbolic {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    rindlerChart c a (c ^ 2 / a, τ) = (hyperbolicTime c a τ, hyperbolicPos c a τ) := by
  have hc0 := hc.ne'
  simp only [rindlerChart, hyperbolicTime, hyperbolicPos]
  congr 1
  field_simp

/-! ### Horizons -/

private theorem hyperbolic_lightcone {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    hyperbolicPos c a τ - c * hyperbolicTime c a τ = c ^ 2 / a * exp (-(a * τ / c)) ∧
    hyperbolicPos c a τ + c * hyperbolicTime c a τ = c ^ 2 / a * exp (a * τ / c) := by
  unfold hyperbolicPos hyperbolicTime
  rw [cosh_eq, sinh_eq]
  constructor <;> field_simp <;> ring

/-- **SR-16.9 · Future horizon.** A signal (any causal curve, in particular light) from the event
`(tₑ, xₑ)` can reach the uniformly accelerated observer at some proper time iff `ctₑ < xₑ`.
Events on or beyond the null line `x = ct` are never seen. -/
theorem hyperbolic_future_horizon {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (tₑ xₑ : ℝ) :
    (∃ τ, |hyperbolicPos c a τ - xₑ| ≤ c * (hyperbolicTime c a τ - tₑ)) ↔ c * tₑ < xₑ := by
  have hk : 0 < c ^ 2 / a := by positivity
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := (hyperbolic_lightcone hc ha τ).1
    have := le_abs_self (hyperbolicPos c a τ - xₑ)
    have : 0 < c ^ 2 / a * exp (-(a * τ / c)) := by positivity
    nlinarith
  · intro hd
    set d := xₑ - c * tₑ with hdd
    have hd0 : 0 < d := by linarith
    set M := max (max (c ^ 2 / a / d) (|xₑ + c * tₑ| / (c ^ 2 / a))) 1 with hM
    have hM1 : 1 ≤ M := le_max_right _ _
    have hM0 : 0 < M := by linarith
    have hMa : c ^ 2 / a / d ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hMb : |xₑ + c * tₑ| / (c ^ 2 / a) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨c / a * log M, ?_⟩
    have harg : a * (c / a * log M) / c = log M := by field_simp
    obtain ⟨hu, hv⟩ := hyperbolic_lightcone hc ha (c / a * log M)
    rw [harg, exp_neg, exp_log hM0] at hu
    rw [harg, exp_log hM0] at hv
    have hu' : c ^ 2 / a * M⁻¹ ≤ d := by
      rw [div_le_iff₀ hd0] at hMa
      rw [← div_eq_mul_inv, div_le_iff₀ hM0]; linarith
    have hv' : xₑ + c * tₑ ≤ c ^ 2 / a * M := by
      rw [div_le_iff₀ hk] at hMb
      linarith [le_abs_self (xₑ + c * tₑ)]
    rw [abs_le]; constructor <;> linarith

/-- **SR-16.10 · Past horizon.** The uniformly accelerated observer can send a signal to the event
`(tₑ, xₑ)` iff `-xₑ < ctₑ`. Events on or behind the null line `x = -ct` are never reached. -/
theorem hyperbolic_past_horizon {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (tₑ xₑ : ℝ) :
    (∃ τ, |xₑ - hyperbolicPos c a τ| ≤ c * (tₑ - hyperbolicTime c a τ)) ↔ -xₑ < c * tₑ := by
  have hsym : ∀ τ, hyperbolicTime c a (-τ) = -hyperbolicTime c a τ ∧
      hyperbolicPos c a (-τ) = hyperbolicPos c a τ := fun τ => by
    unfold hyperbolicTime hyperbolicPos
    rw [show a * -τ / c = -(a * τ / c) by ring, sinh_neg, cosh_neg]; constructor <;> ring
  rw [show (-xₑ < c * tₑ) ↔ (c * (-tₑ) < xₑ) by constructor <;> intro h <;> linarith,
    ← hyperbolic_future_horizon hc ha]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨-τ, ?_⟩
    rw [(hsym τ).1, (hsym τ).2, abs_sub_comm]; linarith
  · rintro ⟨τ, hτ⟩
    refine ⟨-τ, ?_⟩
    rw [(hsym τ).1, (hsym τ).2, abs_sub_comm]; linarith

/-- **SR-16.11 · The wedge is bounded by null lines.** The topological boundary of the right wedge
`{|ct| < x}` is the set of events with `x ≥ 0` and `-c² t² + x² = 0`, the two half null lines
`x = |ct|`. -/
theorem frontier_rindlerWedge {c : ℝ} :
    frontier (rindlerWedge c) = {q : ℝ × ℝ | 0 ≤ q.2 ∧ -c ^ 2 * q.1 ^ 2 + q.2 ^ 2 = 0} := by
  have hcont1 : Continuous fun q : ℝ × ℝ => |c * q.1| := (continuous_const.mul continuous_fst).abs
  have hopen : IsOpen (rindlerWedge c) := isOpen_lt hcont1 continuous_snd
  have hcl : closure (rindlerWedge c) = {q : ℝ × ℝ | |c * q.1| ≤ q.2} := by
    apply Set.Subset.antisymm (closure_lt_subset_le hcont1 continuous_snd)
    intro q hq
    have ht : Tendsto (fun ε : ℝ => (q.1, q.2 + ε)) (𝓝[>] 0) (𝓝 q) := by
      have : Tendsto (fun ε : ℝ => (q.1, q.2 + ε)) (𝓝 0) (𝓝 (q.1, q.2 + 0)) :=
        (continuous_const.prodMk (continuous_const.add continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_ofPred_eq] at hq ⊢
    simp only [Set.mem_Ioi] at hε
    linarith
  rw [hopen.frontier_eq, hcl]
  ext q
  simp only [rindlerWedge, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have heq : |c * q.1| = q.2 := le_antisymm h1 h2
    refine ⟨heq ▸ abs_nonneg _, ?_⟩
    rw [← heq, sq_abs]; ring
  · rintro ⟨h1, h2⟩
    have : |c * q.1| = q.2 := by
      rw [← Real.sqrt_sq h1, ← Real.sqrt_sq_eq_abs]; congr 1; linarith
    exact ⟨this.le, this.ge⟩

end Coelestis.SpecialRelativity
