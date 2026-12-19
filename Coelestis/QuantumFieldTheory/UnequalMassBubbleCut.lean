import Mathlib

/-!
# QF-32 · Normal-threshold discontinuity of the unequal-mass scalar bubble

Theory: Cutkosky cutting rule for the one-loop scalar bubble with two
different internal masses, at the level of the Feynman-parameter
representation, together with the two-body phase-space (cut) side.

Setting and conventions.
* Masses `m₁ m₂ > 0`, external invariant `s : ℝ`.
* Feynman-parameter denominator `D(x) = x m₁² + (1 - x) m₂² - x (1 - x) s`.
* Källén function `λ(a, b, c) = a² + b² + c² - 2ab - 2bc - 2ca`.
* `unequalBubbleParam m₁ m₂ s ε = ∫_{[0,1]} log(D(x) - i ε) dx` with the
  principal branch `Complex.log`. Since `D` contains `-x(1-x) s`, giving `s`
  a small positive imaginary part gives `D` a negative one; the constant
  regulator `ε` is the standard stand-in. So `unequalBubbleParam … ε` is the
  `B(s + iε)` boundary value and `unequalBubbleParam … (-ε)` is `B(s - iε)`.
* `unequalBubbleJump m₁ m₂ s ε = B(s + iε) - B(s - iε)`.

Results.
* `unequal_bubble_disc_tendsto`: for every real `s`, as `ε → 0⁺` the jump
  converges to `unequalBubbleDiscLimit m₁ m₂ s`, which is
  `-2π i √λ(s, m₁², m₂²) / s` for `s > (m₁ + m₂)²` and `0` for
  `s ≤ (m₁ + m₂)²` (sign convention: upper minus lower boundary value with
  `B(s ± iε) = ∫ log(D ∓ iε)`). Above threshold `D < 0` exactly on an
  interval of length `√λ / s` inside `(0, 1)`; the jump of `log(y ∓ iε)` is
  `-2π i` for `y < 0` and `0` for `y > 0`, bounded by `2π`, and dominated
  convergence gives the limit. Both regulated integrals are genuine Bochner
  integrals of continuous functions, so no integrability of `log |D|` is needed.
* `unequal_two_body_phase_space`: the cut side. For every `g : ℝ → ℂ`,
  `∫_{ℝ³} g(E₁(p) + E₂(p)) / (4 E₁ E₂) d³p = ∫_{W > m₁+m₂} ρ(W) g(W) dW`
  with `E_i = √(|p|² + m_i²)` and `ρ(W) = π √λ(W², m₁², m₂²) / (2W²)`.
  This is the precise distributional meaning of
  `∫ d³p δ(√s - E₁ - E₂) / (4 E₁ E₂) = π √λ(s, m₁², m₂²) / (2s)` at `W = √s`.
  Proof: radial integration in `ℝ³`, then the one-dimensional change of
  variables `W = E₁ + E₂`, whose inverse is `|p| = √λ(W², m₁², m₂²) / (2W)`.
* `unequal_bubble_cutkosky`: above threshold the discontinuity equals
  `-4 i · ρ(√s)`, i.e. `-4i` times the two-body cut integral above.
* `unequal_bubble_equal_mass`: for `m₁ = m₂ = m` the discontinuity is
  `-2π i √(1 - 4m²/s)`.
* `unequal_bubble_disc_limit_continuous`: the discontinuity is continuous in
  `s`, in particular at the normal threshold.

Not covered: the reduction of the Lorentzian (or Wick-rotated) loop integral
to the Feynman-parameter logarithm, including the overall normalization and
the ultraviolet subtraction; the identification of the constant regulator
`ε` with an imaginary part of `s`; pseudothreshold and anomalous thresholds;
more than one loop or more than two propagators.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

/-- The Källén function `λ(a, b, c)`. -/
def unequalBubbleKallen (a b c : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a

/-- Feynman-parameter denominator of the unequal-mass scalar bubble. -/
def unequalBubbleDenominator (m₁ m₂ s x : ℝ) : ℝ :=
  x * m₁ ^ 2 + (1 - x) * m₂ ^ 2 - x * (1 - x) * s

/-- Regulated Feynman-parameter bubble `∫₀¹ log(D(x) - iε) dx`; for `ε > 0`
this is the boundary value `B(s + iε)`, and at `-ε` it is `B(s - iε)`. -/
noncomputable def unequalBubbleParam (m₁ m₂ s ε : ℝ) : ℂ :=
  ∫ x in Icc (0 : ℝ) 1, Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I)

/-- Regulated discontinuity `B(s + iε) - B(s - iε)`. -/
noncomputable def unequalBubbleJump (m₁ m₂ s ε : ℝ) : ℂ :=
  unequalBubbleParam m₁ m₂ s ε - unequalBubbleParam m₁ m₂ s (-ε)

/-- Closed form of the normal-threshold discontinuity. -/
noncomputable def unequalBubbleDiscLimit (m₁ m₂ s : ℝ) : ℂ :=
  if s ≤ (m₁ + m₂) ^ 2 then 0 else
    ((-(2 * Real.pi * Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s) : ℝ) : ℂ) * I

/-- Lower root of the Feynman-parameter denominator. -/
noncomputable def unequalBubbleRootLow (m₁ m₂ s : ℝ) : ℝ :=
  (s - m₁ ^ 2 + m₂ ^ 2 - Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2))) / (2 * s)

/-- Upper root of the Feynman-parameter denominator. -/
noncomputable def unequalBubbleRootHigh (m₁ m₂ s : ℝ) : ℝ :=
  (s - m₁ ^ 2 + m₂ ^ 2 + Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2))) / (2 * s)

/-- On-shell energy `√(p² + m²)` of momentum magnitude `p`. -/
noncomputable def unequalCutEnergy (m p : ℝ) : ℝ := Real.sqrt (p ^ 2 + m ^ 2)

/-- Two-body phase-space density `π √λ(W², m₁², m₂²) / (2W²)` in the total
centre-of-mass energy `W`. -/
noncomputable def unequalCutDensity (m₁ m₂ W : ℝ) : ℝ :=
  Real.pi * Real.sqrt (unequalBubbleKallen (W ^ 2) (m₁ ^ 2) (m₂ ^ 2)) / (2 * W ^ 2)

/-- The Källén function factorizes through the threshold and pseudothreshold. -/
theorem unequal_bubble_kallen_factor (m₁ m₂ s : ℝ) :
    unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2) = (s - (m₁ + m₂) ^ 2) * (s - (m₁ - m₂) ^ 2) := by
  unfold unequalBubbleKallen; ring

/-- Above threshold the Källén function is positive. -/
theorem unequal_bubble_kallen_pos (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) : 0 < unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2) := by
  rw [unequal_bubble_kallen_factor]
  have : (m₁ - m₂) ^ 2 < (m₁ + m₂) ^ 2 := by nlinarith
  exact mul_pos (by linarith) (by linarith)

/-- Above threshold `D(x) = s (x - x₋)(x - x₊)`. -/
theorem unequal_bubble_denominator_factor (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) (x : ℝ) :
    unequalBubbleDenominator m₁ m₂ s x =
      s * ((x - unequalBubbleRootLow m₁ m₂ s) * (x - unequalBubbleRootHigh m₁ m₂ s)) := by
  have hsp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hr := Real.sq_sqrt (unequal_bubble_kallen_pos m₁ m₂ s hm₁ hm₂ hs).le
  unfold unequalBubbleRootLow unequalBubbleRootHigh unequalBubbleDenominator
  set r := Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2))
  unfold unequalBubbleKallen at hr
  field_simp
  linear_combination hr

/-- Above threshold both roots lie in `(0, 1)` and are `√λ / s` apart. -/
theorem unequal_bubble_roots (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    0 < unequalBubbleRootLow m₁ m₂ s ∧
      unequalBubbleRootLow m₁ m₂ s < unequalBubbleRootHigh m₁ m₂ s ∧
      unequalBubbleRootHigh m₁ m₂ s < 1 ∧
      unequalBubbleRootHigh m₁ m₂ s - unequalBubbleRootLow m₁ m₂ s =
        Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s := by
  have hsp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hKp := unequal_bubble_kallen_pos m₁ m₂ s hm₁ hm₂ hs
  set r := Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) with hr_def
  have hr0 : 0 < r := Real.sqrt_pos.2 hKp
  have hlow : r < s - m₁ ^ 2 + m₂ ^ 2 := by
    have hA : 0 < s - m₁ ^ 2 + m₂ ^ 2 := by nlinarith
    rw [hr_def, Real.sqrt_lt' hA]
    unfold unequalBubbleKallen
    nlinarith [mul_pos hsp (pow_pos hm₂ 2)]
  have hhigh : r < s + m₁ ^ 2 - m₂ ^ 2 := by
    have hA : 0 < s + m₁ ^ 2 - m₂ ^ 2 := by nlinarith
    rw [hr_def, Real.sqrt_lt' hA]
    unfold unequalBubbleKallen
    nlinarith [mul_pos hsp (pow_pos hm₁ 2)]
  unfold unequalBubbleRootLow unequalBubbleRootHigh
  rw [← hr_def]
  refine ⟨div_pos (by linarith) (by positivity), ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith
  · field_simp; ring

/-- Above threshold `D(x) < 0` exactly on the open root interval. -/
theorem unequal_bubble_denominator_neg_iff (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) (x : ℝ) :
    unequalBubbleDenominator m₁ m₂ s x < 0 ↔
      x ∈ Ioo (unequalBubbleRootLow m₁ m₂ s) (unequalBubbleRootHigh m₁ m₂ s) := by
  have hsp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hab := (unequal_bubble_roots m₁ m₂ s hm₁ hm₂ hs).2.1
  rw [unequal_bubble_denominator_factor m₁ m₂ s hm₁ hm₂ hs, mul_neg_iff]
  simp only [hsp, hsp.not_gt, false_and, or_false, true_and, mul_neg_iff,
    sub_neg, sub_pos, mem_Ioo]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, h.2⟩
    · exact False.elim (lt_asymm hab (h.2.trans h.1))
  · exact Or.inl

/-- At or below threshold `D(x) > 0` on `[0, 1]` away from `x = m₂ / (m₁ + m₂)`. -/
theorem unequal_bubble_denominator_pos_below (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : s ≤ (m₁ + m₂) ^ 2) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hx₀ : x ≠ m₂ / (m₁ + m₂)) : 0 < unequalBubbleDenominator m₁ m₂ s x := by
  have hId : unequalBubbleDenominator m₁ m₂ s x =
      (x * m₁ - (1 - x) * m₂) ^ 2 + x * (1 - x) * ((m₁ + m₂) ^ 2 - s) := by
    unfold unequalBubbleDenominator; ring
  have hne : x * m₁ - (1 - x) * m₂ ≠ 0 := by
    intro h
    apply hx₀
    field_simp
    linarith
  rw [hId]
  have h1 : 0 ≤ x * (1 - x) * ((m₁ + m₂) ^ 2 - s) :=
    mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (by linarith)
  have h2 : 0 < (x * m₁ - (1 - x) * m₂) ^ 2 := by positivity
  linarith

private theorem unequal_bubble_mk (y ε : ℝ) :
    ((y : ℂ) - (ε : ℂ) * I) = (⟨y, -ε⟩ : ℂ) := by
  apply Complex.ext <;> simp

/-- Finite-regulator jump: the real parts cancel, leaving `-2 i arg(y + iε)`. -/
theorem unequal_bubble_log_jump (y ε : ℝ) (hε : 0 < ε) :
    Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I) =
      ((-2 * Complex.arg ((y : ℂ) + (ε : ℂ) * I) : ℝ) : ℂ) * I := by
  set z : ℂ := (y : ℂ) + (ε : ℂ) * I with hz
  have hzim : z.im = ε := by simp [hz]
  have hNe : z.arg ≠ Real.pi := fun h => hε.ne' (hzim ▸ (Complex.arg_eq_pi_iff.mp h).2)
  have hc : (y : ℂ) - (ε : ℂ) * I = conj z := by
    apply Complex.ext <;> simp [hz]
  have hd : (y : ℂ) - ((-ε : ℝ) : ℂ) * I = z := by
    rw [hz]; push_cast; ring
  rw [hc, hd, Complex.log_conj z hNe]
  apply Complex.ext
  · simp
  · simp [Complex.log_im]; ring

private theorem unequal_bubble_log_jump_norm (y ε : ℝ) (hε : 0 < ε) :
    ‖Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I)‖ ≤
      2 * Real.pi := by
  rw [unequal_bubble_log_jump y ε hε, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  norm_num
  exact Complex.abs_arg_le_pi _

/-- Pointwise boundary jump away from a zero of the denominator. -/
theorem unequal_bubble_log_jump_tendsto (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ =>
        Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 (if y < 0 then -(2 * Real.pi : ℂ) * I else 0)) := by
  let f : ℝ → ℂ := fun ε => (y : ℂ) + (ε : ℂ) * I
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = (y : ℂ) := by simp [f]
  have hPath : Tendsto f (𝓝[>] 0) (𝓝 (y : ℂ)) := by
    rw [← hf0]; exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hArg : Tendsto (fun ε => Complex.arg (f ε)) (𝓝[>] 0)
      (𝓝 (if y < 0 then Real.pi else 0)) := by
    by_cases hneg : y < 0
    · rw [ite_eq_left hneg]
      have hWithin : Tendsto f (𝓝[>] 0) (𝓝[{ w : ℂ | 0 ≤ w.im }] (y : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hPath, eventually_mem_nhdsWithin.mono fun ε hε => by
          simp only [mem_ofPred_eq, f]
          simpa using (le_of_lt (mem_Ioi.mp hε))⟩
      exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (by simpa using hneg) (Complex.ofReal_im y)).comp hWithin
    · have hp := lt_of_le_of_ne (le_of_not_gt hneg) hy.symm
      rw [ite_eq_right hneg]
      have hc := (Complex.continuousAt_arg (x := (y : ℂ)) (Or.inl (by simpa using hp))).tendsto
      rw [Complex.arg_ofReal_of_nonneg hp.le] at hc
      exact hc.comp hPath
  have hCont : Continuous (fun u : ℝ => ((-2 * u : ℝ) : ℂ) * I) := by fun_prop
  have hLim := (hCont.tendsto _).comp hArg
  have hEq : (fun ε => ((-2 * Complex.arg (f ε) : ℝ) : ℂ) * I) =ᶠ[𝓝[>] 0] (fun ε : ℝ =>
      Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (unequal_bubble_log_jump y ε hε).symm
  have hLim' : Tendsto (fun ε => ((-2 * Complex.arg (f ε) : ℝ) : ℂ) * I) (𝓝[>] 0)
      (𝓝 (if y < 0 then -(2 * Real.pi : ℂ) * I else 0)) := by
    by_cases hneg : y < 0 <;> simpa [Function.comp_def, hneg] using hLim
  exact hLim'.congr' hEq

private theorem unequal_bubble_denominator_continuous (m₁ m₂ s : ℝ) :
    Continuous (unequalBubbleDenominator m₁ m₂ s) := by
  unfold unequalBubbleDenominator; fun_prop

private theorem unequal_bubble_log_integrable (m₁ m₂ s ε : ℝ) (hε : ε ≠ 0) :
    IntegrableOn (fun x : ℝ =>
      Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I)) (Icc 0 1) := by
  have hc : Continuous (fun x : ℝ =>
      Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I)) := by
    refine Continuous.clog ?_ ?_
    · have := unequal_bubble_denominator_continuous m₁ m₂ s; fun_prop
    · intro x
      rw [Complex.mem_slitPlane_iff]
      right
      simpa using hε
  exact hc.integrableOn_Icc

/-- For `ε > 0` the regulated discontinuity is the integral of the pointwise jump. -/
private theorem unequal_bubble_jump_eq (m₁ m₂ s ε : ℝ) (hε : 0 < ε) :
    unequalBubbleJump m₁ m₂ s ε = ∫ x in Icc (0 : ℝ) 1,
      (Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I) -
        Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - ((-ε : ℝ) : ℂ) * I)) := by
  unfold unequalBubbleJump unequalBubbleParam
  rw [integral_sub (unequal_bubble_log_integrable m₁ m₂ s ε hε.ne')
    (unequal_bubble_log_integrable m₁ m₂ s (-ε) (neg_ne_zero.mpr hε.ne'))]

/-- Dominated convergence for the integrated jump, given its a.e. pointwise limit. -/
private theorem unequal_bubble_jump_dct (m₁ m₂ s : ℝ) (L : ℝ → ℂ)
    (hL : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), Tendsto (fun ε : ℝ =>
      Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I) -
        Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - ((-ε : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 (L x))) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (∫ x in Icc (0 : ℝ) 1, L x)) := by
  have hD := unequal_bubble_denominator_continuous m₁ m₂ s
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε x => Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I) -
        Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - ((-ε : ℝ) : ℂ) * I))
    (fun _ => 2 * Real.pi) ?_ ?_ (integrable_const _) hL
  · refine hDCT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (unequal_bubble_jump_eq m₁ m₂ s ε hε).symm
  · refine Eventually.of_forall fun ε => ?_
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.sub ?_ ?_
    · exact Complex.measurable_log.comp (by fun_prop)
    · exact Complex.measurable_log.comp (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall fun x => unequal_bubble_log_jump_norm _ ε hε

/-- Above threshold the discontinuity is `-2π i √λ(s, m₁², m₂²) / s`. -/
theorem unequal_bubble_disc_above (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (((-(2 * Real.pi * Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s) : ℝ) : ℂ)
        * I)) := by
  set a := unequalBubbleRootLow m₁ m₂ s
  set b := unequalBubbleRootHigh m₁ m₂ s
  obtain ⟨ha0, hab, hb1, hwidth⟩ := unequal_bubble_roots m₁ m₂ s hm₁ hm₂ hs
  have hsp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  let c : ℂ := -(2 * Real.pi : ℂ) * I
  have hAvoid (e : ℝ) : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ≠ e :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hDCT := unequal_bubble_jump_dct m₁ m₂ s ((Ioo a b).indicator (fun _ => c)) (by
    filter_upwards [hAvoid a, hAvoid b] with x hxa hxb
    have hNZ : unequalBubbleDenominator m₁ m₂ s x ≠ 0 := by
      rw [unequal_bubble_denominator_factor m₁ m₂ s hm₁ hm₂ hs]
      exact mul_ne_zero hsp.ne' (mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hxb))
    have hT := unequal_bubble_log_jump_tendsto _ hNZ
    by_cases hx : x ∈ Ioo a b
    · have hneg := (unequal_bubble_denominator_neg_iff m₁ m₂ s hm₁ hm₂ hs x).mpr hx
      simpa [indicator_of_mem hx, hneg, c] using hT
    · have hneg : ¬ unequalBubbleDenominator m₁ m₂ s x < 0 :=
        fun h => hx ((unequal_bubble_denominator_neg_iff m₁ m₂ s hm₁ hm₂ hs x).mp h)
      simpa [indicator_of_notMem hx, hneg] using hT)
  have hIn : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [integral_indicator_const _ measurableSet_Ioo,
    measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr hIn,
    Real.volume_real_Ioo_of_le hab.le, hwidth] at hDCT
  convert hDCT using 2
  simp only [c, Complex.real_smul]
  push_cast
  ring

/-- At or below threshold the discontinuity vanishes. -/
theorem unequal_bubble_disc_below (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : s ≤ (m₁ + m₂) ^ 2) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 0) := by
  have hAvoid : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ≠ m₂ / (m₁ + m₂) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hDCT := unequal_bubble_jump_dct m₁ m₂ s (fun _ => 0) (by
    filter_upwards [hAvoid, ae_restrict_mem measurableSet_Icc] with x hx₀ hx
    have hpos := unequal_bubble_denominator_pos_below m₁ m₂ s hm₁ hm₂ hs x hx hx₀
    simpa [hpos.not_gt] using unequal_bubble_log_jump_tendsto _ hpos.ne')
  simpa using hDCT

/-- For every real `s` the discontinuity `lim_{ε→0⁺} [B(s+iε) - B(s-iε)]` exists and
equals `unequalBubbleDiscLimit`. -/
theorem unequal_bubble_disc_tendsto (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 (unequalBubbleDiscLimit m₁ m₂ s)) := by
  unfold unequalBubbleDiscLimit
  split_ifs with hs
  · exact unequal_bubble_disc_below m₁ m₂ s hm₁ hm₂ hs
  · exact unequal_bubble_disc_above m₁ m₂ s hm₁ hm₂ (lt_of_not_ge hs)

/-- The discontinuity is continuous in `s`, including at the normal threshold. -/
theorem unequal_bubble_disc_limit_continuous (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Continuous (unequalBubbleDiscLimit m₁ m₂) := by
  have hT : 0 < (m₁ + m₂) ^ 2 := by positivity
  unfold unequalBubbleDiscLimit
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · refine ContinuousOn.mul ?_ continuousOn_const
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.neg (ContinuousOn.div ?_ continuousOn_id ?_)
    · refine continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ?_)
      unfold unequalBubbleKallen
      fun_prop
    · intro x hx
      simp only [mem_ofPred_eq] at hx
      exact (lt_of_lt_of_le hT hx).ne'
  · intro x hx
    have hx' : x = (m₁ + m₂) ^ 2 := hx
    rw [hx', unequal_bubble_kallen_factor]
    simp

private theorem unequal_cut_energy_hasDerivAt (m p : ℝ) (hm : 0 < m) :
    HasDerivAt (unequalCutEnergy m) (p / unequalCutEnergy m p) p := by
  have hpos : 0 < p ^ 2 + m ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + m ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (m ^ 2)
  have h2 := h1.sqrt hpos.ne'
  unfold unequalCutEnergy
  convert h2 using 1
  have : Real.sqrt (p ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

private theorem unequal_cut_energy_pos (m p : ℝ) (hm : 0 < m) : 0 < unequalCutEnergy m p :=
  Real.sqrt_pos.2 (by positivity)

private theorem unequal_cut_energy_sq (m p : ℝ) : unequalCutEnergy m p ^ 2 = p ^ 2 + m ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem unequal_cut_energy_gt (m p : ℝ) (hm : 0 < m) (hp : 0 < p) :
    m < unequalCutEnergy m p := by
  unfold unequalCutEnergy
  rw [show m = Real.sqrt (m ^ 2) from (Real.sqrt_sq hm.le).symm]
  rw [Real.sqrt_sq hm.le]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

private theorem unequal_cut_energy_strictMonoOn (m : ℝ) :
    StrictMonoOn (unequalCutEnergy m) (Ioi 0) := by
  intro p hp q hq hpq
  unfold unequalCutEnergy
  have hp' : 0 < p := hp
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- On the two shells, `λ(W², m₁², m₂²) = 4 W² p²` with `W = E₁ + E₂`. -/
theorem unequal_cut_kallen_shell (m₁ m₂ p : ℝ) :
    unequalBubbleKallen ((unequalCutEnergy m₁ p + unequalCutEnergy m₂ p) ^ 2) (m₁ ^ 2) (m₂ ^ 2) =
      4 * (unequalCutEnergy m₁ p + unequalCutEnergy m₂ p) ^ 2 * p ^ 2 := by
  have h₁ := unequal_cut_energy_sq m₁ p
  have h₂ := unequal_cut_energy_sq m₂ p
  set e₁ := unequalCutEnergy m₁ p
  set e₂ := unequalCutEnergy m₂ p
  have hW : 2 * (e₁ + e₂) * e₁ = (e₁ + e₂) ^ 2 + m₁ ^ 2 - m₂ ^ 2 := by
    linear_combination h₁ - h₂
  unfold unequalBubbleKallen
  linear_combination (4 * (e₁ + e₂) ^ 2) * h₁ -
    (2 * (e₁ + e₂) * e₁ + ((e₁ + e₂) ^ 2 + m₁ ^ 2 - m₂ ^ 2)) * hW

/-- The energy-sum map sends `(0, ∞)` onto `(m₁ + m₂, ∞)`. -/
theorem unequal_cut_energy_image (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (fun p => unequalCutEnergy m₁ p + unequalCutEnergy m₂ p) '' Ioi 0 = Ioi (m₁ + m₂) := by
  ext W
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := unequal_cut_energy_gt m₁ p hm₁ hp
    have := unequal_cut_energy_gt m₂ p hm₂ hp
    simp only [mem_Ioi]; linarith
  · intro hW
    have hW' : m₁ + m₂ < W := hW
    have hWp : 0 < W := by linarith
    have hs : (m₁ + m₂) ^ 2 < W ^ 2 := by nlinarith
    have hKp := unequal_bubble_kallen_pos m₁ m₂ (W ^ 2) hm₁ hm₂ hs
    set r := Real.sqrt (unequalBubbleKallen (W ^ 2) (m₁ ^ 2) (m₂ ^ 2)) with hr_def
    have hr0 : 0 < r := Real.sqrt_pos.2 hKp
    have hr2 : r ^ 2 = unequalBubbleKallen (W ^ 2) (m₁ ^ 2) (m₂ ^ 2) := Real.sq_sqrt hKp.le
    refine ⟨r / (2 * W), div_pos hr0 (mul_pos two_pos hWp), ?_⟩
    have hE (m m' : ℝ) (hm : 0 < m) (hm' : 0 < m')
        (hKp' : r ^ 2 = unequalBubbleKallen (W ^ 2) (m ^ 2) (m' ^ 2)) (hs' : (m + m') ^ 2 < W ^ 2) :
        unequalCutEnergy m (r / (2 * W)) = (W ^ 2 + m ^ 2 - m' ^ 2) / (2 * W) := by
      unfold unequalCutEnergy
      have hA : 0 ≤ (W ^ 2 + m ^ 2 - m' ^ 2) / (2 * W) := by
        apply div_nonneg _ (by linarith); nlinarith
      rw [← Real.sqrt_sq hA]
      congr 1
      unfold unequalBubbleKallen at hKp'
      field_simp
      linear_combination hKp'
    have hKp₂ : r ^ 2 = unequalBubbleKallen (W ^ 2) (m₂ ^ 2) (m₁ ^ 2) := by
      rw [hr2]; unfold unequalBubbleKallen; ring
    show unequalCutEnergy m₁ (r / (2 * W)) + unequalCutEnergy m₂ (r / (2 * W)) = W
    rw [hE m₁ m₂ hm₁ hm₂ hr2 hs, hE m₂ m₁ hm₂ hm₁ hKp₂ (by rw [add_comm]; exact hs)]
    field_simp
    ring

/-- Two-body phase space: for every `g`,
`∫_{ℝ³} g(E₁ + E₂) / (4 E₁ E₂) d³p = ∫_{W > m₁+m₂} π √λ(W², m₁², m₂²) / (2W²) · g(W) dW`.
This is `∫ d³p δ(W - E₁ - E₂) / (4E₁E₂) = π √λ(W², m₁², m₂²) / (2W²)` tested against `g`. -/
theorem unequal_two_body_phase_space (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (g : ℝ → ℂ) :
    ∫ p : EuclideanSpace ℝ (Fin 3),
        (4 * unequalCutEnergy m₁ ‖p‖ * unequalCutEnergy m₂ ‖p‖)⁻¹ •
          g (unequalCutEnergy m₁ ‖p‖ + unequalCutEnergy m₂ ‖p‖) =
      ∫ W in Ioi (m₁ + m₂), unequalCutDensity m₁ m₂ W • g W := by
  set Φ : ℝ → ℝ := fun p => unequalCutEnergy m₁ p + unequalCutEnergy m₂ p with hΦ
  set Φ' : ℝ → ℝ := fun p => p / unequalCutEnergy m₁ p + p / unequalCutEnergy m₂ p with hΦ'
  have hDeriv : ∀ p ∈ Ioi (0 : ℝ), HasDerivWithinAt Φ (Φ' p) (Ioi 0) p := fun p _ =>
    ((unequal_cut_energy_hasDerivAt m₁ p hm₁).add
      (unequal_cut_energy_hasDerivAt m₂ p hm₂)).hasDerivWithinAt
  have hInj : InjOn Φ (Ioi 0) :=
    ((unequal_cut_energy_strictMonoOn m₁).add (unequal_cut_energy_strictMonoOn m₂)).injOn
  have hCoV := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj
    (fun W => unequalCutDensity m₁ m₂ W • g W)
  rw [unequal_cut_energy_image m₁ m₂ hm₁ hm₂] at hCoV
  rw [hCoV]
  have hRad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun r => (4 * unequalCutEnergy m₁ r * unequalCutEnergy m₂ r)⁻¹ •
      g (unequalCutEnergy m₁ r + unequalCutEnergy m₂ r))
  rw [hRad]
  have hBall : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
  rw [hBall, finrank_euclideanSpace_fin, ← integral_smul, ← Nat.cast_smul_eq_nsmul ℝ,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp' : 0 < p := hp
  simp only [hΦ, hΦ', smul_smul]
  congr 1
  have he₁ := unequal_cut_energy_pos m₁ p hm₁
  have he₂ := unequal_cut_energy_pos m₂ p hm₂
  have hK := unequal_cut_kallen_shell m₁ m₂ p
  set e₁ := unequalCutEnergy m₁ p
  set e₂ := unequalCutEnergy m₂ p
  have hSqrt : Real.sqrt (unequalBubbleKallen ((e₁ + e₂) ^ 2) (m₁ ^ 2) (m₂ ^ 2)) =
      2 * (e₁ + e₂) * p := by
    rw [hK, show 4 * (e₁ + e₂) ^ 2 * p ^ 2 = (2 * (e₁ + e₂) * p) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  unfold unequalCutDensity
  rw [hSqrt, abs_of_pos (by positivity)]
  field_simp
  ring

/-- Cutkosky identity: above threshold the bubble discontinuity is `-4i` times the
two-body phase-space density `π √λ(s, m₁², m₂²) / (2s)` at `W = √s`. -/
theorem unequal_bubble_cutkosky (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 ((-4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) := by
  have hsp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  convert unequal_bubble_disc_above m₁ m₂ s hm₁ hm₂ hs using 2
  unfold unequalCutDensity
  rw [Real.sq_sqrt hsp.le]
  push_cast
  ring

/-- Equal masses: the discontinuity is `-2π i √(1 - 4m²/s)`. -/
theorem unequal_bubble_equal_mass (m s : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 < s) :
    unequalBubbleDiscLimit m m s =
      ((-(2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / s)) : ℝ) : ℂ) * I := by
  have hsp : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hT : ¬ s ≤ (m + m) ^ 2 := by nlinarith
  unfold unequalBubbleDiscLimit
  rw [ite_eq_right hT]
  congr 3
  have hK : unequalBubbleKallen s (m ^ 2) (m ^ 2) = s ^ 2 * (1 - 4 * m ^ 2 / s) := by
    unfold unequalBubbleKallen; field_simp; ring
  rw [hK, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hsp.le]
  field_simp

end Coelestis.QuantumFieldTheory
