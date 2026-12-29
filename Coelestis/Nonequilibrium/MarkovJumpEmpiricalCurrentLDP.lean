import Coelestis.Nonequilibrium.MarkovJumpCurrentAsymptoticParabola

/-!
# NE-16 · Large deviations of a stationary scalar Markov jump current

Setting: a finite irreducible continuous-time generator with reciprocal transitions,
a normalized stationary law and an antisymmetric current increment of nonzero stationary mean.
The uniformization rate is above all escape rates. The time-`T` scalar current law is the
Poisson mixture of finite path laws pushed forward under accumulated current divided by `T`.

The limit of the scaled logarithmic moment generating function is differentiable. Its
Legendre transform gives a good rate for the open- and closed-set large-deviation estimates.
Its upper bound is the dissipative parabola in Gingrich et al.,
[PRL 116, 120601 (2016)](https://arxiv.org/pdf/1512.02212), Eq. (4).

Proof sketch: the tilted semigroup has a positive simple eigenline. Normalized eigenvectors
vary continuously, and the left eigenvector identifies the derivative. Exponential tilting
gives interval bounds at each saddle point. Exponential tightness and finite subcovers
then give the closed-set upper bound. The statement concerns the scalar law at each time.

Catalogue id: NE-16. Drafted by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal Matrix Topology
open MeasureTheory Filter Set

namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of one discrete path under the initial distribution and transition matrix. -/
noncomputable def markovJumpPathWeight (P : Matrix V V ℝ) (μ : V → ℝ) {n : ℕ}
    (p : Fin (n + 1) → V) : ℝ :=
  μ (p 0) * ∏ k : Fin n, P (p k.castSucc) (p k.succ)

/-- Sum of the signed increments along one discrete path. -/
noncomputable def markovJumpPathCurrent (d : V → V → ℝ) {n : ℕ}
    (p : Fin (n + 1) → V) : ℝ :=
  ∑ k : Fin n, d (p k.castSucc) (p k.succ)

/-- The law of the empirical current at time `T`, formed by Poisson mixing of the
finite path measures. An escape-rate bound ensures the path weights are probabilities. -/
noncomputable def uniformizedEmpiricalCurrentLaw (Q : Matrix V V ℝ) (μ : V → ℝ)
    (d : V → V → ℝ) (Λ T : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    Measure.sum fun p : Fin (n + 1) → V =>
      ((ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T)) {n}) *
        ENNReal.ofReal (markovJumpPathWeight (uniformizedKernel Q Λ) μ p)) •
        Measure.dirac (markovJumpPathCurrent d p / T)

private lemma networkPathExpectation_eq_sum_paths (P : Matrix V V ℝ)
    (μ : V → ℝ) (d : V → V → ℝ) (n : ℕ) (f : V → ℝ → ℝ) :
    networkPathExpectation P μ d n f =
      ∑ p : Fin (n + 1) → V, markovJumpPathWeight P μ p *
        f (p (Fin.last n)) (markovJumpPathCurrent d p) := by
  induction n generalizing f with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
    simp [networkPathExpectation, markovJumpPathWeight, markovJumpPathCurrent]
  | succ n ih =>
    change networkPathExpectation P μ d n
      (fun i s => ∑ j, P i j * f j (s + d i j)) = _
    rw [ih]
    let e : V × (Fin (n + 1) → V) ≃ (Fin (n + 2) → V) :=
      Fin.snocEquiv (fun _ => V)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hWeight : markovJumpPathWeight P μ (Fin.snoc p x) =
        markovJumpPathWeight P μ p * P (p (Fin.last n)) x := by
      rw [markovJumpPathWeight, markovJumpPathWeight, Fin.prod_univ_castSucc, mul_assoc]
      simp only [Fin.snoc_apply_zero, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc,
        Fin.snoc_last]
    have hCurrent : markovJumpPathCurrent d (Fin.snoc p x) =
        markovJumpPathCurrent d p + d (p (Fin.last n)) x := by
      rw [markovJumpPathCurrent, markovJumpPathCurrent, Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [e, Fin.snocEquiv_apply, hWeight, hCurrent, Fin.snoc_last, mul_assoc]

/-- The exponential moment of the empirical-current law is the uniformized tilted moment. -/
theorem uniformized_empirical_current_lintegral_exp
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ T θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hμ : ∀ x, 0 ≤ μ x) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ) (hT : 0 < T) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (θ * T * x))
      ∂(uniformizedEmpiricalCurrentLaw Q μ d Λ T)) =
      ENNReal.ofReal (jumpCurrentExpect Q μ d Λ T (fun s => Real.exp (θ * s))) := by
  let P := uniformizedKernel Q Λ
  have hP (x y : V) : 0 ≤ P x y := by
    change 0 ≤ uniformizedKernel Q Λ x y
    rw [show uniformizedKernel Q Λ x y = (if x = y then 1 else 0) + Q x y / Λ by
      simp [uniformizedKernel, Matrix.one_apply, div_eq_inv_mul]]
    by_cases hxy : x = y
    · subst y
      rw [if_pos rfl, show 1 + Q x x / Λ = (Λ + Q x x) / Λ by
        rw [add_div, div_self hΛ.ne']]
      exact div_nonneg (by linarith [hEsc x]) hΛ.le
    · simp only [if_neg hxy, zero_add]
      exact div_nonneg (hOff x y hxy) hΛ.le
  have hWeight {n : ℕ} (p : Fin (n + 1) → V) : 0 ≤ markovJumpPathWeight P μ p :=
    mul_nonneg (hμ _) (Finset.prod_nonneg fun k _ => hP _ _)
  let Po := ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))
  let b (n : ℕ) := Po.real {n} *
    networkPathExpectation P μ d n (fun _ s => Real.exp (θ * s))
  have hPo (n : ℕ) : ENNReal.ofReal (Po.real {n}) = Po {n} :=
    ENNReal.ofReal_toReal (measure_ne_top Po _)
  have hB (n : ℕ) : 0 ≤ b n := by
    unfold b
    rw [networkPathExpectation_eq_sum_paths]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun p _ => mul_nonneg (hWeight p) (Real.exp_pos _).le)
  have hSum : Summable b := by
    simpa only [b, Po, P, mul_one] using
      (uniformized_tilted_hasSum Q μ d Λ T hAnti hΛ hT.le θ (fun _ => 1)).summable
  have hMeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (θ * T * x))) := by fun_prop
  rw [uniformizedEmpiricalCurrentLaw, lintegral_sum_measure]
  change _ = ENNReal.ofReal (∑' n, b n)
  rw [ENNReal.ofReal_tsum_of_nonneg hB hSum]
  apply tsum_congr
  intro n
  rw [lintegral_sum_measure, tsum_fintype]
  unfold b
  rw [networkPathExpectation_eq_sum_paths, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hMeas]
    rw [smul_eq_mul,
      ENNReal.ofReal_mul (show 0 ≤ Po.real {n} from ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (hWeight p), hPo, mul_assoc,
      show θ * T * (markovJumpPathCurrent d p / T) = θ * markovJumpPathCurrent d p by
        field_simp]
  · exact fun p _ => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (hWeight p) (Real.exp_pos _).le)

theorem uniformized_empirical_current_isProbabilityMeasure
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hμ : ∀ x, 0 ≤ μ x) (hNorm : ∑ x, μ x = 1)
    (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ) (hT : 0 < T) :
    IsProbabilityMeasure (uniformizedEmpiricalCurrentLaw Q μ d Λ T) := by
  constructor
  have h := uniformized_empirical_current_lintegral_exp Q μ d Λ T 0 hOff hμ hAnti hΛ hEsc hT
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul] at h
  rw [h, show (fun _ : ℝ => (1 : ℝ)) = (fun s => Real.exp (0 * s)) by ext; simp,
    jump_current_mgf Q μ d Λ T hAnti hΛ hT.le 0]
  have hTilt : tiltedGenerator Q d 0 = Q := by ext i j; simp [tiltedGenerator]
  rw [hTilt]
  simp only [Matrix.mulVec, dotProduct, mul_one, markovSemigroup_row_sum Q ⟨hOff, hRow⟩, hNorm,
    ENNReal.ofReal_one]

private lemma exponential_setLIntegral_le (law : Measure ℝ) (s : Set ℝ)
    (b c e : ℝ) (h : ∀ x ∈ s, b * x ≤ c + e * x) :
    (∫⁻ x in s, ENNReal.ofReal (Real.exp (b * x)) ∂law) ≤
      ENNReal.ofReal (Real.exp c) * ∫⁻ x, ENNReal.ofReal (Real.exp (e * x)) ∂law := by
  have he : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (e * x))) := by fun_prop
  calc
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (e * x)) ∂law := by
      apply setLIntegral_mono (measurable_const.mul he)
      intro x hx
      change _ ≤ ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (e * x))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h x hx))
    _ = ENNReal.ofReal (Real.exp c) *
        ∫⁻ x in s, ENNReal.ofReal (Real.exp (e * x)) ∂law :=
      lintegral_const_mul _ he
    _ ≤ _ := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le

private lemma exponential_moment_ratio_small
    (M : ℝ → ℝ → ℝ) (cgf : ℝ → ℝ) (θ b k η : ℝ)
    (hM : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s, 0 < M T s)
    (hLimit : ∀ s : ℝ, Tendsto (fun T => Real.log (M T s) / T) atTop (𝓝 (cgf s)))
    (hGap : cgf (θ + b) - cgf θ < k - η) :
    ∀ᶠ T in atTop, Real.exp (-T * k) * M T (θ + b) ≤ Real.exp (-T * η) * M T θ := by
  have hDiff := (hLimit (θ + b)).sub (hLimit θ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hDiff.eventually_lt_const hGap] with T hT hGapT
  have hLog : Real.log (M T (θ + b)) - Real.log (M T θ) < (k - η) * T := by
    apply (div_lt_iff₀ hT).mp
    simpa only [sub_div] using hGapT
  have hExp := Real.exp_monotone (show -T * k + Real.log (M T (θ + b)) ≤
      -T * η + Real.log (M T θ) by linarith only [hLog])
  simpa only [Real.exp_add, Real.exp_log (hM hT (θ + b)), Real.exp_log (hM hT θ)] using hExp

/-- An exponential tilt of a scalar law places asymptotically all of its mass near the
derivative of the limiting scaled log moment generating function. The estimate uses
unnormalized tilted mass and bounds either tail by an exponentially small fraction. -/
private theorem scalar_tilted_tail_exponential_bound
    (law : ℝ → Measure ℝ) (M : ℝ → ℝ → ℝ) (cgf : ℝ → ℝ)
    (θ a δ : ℝ) (hδ : 0 < δ)
    (hM : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s, 0 < M T s)
    (hMom : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s,
      (∫⁻ x, ENNReal.ofReal (Real.exp (T * s * x)) ∂(law T)) = ENNReal.ofReal (M T s))
    (hLimit : ∀ s : ℝ, Tendsto (fun T => Real.log (M T s) / T) atTop (𝓝 (cgf s)))
    (hDeriv : HasDerivAt cgf a θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T in atTop,
      (∫⁻ x in Iic (a - δ), ENNReal.ofReal (Real.exp (T * θ * x)) ∂(law T)) ≤
        ENNReal.ofReal (Real.exp (-T * η) * M T θ) ∧
      (∫⁻ x in Ici (a + δ), ENNReal.ofReal (Real.exp (T * θ * x)) ∂(law T)) ≤
        ENNReal.ofReal (Real.exp (-T * η) * M T θ) := by
  have hLocal := hDeriv.isLittleO.bound (show 0 < δ / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at hLocal
  obtain ⟨r, hr, hNear⟩ := hLocal
  let b := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith
  have hNearPlus := hNear (y := θ + b) (by simpa [Real.dist_eq, abs_of_pos hb] using hbr)
  have hNearMinus := hNear (y := θ + -b) (by simpa [Real.dist_eq, abs_of_pos hb] using hbr)
  have hGapPlus : cgf (θ + b) - cgf θ < b * (a + δ) - b * δ / 4 := by
    simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul, abs_of_pos hb] at hNearPlus
    have h := le_abs_self (cgf (θ + b) - cgf θ - b * a)
    nlinarith only [hNearPlus, h, mul_pos hb hδ]
  have hGapMinus : cgf (θ + -b) - cgf θ < -b * (a - δ) - b * δ / 4 := by
    simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul, abs_neg, abs_of_pos hb] at hNearMinus
    have h := le_abs_self (cgf (θ + -b) - cgf θ - -b * a)
    nlinarith only [hNearMinus, h, mul_pos hb hδ]
  refine ⟨b * δ / 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    exponential_moment_ratio_small M cgf θ b (b * (a + δ)) (b * δ / 4) hM hLimit hGapPlus,
    exponential_moment_ratio_small M cgf θ (-b) (-b * (a - δ)) (b * δ / 4) hM hLimit hGapMinus]
    with T hT hPlus hMinus
  constructor
  · have hTail := exponential_setLIntegral_le (law T) (Iic (a - δ))
      (T * θ) (-T * (-b * (a - δ))) (T * (θ + -b)) (by
        intro x hx
        have hMul := mul_le_mul_of_nonneg_left hx (mul_nonneg hT.le hb.le)
        nlinarith only [hMul])
    rw [hMom hT, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hTail
    exact hTail.trans (ENNReal.ofReal_le_ofReal hMinus)
  · have hTail := exponential_setLIntegral_le (law T) (Ici (a + δ))
      (T * θ) (-T * (b * (a + δ))) (T * (θ + b)) (by
        intro x hx
        have hMul := mul_le_mul_of_nonneg_left hx (mul_nonneg hT.le hb.le)
        nlinarith only [hMul])
    rw [hMom hT, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hTail
    exact hTail.trans (ENNReal.ofReal_le_ofReal hPlus)

/-- Eventual two-sided exponential bounds for a neighborhood of a scalar saddle point. -/
private theorem scalar_saddlepoint_local_probability_bounds
    (law : ℝ → Measure ℝ) [∀ T : ℝ, IsFiniteMeasure (law T)]
    (M : ℝ → ℝ → ℝ) (cgf : ℝ → ℝ)
    (θ a δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hM : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s, 0 < M T s)
    (hMom : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s,
      (∫⁻ x, ENNReal.ofReal (Real.exp (T * s * x)) ∂(law T)) = ENNReal.ofReal (M T s))
    (hLimit : ∀ s : ℝ, Tendsto (fun T => Real.log (M T s) / T) atTop (𝓝 (cgf s)))
    (hDeriv : HasDerivAt cgf a θ) :
    ∀ᶠ T in atTop,
      let p := (law T).real (Ioo (a - δ) (a + δ))
      Real.exp (T * (cgf θ - θ * a - |θ| * δ - ε)) ≤ p ∧
        p ≤ Real.exp (T * (cgf θ - θ * a + |θ| * δ + ε)) := by
  obtain ⟨η, hη, hTail⟩ :=
    scalar_tilted_tail_exponential_bound law M cgf θ a δ hδ hM hMom hLimit hDeriv
  let s := Ioo (a - δ) (a + δ)
  have hE (x : ℝ) (hx : x ∈ s) : |θ * x - θ * a| ≤ |θ| * δ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (abs_nonneg _)
  have hLowE : cgf θ - ε / 2 < cgf θ := by linarith
  have hUpE : cgf θ < cgf θ + ε := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), hTail,
    eventually_ge_atTop (Real.log 4 / η), eventually_ge_atTop (Real.log 2 / (ε / 2)),
    (hLimit θ).eventually_const_lt hLowE, (hLimit θ).eventually_lt_const hUpE]
    with T hT hTails hTη hTε hMomLo hMomHi
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (T * θ * x))
  let m := M T θ
  let p := (law T).real s
  have hm : 0 < m := hM hT θ
  have hmass : (∫⁻ x, f x ∂(law T)) = ENNReal.ofReal m := hMom hT θ
  have hMeasS : MeasurableSet s := measurableSet_Ioo
  have hCut : sᶜ = Iic (a - δ) ∪ Ici (a + δ) := by
    ext x
    simp only [s, mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]
  have hQuarter : Real.exp (-T * η) ≤ 1 / 4 := by
    have hLog : Real.log 4 ≤ T * η := (div_le_iff₀ hη).mp hTη
    have hex := Real.exp_monotone (show -T * η ≤ -Real.log 4 by linarith)
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div] using hex
  have hComp : (∫⁻ x in sᶜ, f x ∂(law T)) ≤ ENNReal.ofReal (m / 2) := by
    rw [hCut]
    refine (lintegral_union_le f _ _).trans ?_
    have hEach : ENNReal.ofReal (Real.exp (-T * η) * m) ≤ ENNReal.ofReal (m / 4) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hQuarter hm.le])
    refine (add_le_add (hTails.1.trans hEach) (hTails.2.trans hEach)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ m / 4) (by positivity : 0 ≤ m / 4)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have hpENN : (law T) s = ENNReal.ofReal p :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let u := T * (θ * a + |θ| * δ)
  let l := T * (θ * a - |θ| * δ)
  have hUpIntegral : (∫⁻ x in s, f x ∂(law T)) ≤
      ENNReal.ofReal (Real.exp u) * (law T) s := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    refine setLIntegral_mono measurable_const fun x hx => ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact (show T * θ * x ≤ u by
      dsimp [u]
      nlinarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE x hx)) hT.le])
  have hLowIntegral : ENNReal.ofReal (Real.exp l) * (law T) s ≤
      (∫⁻ x in s, f x ∂(law T)) := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact (show l ≤ T * θ * x by
      dsimp [l]
      nlinarith only [mul_le_mul_of_nonneg_left ((abs_le.mp (hE x hx)).1) hT.le])
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hUpper : Real.exp l * p ≤ m := by
    have h := hLowIntegral.trans (setLIntegral_le_lintegral s f)
    rw [hmass, hpENN, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff hm.le] at h
    exact h
  have hLower : m / 2 ≤ Real.exp u * p := by
    have h := add_le_add hUpIntegral hComp
    rw [lintegral_add_compl f hMeasS, hmass, hpENN, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ Real.exp u * p) (by positivity : 0 ≤ m / 2),
      ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Real.exp u * p + m / 2)] at h
    linarith only [h]
  have hLogLo := (lt_div_iff₀ hT).mp hMomLo
  have hLogHi := (div_lt_iff₀ hT).mp hMomHi
  have hLog2 := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hTε
  change Real.exp (T * (cgf θ - θ * a - |θ| * δ - ε)) ≤ p ∧
    p ≤ Real.exp (T * (cgf θ - θ * a + |θ| * δ + ε))
  constructor
  · have hDiv : m / 2 / Real.exp u ≤ p := (div_le_iff₀ (Real.exp_pos u)).mpr
      (by simpa only [mul_comm p] using hLower)
    refine le_trans ?_ hDiv
    rw [show m / 2 / Real.exp u = Real.exp (Real.log m - Real.log 2 - u) by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hm, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
    exact Real.exp_le_exp.mpr (by dsimp [u]; nlinarith only [hLogLo, hLog2])
  · refine ((le_div_iff₀ (Real.exp_pos l)).mpr (by simpa [mul_comm] using hUpper)).trans ?_
    rw [show m / Real.exp l = Real.exp (Real.log m - l) by rw [Real.exp_sub, Real.exp_log hm]]
    exact Real.exp_le_exp.mpr (by dsimp [l]; nlinarith only [hLogHi])

private lemma exists_scalar_saddlepoint
    (cgf : ℝ → ℝ) (hDiff : Differentiable ℝ cgf) (j c : ℝ) (hc : 0 < c)
    (hQuad : ∀ θ, j * θ + c * θ ^ 2 ≤ cgf θ) (a : ℝ) :
    ∃ θ : ℝ, HasDerivAt cgf a θ ∧
      sSup (Set.range fun b : ℝ => b * a - cgf b) = θ * a - cgf θ := by
  let obj (θ : ℝ) := cgf θ - a * θ
  let R := 1 + (|j - a| + |cgf 0| + 1) / c
  have hR₁ : 1 ≤ R := by
    dsimp [R]
    have h : 0 ≤ (|j - a| + |cgf 0| + 1) / c := by positivity
    linarith
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  have hOutside (b : ℝ) (hb : R ≤ |b|) : obj 0 ≤ obj b := by
    have hScale := mul_le_mul_of_nonneg_left hb hc.le
    have hEq : c * R = c + (|j - a| + |cgf 0| + 1) := by
      dsimp [R]
      field_simp [hc.ne']
      <;> ring
    rw [hEq] at hScale
    have hCoeff : |cgf 0| + 1 ≤ c * |b| - |j - a| := by linarith
    have hGrow : (|cgf 0| + 1) * |b| ≤ c * b ^ 2 - |j - a| * |b| := by
      calc
        _ ≤ (c * |b| - |j - a|) * |b| := mul_le_mul_of_nonneg_right hCoeff (abs_nonneg b)
        _ = _ := by rw [sub_mul, mul_assoc c, ← pow_two, sq_abs]
    have hAbs : -(|j - a| * |b|) ≤ (j - a) * b := by
      simpa only [abs_mul] using neg_abs_le ((j - a) * b)
    have hNonNeg : 0 ≤ |cgf 0| + 1 := by positivity
    have hGrow₁ := mul_le_mul_of_nonneg_left (hR₁.trans hb) hNonNeg
    dsimp [obj]
    nlinarith only [hGrow, hGrow₁, hAbs, hQuad b, le_abs_self (cgf 0)]
  have hCont : Continuous obj := by
    unfold obj
    exact hDiff.continuous.sub (continuous_const.mul continuous_id)
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
  obtain ⟨θ, -, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hCont.continuousOn
  have hGlobal (b : ℝ) : obj θ ≤ obj b := by
    by_cases hb : b ∈ Icc (-R) R
    · exact hMin hb
    · have hAbs : R ≤ |b| := by
        have h' : ¬|b| ≤ R := fun h => hb (abs_le.mp h)
        exact le_of_lt (lt_of_not_ge h')
      exact (hMin h0).trans (hOutside b hAbs)
  have hLoc : IsLocalMin obj θ := Eventually.of_forall hGlobal
  have hD := (hDiff θ).hasDerivAt
  have hObj : HasDerivAt obj (deriv cgf θ - a) θ := by
    simpa only [obj, id_eq, mul_one] using
      hD.fun_sub ((hasDerivAt_id θ).const_mul a)
  have hθ : deriv cgf θ = a := sub_eq_zero.mp (hLoc.hasDerivAt_eq_zero hObj)
  refine ⟨θ, hθ ▸ hD, le_antisymm ?_ ?_⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨b, rfl⟩
    have h := hGlobal b
    dsimp [obj] at h
    linarith
  · apply le_csSup ?_ (Set.mem_range_self θ)
    refine ⟨θ * a - cgf θ, ?_⟩
    rintro _ ⟨b, rfl⟩
    have h := hGlobal b
    dsimp [obj] at h
    linarith

/-- A differentiable scalar scaled log MGF with a coercive quadratic lower bound
identifies the empirical local rate with its convex dual at every real point. -/
private theorem scalar_local_rate_eq_convex_dual
    (law : ℝ → Measure ℝ) [∀ T : ℝ, IsFiniteMeasure (law T)]
    (M : ℝ → ℝ → ℝ) (cgf : ℝ → ℝ) (j c : ℝ) (hc : 0 < c)
    (hQuad : ∀ θ, j * θ + c * θ ^ 2 ≤ cgf θ) (hDiff : Differentiable ℝ cgf)
    (hM : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s, 0 < M T s)
    (hMom : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s,
      (∫⁻ x, ENNReal.ofReal (Real.exp (T * s * x)) ∂(law T)) = ENNReal.ofReal (M T s))
    (hLimit : ∀ s : ℝ, Tendsto (fun T => Real.log (M T s) / T) atTop (𝓝 (cgf s)))
    (a ε : ℝ) (hε : 0 < ε) :
    let I := sSup (Set.range fun b : ℝ => b * a - cgf b)
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ T in atTop,
        let p := (law T).real (Ioo (a - δ) (a + δ))
        Real.exp (-T * (I + ε)) ≤ p ∧ p ≤ Real.exp (-T * (I - ε)) := by
  dsimp only
  obtain ⟨θ, hDeriv, hDual⟩ := exists_scalar_saddlepoint cgf hDiff j c hc hQuad a
  let δ₀ := ε / (2 * (|θ| + 1))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  have hControl : |θ| * δ ≤ ε / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * (|θ| + 1) by positivity)).mp hδsmall
    nlinarith only [h, hδ]
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    scalar_saddlepoint_local_probability_bounds law M cgf θ a δ (ε / 2)
      hδ (by positivity) hM hMom hLimit hDeriv] with T hT hLocal
  rw [hDual]
  have hScaled := mul_le_mul_of_nonneg_left hControl hT.le
  exact ⟨(Real.exp_le_exp.mpr (by nlinarith only [hScaled])).trans hLocal.1,
    hLocal.2.trans (Real.exp_le_exp.mpr (by nlinarith only [hScaled]))⟩

/-- Finite scaled log MGFs at the two unit tilts give exponential tightness on ℝ. -/
private theorem scalar_exponential_tightness_of_scaled_log_mgf
    (law : ℝ → Measure ℝ) (M : ℝ → ℝ → ℝ) (cgf : ℝ → ℝ)
    (hM : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s, 0 < M T s)
    (hMom : ∀ ⦃T : ℝ⦄, 0 < T → ∀ s,
      (∫⁻ x, ENNReal.ofReal (Real.exp (T * s * x)) ∂(law T)) = ENNReal.ofReal (M T s))
    (hLimit : ∀ s : ℝ, Tendsto (fun T => Real.log (M T s) / T) atTop (𝓝 (cgf s)))
    (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop,
      law T ((Icc (-R) R)ᶜ) ≤ ENNReal.ofReal (Real.exp (-T * B)) := by
  let R := |B| + |cgf 1| + |cgf (-1)| + 3
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  have hB₁ : cgf 1 < R - B - 1 := by
    dsimp [R]
    linarith only [le_abs_self B, le_abs_self (cgf 1), abs_nonneg (cgf (-1))]
  have hB₂ : cgf (-1) < R - B - 1 := by
    dsimp [R]
    linarith only [le_abs_self B, abs_nonneg (cgf 1), le_abs_self (cgf (-1))]
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Real.log 2),
    (hLimit 1).eventually_lt_const hB₁, (hLimit (-1)).eventually_lt_const hB₂]
    with T hT hT₂ hRight hLeft
  have hTail (S : Set ℝ) (b : ℝ) (hS : ∀ x ∈ S, 0 ≤ -T * R + (T * b) * x)
      (hBound : Real.log (M T b) / T < R - B - 1) :
      law T S ≤ ENNReal.ofReal (Real.exp (-T * (B + 1))) := by
    have h := exponential_setLIntegral_le (law T) S 0 (-T * R) (T * b) (by
      intro x hx
      simpa only [zero_mul] using hS x hx)
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul,
      Measure.restrict_apply_univ, hMom hT, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_log (hM hT b), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have := (div_lt_iff₀ hT).mp hBound
      nlinarith only [this])
  have hCut : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hLeftTail : law T (Iio (-R)) ≤ ENNReal.ofReal (Real.exp (-T * (B + 1))) :=
    hTail _ (-1) (by
      intro x hx
      have hx' := mul_le_mul_of_nonneg_left (show x ≤ -R from hx.le) hT.le
      nlinarith only [hx']) hLeft
  have hRightTail : law T (Ioi R) ≤ ENNReal.ofReal (Real.exp (-T * (B + 1))) :=
    hTail _ 1 (by
      intro x hx
      have hx' := mul_le_mul_of_nonneg_left (show R ≤ x from hx.le) hT.le
      nlinarith only [hx']) hRight
  rw [hCut]
  refine (measure_union_le _ _).trans ((add_le_add hLeftTail hRightTail).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul,
    ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hT₂]))

/-- Local two-sided bounds and exponential tightness imply the scalar open- and closed-set
large-deviation bounds. The inequalities are expressed without taking logarithms of zero. -/
private theorem scalar_ldp_of_local_probability_bounds
    (law : ℝ → Measure ℝ) [∀ T : ℝ, IsFiniteMeasure (law T)] (I : ℝ → ℝ)
    (hLocal : ∀ a ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ T in atTop,
        let p := (law T).real (Ioo (a - δ) (a + δ))
        Real.exp (-T * (I a + ε)) ≤ p ∧ p ≤ Real.exp (-T * (I a - ε)))
    (hTight : ∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop,
      law T ((Icc (-R) R)ᶜ) ≤ ENNReal.ofReal (Real.exp (-T * B))) :
    (∀ (G : Set ℝ), IsOpen G → ∀ a ∈ G, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      ENNReal.ofReal (Real.exp (-T * (I a + ε))) ≤ law T G) ∧
    (∀ (F : Set ℝ), IsClosed F → ∀ B : ℝ, (∀ a ∈ F, B ≤ I a) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
        law T F ≤ ENNReal.ofReal (Real.exp (-T * (B - ε)))) := by
  constructor
  · intro G hG a ha ε hε
    obtain ⟨δ₀, hδ₀, hAt⟩ := hLocal a ε hε
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds ha)
    let δ := min r δ₀ / 2
    have hδ : 0 < δ := div_pos (lt_min hr hδ₀) (by norm_num)
    have hδr : δ < r := by
      dsimp [δ]
      linarith only [min_le_left r δ₀, hr]
    have hδlt : δ < δ₀ := by
      dsimp [δ]
      linarith only [min_le_right r δ₀, hδ₀]
    have hSub : Ioo (a - δ) (a + δ) ⊆ G := by
      intro x hx
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith only [hx.1, hδr], by linarith only [hx.2, hδr]⟩
    filter_upwards [hAt δ hδ hδlt] with T hT
    refine le_trans (ENNReal.ofReal_le_ofReal hT.1) ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).le.trans (measure_mono hSub)
  · intro F hF B hB ε hε
    obtain ⟨R, -, hOutside⟩ := hTight (B - ε / 2)
    let K := F ∩ Icc (-R) R
    have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hF.inter isClosed_Icc) inter_subset_right
    have hCenters (a : K) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T in atTop,
        law T (Ioo (a.val - δ) (a.val + δ)) ≤
          ENNReal.ofReal (Real.exp (-T * (B - ε / 2))) := by
      obtain ⟨δ₀, hδ₀, hAt⟩ := hLocal a (ε / 2) (by positivity)
      refine ⟨δ₀ / 2, by positivity, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hAt (δ₀ / 2) (by positivity) (by linarith)] with T hT h
      rw [← ENNReal.ofReal_toReal (measure_ne_top (law T) (Ioo _ _))]
      apply ENNReal.ofReal_le_ofReal
      exact h.2.trans (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left (hB a a.property.1) hT.le]))
    choose δ hδ hCenters using hCenters
    let U (a : K) := Ioo (a.val - δ a) (a.val + δ a)
    have hCover : K ⊆ ⋃ a, U a := by
      intro x hx
      let a : K := ⟨x, hx⟩
      exact mem_iUnion_of_mem a ⟨by linarith [hδ a], by linarith [hδ a]⟩
    obtain ⟨N, hN⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo) hCover
    have hSub : F ⊆ (⋃ a ∈ N, U a) ∪ (Icc (-R) R)ᶜ := by
      intro x hx
      by_cases hs : x ∈ Icc (-R) R
      · exact Or.inl (hN ⟨hx, hs⟩)
      · exact Or.inr hs
    let n : ℝ := N.card + 1
    have hn : 0 < n := by dsimp [n]; positivity
    filter_upwards [eventually_ge_atTop (Real.log n / (ε / 2)), hOutside,
      (eventually_all_finset N).mpr (fun a _ => hCenters a)] with T hT hOutside hIn
    let E := Real.exp (-T * (B - ε / 2))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    calc
      law T F ≤ law T (⋃ a ∈ N, U a) + law T (Icc (-R) R)ᶜ :=
        (measure_mono hSub).trans (measure_union_le _ _)
      _ ≤ (∑ a ∈ N, ENNReal.ofReal E) + ENNReal.ofReal E :=
        add_le_add ((measure_biUnion_finset_le N U).trans
          (Finset.sum_le_sum fun a ha => hIn a ha)) hOutside
      _ = ENNReal.ofReal (n * E) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hE),
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => hE) hE]
        congr 1
        simp [n, add_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-T * (B - ε))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [show n * E = Real.exp (Real.log n + (-T * (B - ε / 2))) by
          rw [Real.exp_add, Real.exp_log hn]]
        exact Real.exp_le_exp.mpr (by
          have h := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hT
          nlinarith only [h])

/-- On the real line the finite convex dual has compact sublevel sets. -/
private theorem scalar_convex_dual_sublevels_compact
    (cgf : ℝ → ℝ) (j c : ℝ) (hc : 0 < c)
    (hQuad : ∀ θ, j * θ + c * θ ^ 2 ≤ cgf θ) (r : ℝ) :
    IsCompact {a : ℝ | sSup (Set.range fun θ : ℝ => θ * a - cgf θ) ≤ r} := by
  let S := {a : ℝ | sSup (Set.range fun θ : ℝ => θ * a - cgf θ) ≤ r}
  have hUpper (a : ℝ) : BddAbove (Set.range fun θ : ℝ => θ * a - cgf θ) := by
    refine ⟨(a - j) ^ 2 / (4 * c), ?_⟩
    rintro _ ⟨θ, rfl⟩
    refine (le_div_iff₀ (show 0 < 4 * c by positivity)).mpr ?_
    have h := mul_le_mul_of_nonneg_right (hQuad θ) (show 0 ≤ 4 * c by positivity)
    nlinarith only [h, sq_nonneg (2 * c * θ - (a - j))]
  have hMem (a : ℝ) : a ∈ S ↔ ∀ θ : ℝ, θ * a - cgf θ ≤ r := by
    constructor
    · intro ha θ
      exact (le_csSup (hUpper a) (Set.mem_range_self θ)).trans ha
    · exact fun h => csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact h θ)
  have hClosed : IsClosed S := by
    rw [show S = ⋂ θ : ℝ, {a : ℝ | θ * a - cgf θ ≤ r} by
      ext a
      simp only [mem_iInter, mem_ofPred_eq]
      exact hMem a]
    exact isClosed_iInter fun θ =>
      isClosed_le ((continuous_const.mul continuous_id).sub continuous_const) continuous_const
  have hBound : S ⊆ Icc (-(r + cgf (-1))) (r + cgf 1) := by
    intro a ha
    have hSmall := (hMem a).mp ha (-1)
    have hLarge := (hMem a).mp ha 1
    constructor <;> linarith only [hSmall, hLarge]
  exact isCompact_Icc.of_isClosed_subset hClosed hBound

/-- The eigenspace attached to a positive eigenvector of a finite irreducible Metzler
matrix is one dimensional. Conjugation by that eigenvector gives a Markov generator,
and its harmonic functions are constant. -/
private theorem positive_generator_eigenline
    (L : Matrix V V ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ L x y)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < L a b) x y)
    (eig : ℝ) (v w : V → ℝ) (hv : ∀ x, 0 < v x)
    (hLv : L *ᵥ v = eig • v) (hLw : L *ᵥ w = eig • w) [Nonempty V] :
    ∃ c : ℝ, w = c • v := by
  let R : Matrix V V ℝ := Matrix.of fun x y =>
    L x y * v y / v x - if y = x then eig else 0
  have hScale (g : V → ℝ) (x : V) : (R *ᵥ g) x =
      (L *ᵥ fun y => v y * g y) x / v x - eig * g x := by
    simp only [R, Matrix.of_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hRow (x : V) : ∑ y, R x y = 0 := by
    have h := hScale (fun _ => 1) x
    simp only [mul_one] at h
    rw [hLv] at h
    have hVal : (eig • v) x / v x = eig := by
      change eig * v x / v x = eig
      exact mul_div_cancel_right₀ eig (hv x).ne'
    rw [hVal, sub_self] at h
    simpa only [Matrix.mulVec, dotProduct, mul_one] using h
  have hGen : IsMarkovGenerator R :=
    ⟨fun x y hxy => by
      change 0 ≤ L x y * v y / v x - if y = x then eig else 0
      rw [if_neg hxy.symm, sub_zero]
      exact div_nonneg (mul_nonneg (hOff x y hxy) (hv y).le) (hv x).le,
    hRow⟩
  have hRIrr : IsIrreducibleGenerator R := by
    intro x y
    induction hIrr x y with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hEdge ih =>
      by_cases hab : a = b
      · subst b
        exact ih
      apply ih.tail
      change 0 < L a b * v b / v a - if b = a then eig else 0
      rw [if_neg (Ne.symm hab), sub_zero]
      exact div_pos (mul_pos hEdge (hv b)) (hv a)
  let g (x : V) := w x / v x
  have hg : (fun y => v y * g y) = w := by
    funext y
    change v y * (w y / v y) = w y
    rw [mul_comm (v y), div_mul_cancel₀ _ (hv y).ne']
  have hHarmonic : R *ᵥ g = 0 := by
    funext x
    rw [hScale, hg, hLw]
    change eig * w x / v x - eig * (w x / v x) = 0
    rw [mul_div_assoc, sub_self]
  obtain ⟨c, hc⟩ := markov_harmonic_const R hGen hRIrr g hHarmonic
  refine ⟨c, funext fun x => ?_⟩
  exact (div_eq_iff (hv x).ne').mp (hc x)

private theorem matrix_vec_application_continuous :
    Continuous (fun p : Matrix V V ℝ × (V → ℝ) => p.1 *ᵥ p.2) :=
  continuous_fst.matrix_mulVec continuous_snd

/-- Any cluster point of normalized positive right eigenvectors is the unique normalized
right eigenvector at the limiting parameter. -/
private theorem normalized_eigenvector_tendsto
    (L : ℝ → Matrix V V ℝ) (cgf : ℝ → ℝ) (v : ℝ → V → ℝ) (θ : ℝ) (u : V → ℝ)
    (hContL : ContinuousAt L θ) (hv : ∀ s x, 0 < v s x)
    (hvNorm : ∀ s, ∑ x, v s x = 1)
    (hvEigen : ∀ s, L s *ᵥ v s = cgf s • v s)
    (hu : ∀ x, 0 < u x) (huL : u ᵥ* L θ = cgf θ • u)
    (hSimple : ∀ w : V → ℝ, L θ *ᵥ w = cgf θ • w → ∃ c : ℝ, w = c • v θ) :
    Tendsto v (𝓝 θ) (𝓝 (v θ)) := by
  apply (isCompact_stdSimplex ℝ V).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun s => ⟨fun x => (hv s x).le, hvNorm s⟩
  · intro w hw hCluster
    obtain ⟨U, hU, hvU⟩ := mapClusterPt_iff_ultrafilter.mp hCluster
    have hLU : Tendsto L (U : Filter ℝ) (𝓝 (L θ)) := hContL.tendsto.mono_left hU
    have hPairU : Tendsto (fun s => (L s, v s)) (U : Filter ℝ) (𝓝 (L θ, w)) :=
      hLU.prodMk_nhds hvU
    have hLvU : Tendsto (fun s => L s *ᵥ v s) (U : Filter ℝ) (𝓝 (L θ *ᵥ w)) :=
      (matrix_vec_application_continuous.tendsto (L θ, w)).comp hPairU
    have hSum : Continuous (fun z : V → ℝ => ∑ x, z x) :=
      continuous_finsetSum _ fun x _ => continuous_apply x
    have hCGF : ∀ s, (∑ x, (L s *ᵥ v s) x) = cgf s := by
      intro s
      rw [hvEigen]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hvNorm, mul_one]
    have hCGFU : Tendsto cgf (U : Filter ℝ) (𝓝 (∑ x, (L θ *ᵥ w) x)) := by
      simpa only [Function.comp_def, hCGF] using (hSum.tendsto _).comp hLvU
    have hEigenw : L θ *ᵥ w = (∑ x, (L θ *ᵥ w) x) • w :=
      tendsto_nhds_unique hLvU (by simpa only [hvEigen] using hCGFU.smul hvU)
    have huw : 0 < u ⬝ᵥ w := by
      obtain ⟨x, hx⟩ : ∃ x, 0 < w x := by
        by_contra! hn
        have hz : ∀ x, w x = 0 := fun x => le_antisymm (hn x) (hw.1 x)
        simpa [hz] using hw.2
      exact Finset.sum_pos' (fun x _ => mul_nonneg (hu x).le (hw.1 x))
        ⟨x, Finset.mem_univ _, mul_pos (hu x) hx⟩
    let eigW := ∑ x, (L θ *ᵥ w) x
    have hEigenw' : L θ *ᵥ w = eigW • w := hEigenw
    have hEigEq : eigW = cgf θ := by
      refine mul_right_cancel₀ huw.ne' ?_
      calc
        eigW * (u ⬝ᵥ w) = u ⬝ᵥ (eigW • w) := by rw [dotProduct_smul, smul_eq_mul]
        _ = u ⬝ᵥ (L θ *ᵥ w) := congrArg (fun z => u ⬝ᵥ z) hEigenw'.symm
        _ = (u ᵥ* L θ) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = cgf θ * (u ⬝ᵥ w) := by rw [huL, smul_dotProduct, smul_eq_mul]
    rw [hEigEq] at hEigenw'
    obtain ⟨c, hc⟩ := hSimple w hEigenw'
    have hc₁ := hw.2
    rw [hc] at hc₁
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hvNorm, mul_one] at hc₁
    rwa [hc₁, one_smul] at hc

/-- Pair the two eigenvector equations with the same left and right vectors to
obtain the scalar secant from the matrix secant. -/
private theorem matrix_secant_eigenvalue
    (A C : Matrix V V ℝ) (u w : V → ℝ) (x y t r : ℝ)
    (hA : u ᵥ* A = x • u) (hC : C *ᵥ w = y • w) (huw : u ⬝ᵥ w ≠ 0) :
    (u ⬝ᵥ (((t - r)⁻¹ • (C - A)) *ᵥ w)) / (u ⬝ᵥ w) = (y - x) / (t - r) := by
  have hLeft : u ⬝ᵥ (A *ᵥ w) = x * (u ⬝ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, hA, smul_dotProduct, smul_eq_mul]
  have hRight : u ⬝ᵥ (C *ᵥ w) = y * (u ⬝ᵥ w) := by
    rw [hC, dotProduct_smul, smul_eq_mul]
  have hSub : u ⬝ᵥ ((C - A) *ᵥ w) = (y - x) * (u ⬝ᵥ w) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hRight, hLeft, sub_mul]
  have hNumer : u ⬝ᵥ (((t - r)⁻¹ • (C - A)) *ᵥ w) =
      (t - r)⁻¹ * ((y - x) * (u ⬝ᵥ w)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, hSub, smul_eq_mul]
  rw [hNumer, ← mul_assoc, mul_div_cancel_right₀ _ huw, div_eq_inv_mul]

set_option maxHeartbeats 800000 in
private theorem finite_matrix_pair_tendsto {ι : Type*} {l : Filter ι}
    (u : V → ℝ) {A : ι → Matrix V V ℝ} {B : Matrix V V ℝ}
    {w : ι → V → ℝ} {z : V → ℝ}
    (hA : Tendsto A l (𝓝 B)) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun s => u ⬝ᵥ (A s *ᵥ w s)) l (𝓝 (u ⬝ᵥ (B *ᵥ z))) := by
  change Tendsto (fun s => ∑ i, u i * (∑ j, A s i j * w s j)) l
    (𝓝 (∑ i, u i * (∑ j, B i j * z j)))
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi : Tendsto (fun s => A s i) l (𝓝 (B i)) := tendsto_pi_nhds.mp hA i
  have hRow : Tendsto (fun s => ∑ j, A s i j * w s j) l (𝓝 (∑ j, B i j * z j)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have hij : Tendsto (fun s => A s i j) l (𝓝 (B i j)) := tendsto_pi_nhds.mp hi j
    have hj : Tendsto (fun s => w s j) l (𝓝 (z j)) := tendsto_pi_nhds.mp hw j
    exact hij.mul hj
  exact hRow.const_mul (u i)

private theorem finite_vector_pair_tendsto {ι : Type*} {l : Filter ι}
    (u : V → ℝ) {w : ι → V → ℝ} {z : V → ℝ}
    (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun s => u ⬝ᵥ w s) l (𝓝 (u ⬝ᵥ z)) := by
  change Tendsto (fun s => ∑ i, u i * w s i) l (𝓝 (∑ i, u i * z i))
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi : Tendsto (fun s => w s i) l (𝓝 (z i)) := tendsto_pi_nhds.mp hw i
  exact hi.const_mul (u i)

/-- An explicitly evaluated scalar secant gives the derivative by convergence of
its numerator and denominator. -/
private theorem hasDerivAt_of_secant_quotient
    (f n d : ℝ → ℝ) (θ a b : ℝ)
    (hn : Tendsto n (𝓝[≠] θ) (𝓝 a)) (hd : Tendsto d (𝓝[≠] θ) (𝓝 b))
    (hb : b ≠ 0) (hSec : ∀ s, n s / d s = slope f θ s) :
    HasDerivAt f (a / b) θ := by
  have hRatio : Tendsto (fun s => n s / d s) (𝓝[≠] θ) (𝓝 (a / b)) := hn.div hd hb
  have hEq : (fun s => n s / d s) =ᶠ[𝓝[≠] θ] slope f θ := Eventually.of_forall hSec
  exact hasDerivAt_iff_tendsto_slope.mpr (hRatio.congr' hEq)

/-- The scalar secants converge when the matrix secants and the right eigenvectors
converge. -/
private theorem eigenvalue_hasDerivAt_of_eigenvector_limit [Nonempty V]
    (L : ℝ → Matrix V V ℝ) (cgf : ℝ → ℝ) (v : ℝ → V → ℝ)
    (θ : ℝ) (u : V → ℝ) (B : Matrix V V ℝ)
    (hv : ∀ s x, 0 < v s x) (hu : ∀ x, 0 < u x) (huL : u ᵥ* L θ = cgf θ • u)
    (hvEigen : ∀ s, L s *ᵥ v s = cgf s • v s)
    (hSlope : Tendsto (fun s => (s - θ)⁻¹ • (L s - L θ)) (𝓝[≠] θ) (𝓝 B))
    (hvNear : Tendsto v (𝓝[≠] θ) (𝓝 (v θ))) :
    HasDerivAt cgf ((u ⬝ᵥ (B *ᵥ v θ)) / (u ⬝ᵥ v θ)) θ := by
  let numer (s : ℝ) := u ⬝ᵥ (((s - θ)⁻¹ • (L s - L θ)) *ᵥ v s)
  let denom (s : ℝ) := u ⬝ᵥ v s
  have hNumer : Tendsto numer (𝓝[≠] θ) (𝓝 (u ⬝ᵥ (B *ᵥ v θ))) :=
    finite_matrix_pair_tendsto u hSlope hvNear
  have hDenom : Tendsto denom (𝓝[≠] θ) (𝓝 (u ⬝ᵥ v θ)) :=
    finite_vector_pair_tendsto u hvNear
  have hPos (s : ℝ) : 0 < denom s :=
    Finset.sum_pos (fun x _ => mul_pos (hu x) (hv s x)) Finset.univ_nonempty
  have hSecant (s : ℝ) : numer s / denom s = slope cgf θ s := by
    calc
      _ = (cgf s - cgf θ) / (s - θ) :=
        matrix_secant_eigenvalue (L θ) (L s) u (v s) (cgf θ) (cgf s) s θ
          huL (hvEigen s) (hPos s).ne'
      _ = _ := (slope_def_field cgf θ s).symm
  exact hasDerivAt_of_secant_quotient cgf numer denom θ
    (u ⬝ᵥ (B *ᵥ v θ)) (u ⬝ᵥ v θ) hNumer hDenom (hPos θ).ne' hSecant

/-- The actual scaled log MGF is differentiable at every real tilt. -/
theorem markov_jump_current_scaled_log_mgf_differentiable
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hμ : ∀ x, 0 ≤ μ x) (hNorm : ∑ x, μ x = 1)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) :
    ∃ cgf : ℝ → ℝ, Differentiable ℝ cgf ∧ ∀ θ : ℝ,
      Tendsto (fun T =>
        Real.log (jumpCurrentExpect Q μ d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 (cgf θ)) := by
  haveI : Nonempty V := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    letI : IsEmpty V := hn
    simpa using hNorm
  let L := tiltedGenerator Q d
  have hData (s : ℝ) := markov_jump_current_scaled_log_mgf_tendsto Q μ d Λ s
    hOff hIrr hμ hNorm hAnti hΛ
  choose cgf hEigen hTendsto using hData
  refine ⟨cgf, fun θ => ?_, hTendsto⟩
  have hNormEigen (s : ℝ) :
      ∃ v : V → ℝ, (∀ x, 0 < v x) ∧ (∑ x, v x) = 1 ∧ L s *ᵥ v = cgf s • v := by
    obtain ⟨v, hv, he⟩ := hEigen s
    let z := ∑ x, v x
    have hz : 0 < z := Finset.sum_pos (fun x _ => hv x) Finset.univ_nonempty
    refine ⟨z⁻¹ • v, fun x => mul_pos (inv_pos.mpr hz) (hv x), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hz.ne'
    · rw [Matrix.mulVec_smul, show L s *ᵥ v = cgf s • v from he, smul_comm]
  choose v hv hvNorm hvEigen using hNormEigen
  have hOffL (x y : V) (hxy : x ≠ y) : 0 ≤ L θ x y :=
    mul_nonneg (hOff x y hxy) (Real.exp_pos _).le
  have hReach (x y : V) : Relation.ReflTransGen (fun a b => 0 < L θ a b) x y :=
    Relation.ReflTransGen.mono (fun _ _ h => mul_pos h (Real.exp_pos _)) x y (hIrr x y)
  have hOffT (x y : V) (hxy : x ≠ y) : 0 ≤ Qᵀ x y := hOff y x hxy.symm
  have hIrrT (x y : V) : Relation.ReflTransGen (fun a b => 0 < Qᵀ a b) x y :=
    (Relation.reflTransGen_swap (r := fun a b => 0 < Q a b)).mpr (hIrr y x)
  obtain ⟨leftEig, ⟨u, hu, huL⟩, -⟩ :=
    markov_jump_current_scaled_log_mgf_tendsto Qᵀ μ (fun x y => d y x) Λ θ
      hOffT hIrrT hμ hNorm (fun x y => hAnti y x) hΛ
  change (L θ)ᵀ *ᵥ u = leftEig • u at huL
  rw [Matrix.mulVec_transpose] at huL
  have huv : 0 < u ⬝ᵥ v θ := Finset.sum_pos
    (fun x _ => mul_pos (hu x) (hv θ x)) Finset.univ_nonempty
  have hEigLeft : leftEig = cgf θ := by
    refine mul_right_cancel₀ huv.ne' ?_
    calc
      leftEig * (u ⬝ᵥ v θ) = (u ᵥ* L θ) ⬝ᵥ v θ := by rw [huL, smul_dotProduct, smul_eq_mul]
      _ = u ⬝ᵥ (L θ *ᵥ v θ) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = cgf θ * (u ⬝ᵥ v θ) := by rw [hvEigen, dotProduct_smul, smul_eq_mul]
  rw [hEigLeft] at huL
  have hSimple (w : V → ℝ) (hw : L θ *ᵥ w = cgf θ • w) :
      ∃ c : ℝ, w = c • v θ :=
    positive_generator_eigenline (L θ) hOffL hReach (cgf θ) (v θ) w (hv θ) (hvEigen θ) hw
  have hContL : Continuous L := by
    apply continuous_matrix
    intro x y
    change Continuous fun s => Q x y * Real.exp (s * d x y)
    fun_prop

  have hvTendsto : Tendsto v (𝓝 θ) (𝓝 (v θ)) :=
    normalized_eigenvector_tendsto L cgf v θ u hContL.continuousAt hv hvNorm hvEigen
      hu huL hSimple
  let B : Matrix V V ℝ := Matrix.of fun x y =>
    Q x y * (Real.exp (θ * d x y) * d x y)
  have hSlope :
      Tendsto (fun s => (s - θ)⁻¹ • (L s - L θ)) (𝓝[≠] θ) (𝓝 B) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    have hxy : HasDerivAt (fun s => L s x y) (B x y) θ := by
      have h := (((hasDerivAt_id θ).mul_const (d x y)).exp).const_mul (Q x y)
      simpa only [L, B, tiltedGenerator, Matrix.of_apply, id_eq, one_mul, mul_one] using h
    simpa only [slope_fun_def_field, div_eq_inv_mul, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul] using hxy.tendsto_slope
  have hvNear : Tendsto v (𝓝[≠] θ) (𝓝 (v θ)) := hvTendsto.mono_left inf_le_left
  exact (eigenvalue_hasDerivAt_of_eigenvector_limit L cgf v θ u B hv hu huL hvEigen
    hSlope hvNear).differentiableAt

private lemma markov_entropy_positive_of_nonzero_current
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hAnti : ∀ x y, d y x = -d x y)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    0 < markovEntropyRate Q π := by
  let a (x y : V) := π x * Q x y
  let e (x y : V) := if x = y then 0 else a x y * Real.log (a x y / a y x)
  have hEdge (x y : V) : 0 ≤ e x y + e y x ∧ (a x y ≠ a y x → 0 < e x y + e y x) := by
    by_cases hxy : x = y
    · subst y
      simp [e]
    by_cases hQ : 0 < Q x y
    · have ha : 0 < a x y := mul_pos (hPos x) hQ
      have hb : 0 < a y x := mul_pos (hPos y) (hRev x y hQ)
      have hPair : e x y + e y x = (a x y - a y x) * Real.log (a x y / a y x) := by
        simp only [e, if_neg hxy, if_neg (Ne.symm hxy), Real.log_div ha.ne' hb.ne',
          Real.log_div hb.ne' ha.ne']
        ring
      have hStrict (h : a x y ≠ a y x) : 0 < e x y + e y x := by
        rw [hPair]
        rcases lt_or_gt_of_ne h with hab | hba
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr hab)
            (Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab))
        · exact mul_pos (sub_pos.mpr hba)
            (Real.log_pos ((one_lt_div hb).mpr hba))
      refine ⟨?_, hStrict⟩
      by_cases heq : a x y = a y x
      · rw [hPair, heq, sub_self, zero_mul]
      · exact (hStrict heq).le
    · have hxy₀ : Q x y = 0 := le_antisymm (le_of_not_gt hQ) (hOff x y hxy)
      have hyx₀ : Q y x = 0 :=
        le_antisymm (le_of_not_gt fun h => hQ (hRev y x h)) (hOff y x (Ne.symm hxy))
      simp [e, a, hxy₀, hyx₀]
  have hWitness : ∃ x y, a x y ≠ a y x := by
    by_contra! hSymm
    have hZero : (∑ x, ∑ y, a x y * d x y) = -(∑ x, ∑ y, a x y * d x y) := by
      calc
        _ = ∑ x, ∑ y, a y x * d y x := Finset.sum_comm
        _ = _ := by
          simp only [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [hAnti x y, hSymm y x, mul_neg]
    apply hj
    change (∑ x, ∑ y, a x y * d x y) = 0
    linarith only [hZero]
  obtain ⟨x, y, hxy⟩ := hWitness
  have hSum : 0 < ∑ x, ∑ y, (e x y + e y x) := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => (hEdge i j).1))
      ⟨x, Finset.mem_univ x, ?_⟩
    exact Finset.sum_pos' (fun j _ => (hEdge x j).1)
      ⟨y, Finset.mem_univ y, (hEdge x y).2 hxy⟩
  simp only [Finset.sum_add_distrib] at hSum
  rw [Finset.sum_comm (f := fun x y => e y x)] at hSum
  change 0 < (∑ x, ∑ y, e x y) + ∑ x, ∑ y, e x y at hSum
  change 0 < ∑ x, ∑ y, e x y
  linarith only [hSum]

/-- The stationary scalar empirical current has open- and closed-set large-deviation bounds
with a rate function bounded above by the dissipation parabola. -/
theorem markov_jump_empirical_current_rate_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    ∃ cgf : ℝ → ℝ,
      Differentiable ℝ cgf ∧
      (∀ θ : ℝ, Tendsto
        (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 (cgf θ))) ∧
      let I (a : ℝ) := sSup (Set.range fun θ : ℝ => θ * a - cgf θ)
      (∀ a, 0 ≤ I a ∧ I a ≤ markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2)) ∧
      (∀ r : ℝ, IsCompact {a : ℝ | I a ≤ r}) ∧
      (∀ (G : Set ℝ), IsOpen G → ∀ a ∈ G, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
        ENNReal.ofReal (Real.exp (-T * (I a + ε))) ≤ uniformizedEmpiricalCurrentLaw Q π d Λ T G) ∧
      (∀ (F : Set ℝ), IsClosed F → ∀ B : ℝ, (∀ a ∈ F, B ≤ I a) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
          uniformizedEmpiricalCurrentLaw Q π d Λ T F ≤ ENNReal.ofReal (Real.exp (-T * (B - ε)))) := by
  dsimp only
  have hNe : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    letI : IsEmpty V := hE
    simpa using hNorm
  have hGen : IsMarkovGenerator Q := ⟨hOff, hRow⟩
  have hπQ : π ᵥ* Q = 0 := by
    funext y
    simpa [Matrix.vecMul, dotProduct] using hStat y
  obtain ⟨π₀, hPos₀, hNorm₀, hStat₀⟩ := markov_stationary_exists Q hGen hIrr
  have hπEq : π = π₀ := markov_stationary_unique Q hGen hIrr π₀ π hStat₀ hNorm₀ hπQ hNorm
  have hPos : ∀ x, 0 < π x := hπEq.symm ▸ hPos₀
  have hσ := markov_entropy_positive_of_nonzero_current Q π d hOff hRev hPos hAnti hj
  let j := ∑ x, ∑ y, π x * Q x y * d x y
  let σ := markovEntropyRate Q π
  let M (T θ : ℝ) := jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))
  let law (T : ℝ) :=
    if 0 < T then uniformizedEmpiricalCurrentLaw Q π d Λ T else Measure.dirac 0
  have hπ (x : V) : 0 ≤ π x := (hPos x).le
  letI instLawProbability (T : ℝ) : IsProbabilityMeasure (law T) := by
    by_cases hT : 0 < T
    · simpa only [law, if_pos hT] using
        uniformized_empirical_current_isProbabilityMeasure Q π d Λ T hOff hRow hπ hNorm
          hAnti hΛ hEsc hT
    · simp only [law, if_neg hT]
      infer_instance
  have hMom {T : ℝ} (hT : 0 < T) (θ : ℝ) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (T * θ * x)) ∂(law T)) = ENNReal.ofReal (M T θ) := by
    simp only [law, if_pos hT]
    rw [mul_comm T]
    exact uniformized_empirical_current_lintegral_exp Q π d Λ T θ hOff hπ hAnti hΛ hEsc hT
  have hM {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < M T θ := by
    apply ENNReal.ofReal_pos.mp
    rw [← hMom hT θ, lintegral_pos_iff_support (by fun_prop)]
    rw [show Function.support (fun x : ℝ => ENNReal.ofReal (Real.exp (T * θ * x))) = univ by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    rw [measure_univ]
    exact zero_lt_one
  obtain ⟨cgf, hDiff, hTendsto⟩ :=
    markov_jump_current_scaled_log_mgf_differentiable Q π d Λ hOff hIrr hπ hNorm hAnti hΛ
  refine ⟨cgf, hDiff, hTendsto, ?_⟩
  let I (a : ℝ) := sSup (Set.range fun b : ℝ => b * a - cgf b)
  have hc : 0 < j ^ 2 / σ := div_pos (sq_pos_of_ne_zero hj) hσ
  have hQuad (θ : ℝ) : j * θ + j ^ 2 / σ * θ ^ 2 ≤ cgf θ := by
    have h := markov_jump_current_scaled_limit_parabola Q π d Λ θ hOff hRow hRev
      hPos hNorm hStat hAnti hΛ hσ (cgf θ) (hTendsto θ)
    change θ * j + θ ^ 2 * j ^ 2 / σ ≤ cgf θ at h
    convert h using 1 <;> ring
  have hLocal (a ε : ℝ) (hε : 0 < ε) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ᶠ T in atTop,
        let p := (law T).real (Ioo (a - δ) (a + δ))
        Real.exp (-T * (I a + ε)) ≤ p ∧ p ≤ Real.exp (-T * (I a - ε)) :=
    scalar_local_rate_eq_convex_dual law M cgf j (j ^ 2 / σ) hc hQuad hDiff
      (fun {T} hT θ => @hM T hT θ) (fun {T} hT θ => @hMom T hT θ) hTendsto a ε hε
  have hTight := scalar_exponential_tightness_of_scaled_log_mgf law M cgf
    (fun {T} hT θ => @hM T hT θ) (fun {T} hT θ => @hMom T hT θ) hTendsto
  obtain ⟨hOpen, hClosed⟩ := scalar_ldp_of_local_probability_bounds law I hLocal hTight
  have hNonneg (a : ℝ) : 0 ≤ I a := by
    by_contra! ha
    have hε : 0 < -(I a) / 2 := by linarith
    obtain ⟨T, hT, h⟩ := (eventually_gt_atTop (0 : ℝ)).and
      (hOpen univ isOpen_univ a trivial (-(I a) / 2) hε) |>.exists
    rw [measure_univ, ← ENNReal.ofReal_one] at h
    have he := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h
    rw [← Real.exp_zero, Real.exp_le_exp] at he
    have hImpossible : 0 < -T * (I a + -(I a) / 2) := by nlinarith only [mul_neg_of_pos_of_neg hT ha]
    exact (not_lt_of_ge he) hImpossible
  refine ⟨fun a => ⟨hNonneg a, ?_⟩, fun r => ?_, ?_, ?_⟩
  · exact markov_jump_current_asymptotic_convex_dual_parabola Q π d Λ a hOff hRow
      hRev hPos hNorm hStat hAnti hΛ hσ hj cgf hTendsto
  · exact scalar_convex_dual_sublevels_compact cgf j (j ^ 2 / σ) hc hQuad r
  · intro G hG a ha ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), hOpen G hG a ha ε hε] with T hT h
    simpa only [law, if_pos hT] using h
  · intro F hF B hB ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), hClosed F hF B hB ε hε] with T hT h
    simpa only [law, if_pos hT] using h

end Coelestis.Nonequilibrium
