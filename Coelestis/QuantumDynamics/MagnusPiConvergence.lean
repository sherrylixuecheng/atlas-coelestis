import Coelestis.QuantumDynamics.DysonEvolution
import Coelestis.QuantumDynamics.MagnusLocalConvergence
import Coelestis.QuantumDynamics.MagnusNegativeRay
import Coelestis.QuantumDynamics.MagnusResolventAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# QD-11 · Magnus convergence below π in the operator 2-norm

Setting: a finite-dimensional nontrivial complex inner-product space `E`, the algebra
`E →L[ℂ] E` with the operator norm (the operator 2-norm), a continuous generator
`A : ℝ → E →L[ℂ] E`, observation time `t ≥ 0` and a complex coupling `z` multiplying the
generator. The Magnus series is `magnusCouplingSeries A t` (QD-31): the formal logarithm of
the ordered Dyson coefficients, a power series in `z`.

Main result (`magnusCouplingSeries_radius_ge_pi`): its radius of convergence is at least
every `r ≥ 0` with `r · ∫₀ᵗ ‖A‖ < π`. Hence (`summable_norm_magnusCouplingSeries_pi`) the
Magnus series converges absolutely whenever `‖z‖ · ∫₀ᵗ ‖A‖ < π`; at `z = 1` this is the
criterion `∫₀ᵗ ‖A‖ < π`. The sum is the resolvent-integral logarithm of the propagator, and
(`exp_tsum_magnusCouplingSeries_pi`) its exponential is the propagator: `exp Ω(t) = Y(t)`.

Proof (Moan–Niesen, Blanes–Casas–Oteo–Ros §2.7.3):
1. The summed Dyson series of `z • A` is differentiable at every real time (a reflection
   identity gives the factorial majorant at negative times) and equals `1 + Σ zⁿ Dₙ(t)`.
2. QD-32/MagnusNegativeRay: while `‖z‖ ∫ ‖A‖ < π` the propagator has no nonpositive real
   eigenvalue, so the segment `1 + s (U − 1)`, `s ∈ [0, 1]`, is invertible.
3. QD-35: the resolvent integral `∫₀¹ (1 + s(U−1))⁻¹ (U−1) ds` is analytic there, so it is
   complex differentiable in `z` on the open disk.
4. For `‖U − 1‖ < 1` the resolvent integral equals the logarithm series (termwise
   integration of the Neumann series), so near `z = 0` it agrees with `log(1 + Σ zⁿ Dₙ)`,
   whose Taylor series is the Magnus series (QD-31).
5. Cauchy: a function holomorphic on a disk has its Taylor series converging on the disk;
   uniqueness of power series identifies that series with the Magnus series.
6. `exp (log (1 + X)) = 1 + X` for `‖X‖ < 1` (the path `s ↦ exp(-log(1+sX)) (1+sX)` has zero
   derivative; all terms are power series in `X` and commute). Hence `exp ∘ L = U` near `z = 0`,
   and the identity theorem on the connected disk gives `exp (L z) = U z` on the whole disk.

Not covered: real (non-complexified) matrices with the real operator norm are covered only
after embedding into the complex space (not formalized here); integrable but discontinuous
generators; infinite-dimensional Hilbert spaces (spectrum versus eigenvalues); sharpness of π.

The two lemmas `magnus_coupling_spectrum_avoids_nonpositive` and `magnus_resolvent_segment_isUnit`
are GPT-6.2 Sol medium code restored verbatim; the rest of the module is Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Nat ENNReal NNReal unitInterval

namespace Coelestis.QuantumDynamics

section Real

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

omit [CompleteSpace B] in
/-- Reflection of time: the ordered coefficients at negative time are those of the
reflected generator `v ↦ -A(-v)` at positive time. -/
theorem dysonOrderedTerm_neg (A : ℝ → B) (n : ℕ) (s : ℝ) :
    dysonOrderedTerm A n (-s) = dysonOrderedTerm (fun v => -A (-v)) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (∫ u in 0..-s, A u * dysonOrderedTerm A n u) =
      ∫ v in 0..s, (-A (-v)) * dysonOrderedTerm (fun v => -A (-v)) n v
    have hRefl := intervalIntegral.integral_comp_neg (a := 0) (b := s)
      (fun u => A u * dysonOrderedTerm A n u)
    rw [neg_zero] at hRefl
    rw [← neg_neg (∫ u in 0..-s, A u * dysonOrderedTerm A n u), ← intervalIntegral.integral_symm,
      ← hRefl, ← intervalIntegral.integral_neg]
    congr 1
    funext v
    rw [ih, neg_mul]

private theorem dysonOrderedTerm_norm_le_sym [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ M) (n : ℕ)
    (u : ℝ) (hu : u ∈ Icc (-T) T) :
    ‖dysonOrderedTerm A n u‖ ≤ (M * T) ^ n / (n ! : ℝ) := by
  have hT : 0 ≤ T := by linarith [hu.1, hu.2]
  rcases le_or_gt 0 u with hu0 | hu0
  · have hB : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M := fun s hs => hBound s ⟨by linarith [hs.1], hs.2⟩
    refine (dysonOrderedTerm_norm_le A hA T M hM hB n u ⟨hu0, hu.2⟩).trans ?_
    gcongr
    exact hu.2
  · have hC : Continuous (fun v : ℝ => -A (-v)) := (hA.comp continuous_neg).neg
    have hB : ∀ s ∈ Icc 0 T, ‖-A (-s)‖ ≤ M := fun s hs => by
      rw [norm_neg]; exact hBound (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hEq : dysonOrderedTerm A n u = dysonOrderedTerm (fun v => -A (-v)) n (-u) := by
      rw [← dysonOrderedTerm_neg, neg_neg]
    rw [hEq]
    refine (dysonOrderedTerm_norm_le _ hC T M hM hB n (-u) ⟨by linarith, by linarith [hu.1]⟩).trans ?_
    gcongr <;> first | exact mul_nonneg hM (by linarith) | linarith [hu.1, hu.2]

/-- The summed ordered Dyson series solves `U' = A U` at every real time. -/
theorem dysonEvolution_hasDerivAt_all [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) : HasDerivAt (dysonEvolution A) (A t * dysonEvolution A t) t := by
  let T : ℝ := |t| + 1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hBound : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ M := fun s hs => (hC s hs).trans (le_max_left _ _)
  have ht : t ∈ Ioo (-T) T := by
    constructor <;> dsimp only [T] <;> linarith [neg_abs_le t, le_abs_self t]
  let d : ℕ → ℝ → B
    | 0 => fun _ => 0
    | n + 1 => fun s => A s * dysonOrderedTerm A n s
  let w : ℕ → ℝ
    | 0 => 0
    | n + 1 => M * ((M * T) ^ n / (n ! : ℝ))
  have hw : Summable w := by
    apply (summable_nat_add_iff 1).mp
    exact (Real.summable_pow_div_factorial (M * T)).mul_left M
  have hd (n : ℕ) (s : ℝ) (_ : s ∈ Ioo (-T) T) :
      HasDerivAt (dysonOrderedTerm A n) (d n s) s := by
    cases n with
    | zero => exact hasDerivAt_const s 1
    | succ n =>
      have h := hA.mul (continuous_dysonOrderedTerm A hA n)
      exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
        h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hb (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-T) T) : ‖d n s‖ ≤ w n := by
    have hs' : s ∈ Icc (-T) T := ⟨hs.1.le, hs.2.le⟩
    cases n with
    | zero => simp [d, w]
    | succ n =>
      change ‖A s * dysonOrderedTerm A n s‖ ≤ M * ((M * T) ^ n / (n ! : ℝ))
      exact (norm_mul_le _ _).trans (mul_le_mul (hBound s hs')
        (dysonOrderedTerm_norm_le_sym A hA T M hM hBound n s hs') (norm_nonneg _) hM)
  have hsum : Summable (fun n => dysonOrderedTerm A n t) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * T)) (fun n => ?_)
    exact dysonOrderedTerm_norm_le_sym A hA T M hM hBound n t ⟨ht.1.le, ht.2.le⟩
  have hdSum : Summable (fun n => d n t) := Summable.of_norm_bounded hw (fun n => hb n t ht)
  have hDerivative : (∑' n, d n t) = A t * dysonEvolution A t := by
    rw [hdSum.tsum_eq_zero_add]
    simpa only [d, zero_add, dysonEvolution] using hsum.tsum_mul_left (A t)
  rw [← hDerivative]
  exact hasDerivAt_tsum_of_isPreconnected hw isOpen_Ioo isPreconnected_Ioo hd hb ht hsum ht

end Real

section Coupling

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]

omit [CompleteSpace B] [NormOneClass B] in
/-- A complex coupling multiplies the `n`-th ordered coefficient by `zⁿ`. -/
theorem dysonOrderedTerm_smul (A : ℝ → B) (z : ℂ) (n : ℕ) (s : ℝ) :
    dysonOrderedTerm (fun u => z • A u) n s = z ^ n • dysonOrderedTerm A n s := by
  induction n generalizing s with
  | zero => simp [dysonOrderedTerm]
  | succ n ih =>
    change (∫ u in 0..s, (z • A u) * dysonOrderedTerm (fun u => z • A u) n u) =
      z ^ (n + 1) • ∫ u in 0..s, A u * dysonOrderedTerm A n u
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext u
    rw [ih, smul_mul_smul_comm, pow_succ']

omit [CompleteSpace B] in
private theorem dysonCouplingIncrement_radius_eq_top' (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) :
    (dysonCouplingIncrement A t).radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial ((r : ℝ) * magnusIntegratedNorm A t))
  rw [dysonCouplingIncrement, ContinuousMultilinearMap.norm_mkPiRing]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, mul_pow]
    calc
      _ ≤ (magnusIntegratedNorm A t ^ n / (n ! : ℝ)) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (dysonOrderedTerm_norm_le_integrated A hA n t ht)
          (by positivity)
      _ = _ := by ring

omit [CompleteSpace B] [NormOneClass B] in
private theorem dysonCouplingIncrement_apply (A : ℝ → B) (t : ℝ) (z : ℂ) (n : ℕ) :
    dysonCouplingIncrement A t n (fun _ => z) =
      z ^ n • dysonOrderedTerm A n t - (if n = 0 then 1 else 0) := by
  by_cases hn : n = 0
  · subst hn; simp [dysonCouplingIncrement, dysonOrderedTerm]
  · simp [dysonCouplingIncrement, ContinuousMultilinearMap.mkPiRing_apply, hn]

/-- The coupled propagator is one plus the sum of the coupling increment. -/
theorem dysonEvolution_smul_eq (A : ℝ → B) (hA : Continuous A) (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    dysonEvolution (fun u => z • A u) t = 1 + (dysonCouplingIncrement A t).sum z := by
  have hS : Summable (fun n => z ^ n • dysonOrderedTerm A n t) := by
    refine Summable.of_norm_bounded
      (Real.summable_pow_div_factorial (‖z‖ * magnusIntegratedNorm A t)) (fun n => ?_)
    rw [norm_smul, norm_pow, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dysonOrderedTerm_norm_le_integrated A hA n t ht)
      (by positivity)
  have hI := hasSum_ite_eq (0 : ℕ) (1 : B)
  calc dysonEvolution (fun u => z • A u) t = ∑' n, z ^ n • dysonOrderedTerm A n t :=
        tsum_congr fun n => dysonOrderedTerm_smul A z n t
    _ = 1 + ∑' n, (z ^ n • dysonOrderedTerm A n t - (if n = 0 then (1 : B) else 0)) := by
        rw [hS.tsum_sub hI.summable, hI.tsum_eq, add_sub_cancel]
    _ = _ := by
        rw [FormalMultilinearSeries.sum]
        exact congrArg _ (tsum_congr fun n => (dysonCouplingIncrement_apply A t z n).symm)

end Coupling

section Logarithm

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]

private theorem integral_unitInterval_neg_pow (k : ℕ) :
    (∫ s : I, (-((s : ℝ) : ℂ)) ^ k) = ((-1 : ℂ) ^ k / (k + 1 : ℂ)) := by
  have hPt : (fun s : I => (-((s : ℝ) : ℂ)) ^ k) =
      fun s : I => ((((-1 : ℝ) ^ k * (s : ℝ) ^ k : ℝ)) : ℂ) := by
    funext s; push_cast; rw [neg_pow]
  rw [hPt, integral_complex_ofReal,
    MeasureTheory.integral_subtype (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (fun x : ℝ => (-1 : ℝ) ^ k * x ^ k),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp [div_eq_mul_inv]

/-- Near the identity the resolvent integral is the logarithm series. -/
theorem magnusResolventIntegral_one_add (X : B) (hX : ‖X‖ < 1) :
    magnusResolventIntegral (1 + X) = NormedSpace.log (1 + X) := by
  have hsX (s : I) : ‖-(((s : ℝ) : ℂ) • X)‖ < 1 := by
    rw [norm_neg, norm_smul]
    have h1 : ‖((s : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]; exact s.2.2
    calc _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  have hUnit (s : I) : IsUnit (1 + ((s : ℝ) : ℂ) • ((1 + X) - 1)) := by
    rw [add_sub_cancel_left, ← sub_neg_eq_add]
    exact (Units.oneSub _ (hsX s)).isUnit
  rw [magnusResolventIntegral_eq _ hUnit]
  simp only [add_sub_cancel_left]
  let F : ℕ → I → B := fun k s => (-((s : ℝ) : ℂ)) ^ k • X ^ (k + 1)
  have hPoint (s : I) : HasSum (fun k => F k s) (Ring.inverse (1 + ((s : ℝ) : ℂ) • X) * X) := by
    have hInv : Ring.inverse (1 + ((s : ℝ) : ℂ) • X) = ∑' k, (-(((s : ℝ) : ℂ) • X)) ^ k := by
      rw [← sub_neg_eq_add]
      exact NormedRing.inverse_one_sub _ (hsX s)
    rw [hInv]
    have hG := (summable_geometric_of_norm_lt_one (hsX s)).hasSum.mul_right X
    convert hG using 1
    funext k
    simp only [F]
    rw [← neg_smul, smul_pow, smul_mul_assoc, ← pow_succ]
  have hInt (k : ℕ) : Integrable (F k) := by
    have hc : Continuous (F k) := by fun_prop
    exact (integrable_const (‖X‖ ^ (k + 1))).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
        simp only [F, norm_smul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg s.2.1]
        calc _ ≤ 1 * ‖X‖ ^ (k + 1) := mul_le_mul (pow_le_one₀ s.2.1 s.2.2)
                (norm_pow_le _ _) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _)
  have hNormInt (k : ℕ) : ∫ s : I, ‖F k s‖ ≤ ‖X‖ ^ (k + 1) := by
    calc _ ≤ ∫ _s : I, ‖X‖ ^ (k + 1) := by
          refine integral_mono (hInt k).norm (integrable_const _) fun s => ?_
          simp only [F, norm_smul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg s.2.1]
          calc _ ≤ 1 * ‖X‖ ^ (k + 1) := mul_le_mul (pow_le_one₀ s.2.1 s.2.2)
                  (norm_pow_le _ _) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = _ := by simp
  have hSumInt : Summable fun k => ∫ s : I, ‖F k s‖ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hNormInt
      ((summable_geometric_of_lt_one (norm_nonneg X) hX).mul_left ‖X‖ |>.congr
        fun k => by rw [pow_succ, mul_comm])
  have hHas := hasSum_integral_of_summable_integral_norm hInt hSumInt
  have hTsum : (fun s : I => ∑' k, F k s) =
      fun s : I => Ring.inverse (1 + ((s : ℝ) : ℂ) • X) * X :=
    funext fun s => (hPoint s).tsum_eq
  rw [hTsum] at hHas
  have hTerm (k : ℕ) : ∫ s : I, F k s = ((-1 : ℂ) ^ k / (k + 1 : ℂ)) • X ^ (k + 1) := by
    simp only [F]
    rw [integral_smul_const, integral_unitInterval_neg_pow]
  simp only [hTerm] at hHas
  have hL : HasSum (fun n : ℕ => ((-1 : ℂ) ^ (n + 1) / n) • X ^ n)
      (∫ s : I, Ring.inverse (1 + ((s : ℝ) : ℂ) • X) * X) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, zero_smul, sub_zero]
    convert hHas using 1
    funext k
    push_cast
    congr 1
    ring
  rw [NormedSpace.log_eq_tsum ℂ]
  beta_reduce
  rw [add_sub_cancel_left]
  exact hL.tsum_eq.symm

omit [NormOneClass B] in
private theorem hasDerivAt_exp_of_commute (M : ℝ → B) (M' : B) (s : ℝ)
    (hM : HasDerivAt M M' s) (hC : ∀ u, Commute (M s) (M u)) :
    HasDerivAt (fun u => NormedSpace.exp (M u)) (NormedSpace.exp (M s) * M') s := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hEq : (fun u => NormedSpace.exp (M u)) =
      fun u => NormedSpace.exp (M s) * NormedSpace.exp (M u - M s) := by
    funext u
    rw [← NormedSpace.exp_add_of_commute ((hC u).sub_right (Commute.refl _)), add_sub_cancel]
  have hInner : HasDerivAt (fun u => M u - M s) M' s := hM.sub_const (M s)
  have hExp : HasDerivAt (fun u => NormedSpace.exp (M u - M s)) M' s := by
    have h := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).comp_hasDerivAt_of_eq s hInner
      (sub_self _).symm
    exact h
  rw [hEq]
  simpa using hExp.const_mul (NormedSpace.exp (M s))

/-- `exp ∘ log = id` near the identity: for `‖X‖ < 1`, `exp (log (1 + X)) = 1 + X`. -/
theorem exp_log_one_add (X : B) (hX : ‖X‖ < 1) :
    NormedSpace.exp (NormedSpace.log (1 + X)) = 1 + X := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let c : ℕ → ℂ := fun n => (-1) ^ (n + 1) / n
  let a : ℕ → B := fun n => c n • X ^ n
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [c, hn]
    · simp only [c, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by positivity)
  let ρ : ℝ := 2 / (1 + ‖X‖)
  have hρ1 : 1 < ρ := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  let q : ℝ := ρ * ‖X‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    change 2 / (1 + ‖X‖) * ‖X‖ < 1
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  let L : ℝ → B := fun s => ∑' n, s ^ n • a n
  let R : ℝ → B := fun s => Ring.inverse (1 + s • X) * X
  have haComm (n m : ℕ) : Commute (a n) (a m) :=
    ((Commute.pow_pow_self X n m).smul_left _).smul_right _
  have hLComm (s u : ℝ) : Commute (L s) (L u) :=
    Commute.tsum_left _ fun n => Commute.tsum_right _ fun m =>
      ((haComm n m).smul_left _).smul_right _
  have hsX {s : ℝ} (hs : s ∈ Ioo (-ρ) ρ) : ‖-(s • X)‖ ≤ q := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_lt.mpr hs).le (norm_nonneg _)
  -- termwise derivative of `L`
  let d : ℕ → ℝ → B := fun n s => ((n : ℝ) * s ^ (n - 1)) • a n
  have hdEq (m : ℕ) (s : ℝ) : d (m + 1) s = (-s) ^ m • X ^ (m + 1) := by
    simp only [d, a, c, Nat.add_sub_cancel]
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
    ring
  let w : ℕ → ℝ
    | 0 => 0
    | m + 1 => ‖X‖ * q ^ m
  have hw : Summable w := by
    apply (summable_nat_add_iff 1).mp
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left ‖X‖
  have hdb (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : ‖d n s‖ ≤ w n := by
    cases n with
    | zero => simp [d, a, c, w]
    | succ m =>
      rw [hdEq]
      change ‖(-s) ^ m • X ^ (m + 1)‖ ≤ ‖X‖ * q ^ m
      rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_neg]
      have h1 : |s| ^ m ≤ ρ ^ m := pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hs).le m
      calc |s| ^ m * ‖X ^ (m + 1)‖ ≤ ρ ^ m * ‖X‖ ^ (m + 1) :=
            mul_le_mul h1 (norm_pow_le _ _) (norm_nonneg _) (by positivity)
        _ = ‖X‖ * q ^ m := by simp only [q, mul_pow]; ring
  have hgd (n : ℕ) (s : ℝ) (_ : s ∈ Ioo (-ρ) ρ) :
      HasDerivAt (fun u : ℝ => u ^ n • a n) (d n s) s :=
    (hasDerivAt_pow n s).smul_const (a n)
  have hgSum (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : Summable (fun n => s ^ n • a n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0 hq1) (fun n => ?_)
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have h1 : |s| ^ n ≤ ρ ^ n := pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hs).le n
    calc |s| ^ n * ‖a n‖ ≤ ρ ^ n * ‖X‖ ^ n := by
          refine mul_le_mul h1 ?_ (norm_nonneg _) (by positivity)
          calc ‖a n‖ ≤ ‖c n‖ * ‖X ^ n‖ := norm_smul_le _ _
            _ ≤ 1 * ‖X‖ ^ n := mul_le_mul (hc n) (norm_pow_le _ _) (norm_nonneg _) zero_le_one
            _ = ‖X‖ ^ n := one_mul _
      _ = q ^ n := by simp only [q, mul_pow]
  have hRsum (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : (∑' n, d n s) = R s := by
    have hsX1 : ‖-(s • X)‖ < 1 := (hsX hs).trans_lt hq1
    have hInv : Ring.inverse (1 + s • X) = ∑' k, (-(s • X)) ^ k := by
      rw [← sub_neg_eq_add]
      exact NormedRing.inverse_one_sub _ hsX1
    have hG := (summable_geometric_of_norm_lt_one hsX1).hasSum.mul_right X
    have hdSum : Summable (fun n => d n s) := Summable.of_norm_bounded hw (fun n => hdb n s hs)
    rw [hdSum.tsum_eq_zero_add]
    simp only [R, hInv]
    rw [← hG.tsum_eq]
    simp only [d, Nat.cast_zero, zero_mul, zero_smul, zero_add]
    refine tsum_congr fun m => ?_
    have := hdEq m s
    simp only [d] at this
    rw [this, ← neg_smul, smul_pow, smul_mul_assoc, ← pow_succ]
  have hL (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : HasDerivAt L (R s) s := by
    rw [← hRsum s hs]
    exact hasDerivAt_tsum_of_isPreconnected hw isOpen_Ioo isPreconnected_Ioo hgd hdb hs
      (hgSum s hs) hs
  -- `H s = exp (-L s) * (1 + s • X)` has zero derivative
  let H : ℝ → B := fun s => NormedSpace.exp (-L s) * (1 + s • X)
  have hUnit (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : IsUnit (1 + s • X) := by
    rw [← sub_neg_eq_add]
    exact (Units.oneSub _ ((hsX hs).trans_lt hq1)).isUnit
  have hXcomm (s : ℝ) : Commute X (1 + s • X) :=
    (Commute.one_right X).add_right ((Commute.refl X).smul_right s)
  have hH (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : HasDerivAt H 0 s := by
    have hE := hasDerivAt_exp_of_commute (fun u => -L u) (-R s) s (hL s hs).neg
      (fun u => ((hLComm s u).neg_left).neg_right)
    have hLin : HasDerivAt (fun u : ℝ => 1 + u • X) ((1 : ℝ) • X) s :=
      ((hasDerivAt_id s).smul_const X).const_add 1
    have hM := hE.mul hLin
    convert hM using 1
    rw [one_smul, mul_assoc, ← mul_add]
    have hRX : R s * (1 + s • X) = X := by
      simp only [R]
      rw [mul_assoc, (hXcomm s).eq, ← mul_assoc, Ring.inverse_mul_cancel _ (hUnit s hs), one_mul]
    rw [neg_mul, hRX, neg_add_cancel, mul_zero]
  have hConst := constant_of_has_deriv_right_zero (f := H) (a := 0) (b := 1)
    (fun s hs => (hH s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
    (fun s hs => (hH s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivWithinAt)
    1 ⟨zero_le_one, le_rfl⟩
  have hL0 : L 0 = 0 := by
    simp only [L]
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp [a, c]
  have hL1 : L 1 = NormedSpace.log (1 + X) := by
    simp only [L, one_pow, one_smul, a, c]
    rw [NormedSpace.log_eq_tsum ℂ]
    simp
  have hH1 : NormedSpace.exp (-L 1) * (1 + X) = 1 := by
    have := hConst
    simp only [H, hL0, neg_zero, NormedSpace.exp_zero, zero_smul, add_zero, mul_one,
      one_smul] at this
    exact this
  have hInvExp : NormedSpace.exp (L 1) * NormedSpace.exp (-L 1) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  rw [← hL1]
  calc NormedSpace.exp (L 1) = NormedSpace.exp (L 1) * (NormedSpace.exp (-L 1) * (1 + X)) := by
        rw [hH1, mul_one]
    _ = 1 + X := by rw [← mul_assoc, hInvExp, one_mul]

end Logarithm

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Complex coupling preserves the negative-ray exclusion up to the factor `‖z‖` in the
integrated operator norm (applied on the underlying real Hilbert space).
Author: GPT-6.2 Sol medium (verbatim from the former `MagnusCouplingResolvent.lean`). -/
theorem magnus_coupling_spectrum_avoids_nonpositive (A P : ℝ → E →L[ℂ] E)
    (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi)
    (r : ℝ) (hr : r ≤ 0) :
    (r : ℂ) ∉ spectrum ℂ (P T) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hAr : ContinuousOn (fun t => restrict (z • A t)) (Icc 0 T) :=
    restrict.continuous.comp_continuousOn (hA.const_smul z)
  have hPr (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u => restrict (P u))
        ((restrict (z • A t)).comp (restrict (P t))) t :=
    restrict.hasFDerivAt.comp_hasDerivAt t (hP t ht)
  have hIdr : restrict (P 0) = ContinuousLinearMap.id ℝ E := by
    rw [hId]
    ext x
    rfl
  have hπr : (∫ t in 0..T, ‖restrict (z • A t)‖) < Real.pi := by
    simpa only [restrict, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
      norm_smul, intervalIntegral.integral_const_mul] using hπ
  intro hSpec
  rw [ContinuousLinearMap.spectrum_eq] at hSpec
  obtain ⟨x, hx⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hSpec).exists_hasEigenvector
  have hEigen : P T x = r • x := hx.apply_eq_smul
  exact magnus_linear_evolution_no_nonpositive_eigenvalue
    (fun t => restrict (z • A t)) (fun t => restrict (P t))
    T hT hAr hPr hIdr hπr x hx.2 r hr hEigen

omit [FiniteDimensional ℂ E] in
/-- An operator with spectrum off the nonpositive real axis has an invertible
identity-to-operator segment, including its two endpoints.
Author: GPT-6.2 Sol medium (verbatim from the former `MagnusCouplingResolvent.lean`). -/
theorem magnus_resolvent_segment_isUnit (U : E →L[ℂ] E)
    (hSpectrum : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ U)
    (s : ℝ) (hs : s ∈ Icc 0 1) :
    IsUnit (1 + (s : ℂ) • (U - 1)) := by
  rcases eq_or_lt_of_le hs.1 with hZero | hPos
  · simp [← hZero]
  · let r : ℝ := (s - 1) / s
    have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) hs.1
    have hUnit : IsUnit (U - (r : ℂ) • 1) := by
      have h := (spectrum.notMem_iff.mp (hSpectrum r hr)).neg
      simpa only [neg_sub, Algebra.algebraMap_eq_smul_one] using h
    let sUnit : ℂˣ := Units.mk0 (s : ℂ) (Complex.ofReal_ne_zero.mpr hPos.ne')
    have hScaled : IsUnit ((s : ℂ) • (U - (r : ℂ) • 1)) :=
      hUnit.smul sUnit
    have hScalar : (s : ℂ) * (r : ℂ) = (s : ℂ) - 1 := by
      have hReal : s * r = s - 1 := by
        dsimp [r]
        field_simp
      exact_mod_cast hReal
    convert hScaled using 1
    rw [smul_sub, smul_sub, smul_smul, hScalar, sub_smul, one_smul]
    abel

variable [Nontrivial E]

/-- Below the π bound the coupled propagator has an invertible identity segment. -/
theorem magnus_coupled_segment_isUnit (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) (s : I) :
    IsUnit (1 + ((s : ℝ) : ℂ) • (dysonEvolution (fun u => z • A u) t - 1)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hzA : Continuous (fun u => z • A u) := hA.const_smul z
  refine magnus_resolvent_segment_isUnit _ (fun r hr => ?_) s s.2
  exact magnus_coupling_spectrum_avoids_nonpositive A (dysonEvolution (fun u => z • A u)) z t ht
    hA.continuousOn (fun u _ => dysonEvolution_hasDerivAt_all _ hzA u) (dysonEvolution_zero _)
    hz r hr

/-- **Magnus convergence below π.** For a continuous generator on a finite-dimensional
complex Hilbert space, on every disk of couplings with `r · ∫₀ᵗ ‖A‖ < π` the Magnus series
is the convergent Taylor expansion of the resolvent-integral logarithm of the propagator. -/
theorem hasFPowerSeriesOnBall_magnusCouplingSeries_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0) (hrPos : 0 < r)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.pi) :
    HasFPowerSeriesOnBall
      (fun z : ℂ => magnusResolventIntegral (dysonEvolution (fun u => z • A u) t))
      (magnusCouplingSeries A t) 0 r := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let p := dysonCouplingIncrement A t
  let L : ℂ → E →L[ℂ] E := fun z => magnusResolventIntegral (dysonEvolution (fun u => z • A u) t)
  have hMt : 0 ≤ magnusIntegratedNorm A t :=
    intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  have hpR : p.radius = ∞ := dysonCouplingIncrement_radius_eq_top' A hA t ht
  have hpBall : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (by rw [hpR]; exact ENNReal.zero_lt_top)
  have hpAn (z : ℂ) : AnalyticAt ℂ p.sum z :=
    hpBall.analyticAt_of_mem (by rw [hpR]; exact Metric.mem_eball.mpr (edist_lt_top _ _))
  have hLeq : L = fun z => magnusResolventIntegral (1 + p.sum z) := by
    funext z
    simp only [L, dysonEvolution_smul_eq A hA t ht z, p]
  have hAnal (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) : AnalyticAt ℂ L z := by
    have hU := magnus_coupled_segment_isUnit A hA t ht z hz
    rw [dysonEvolution_smul_eq A hA t ht z] at hU
    rw [hLeq]
    have hIn : AnalyticAt ℂ (fun w : ℂ => 1 + p.sum w) z := analyticAt_const.add (hpAn z)
    have hComp := AnalyticAt.comp (g := magnusResolventIntegral) (f := fun w : ℂ => 1 + p.sum w)
      (x := z) (analyticAt_magnusResolventIntegral (1 + p.sum z) hU) hIn
    exact hComp
  have hDiff : DifferentiableOn ℂ L (Metric.closedBall 0 r) := fun z hz => by
    have hzr : ‖z‖ ≤ r := by simpa using hz
    exact (hAnal z ((mul_le_mul_of_nonneg_right hzr hMt).trans_lt hr)).differentiableAt
      |>.differentiableWithinAt
  have hCauchy := hDiff.hasFPowerSeriesOnBall hrPos
  have hp0 : p.sum 0 = 0 := by
    rw [FormalMultilinearSeries.sum]
    refine (tsum_congr (g := fun _ => (0 : E →L[ℂ] E)) fun n => ?_).trans tsum_zero
    by_cases hn : n = 0 <;>
      simp [p, dysonCouplingIncrement, ContinuousMultilinearMap.mkPiRing_apply, hn]
  have hSmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖p.sum z‖ < 1 := by
    have hc := (hpAn 0).continuousAt
    rw [ContinuousAt, hp0] at hc
    filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 one_pos)] with z hz
    simpa using hz
  have hLoc : HasFPowerSeriesAt L (magnusCouplingSeries A t) 0 := by
    refine (hasFPowerSeriesAt_magnusCouplingSeries A hA t ht).congr ?_
    filter_upwards [hSmall] with z hz
    rw [hLeq]
    exact (magnusResolventIntegral_one_add _ hz).symm
  rw [hLoc.eq_formalMultilinearSeries hCauchy.hasFPowerSeriesAt]
  exact hCauchy

/-- The Magnus series has radius at least every `r` with `r · ∫₀ᵗ ‖A‖ < π`. -/
theorem magnusCouplingSeries_radius_ge_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.pi) :
    (r : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius := by
  rcases eq_zero_or_pos r with hr0 | hrPos
  · subst hr0; simp
  · exact (hasFPowerSeriesOnBall_magnusCouplingSeries_pi A hA t ht r hrPos hr).r_le

/-- The Magnus series converges absolutely whenever `‖z‖ · ∫₀ᵗ ‖A‖ < π`; at `z = 1`,
whenever `∫₀ᵗ ‖A‖ < π`. -/
theorem summable_norm_magnusCouplingSeries_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ)
    (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) :
    Summable fun n => ‖magnusCouplingSeries A t n (fun _ => z)‖ := by
  have hC : Continuous (fun a : ℝ => a * magnusIntegratedNorm A t) :=
    continuous_id.mul continuous_const
  have hOpen := (isOpen_Iio (a := Real.pi)).preimage hC
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen ‖z‖ hz
  let r := ‖z‖ + ε / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hMem : r ∈ Metric.ball ‖z‖ ε := by
    change |r - ‖z‖| < ε
    rw [abs_of_pos (sub_pos.mpr hzr)]
    dsimp only [r]
    linarith
  have hr : r * magnusIntegratedNorm A t < Real.pi := hBall hMem
  let R : ℝ≥0 := ⟨r, (norm_nonneg z).trans hzr.le⟩
  have hR := magnusCouplingSeries_radius_ge_pi A hA t ht R hr
  apply (magnusCouplingSeries A t).summable_norm_apply
  rw [mem_eball_zero_iff]
  exact (ENNReal.coe_lt_coe.mpr hzr).trans_le hR

/-- On the π disk the exponential of the resolvent-integral logarithm recovers the propagator. -/
theorem exp_magnusResolventIntegral_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) :
    NormedSpace.exp (magnusResolventIntegral (dysonEvolution (fun u => z • A u) t)) =
      dysonEvolution (fun u => z • A u) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let p := dysonCouplingIncrement A t
  have hMt : 0 ≤ magnusIntegratedNorm A t :=
    intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  -- a disk of radius `r > ‖z‖` still inside the π bound
  have hC : Continuous (fun a : ℝ => a * magnusIntegratedNorm A t) :=
    continuous_id.mul continuous_const
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp ((isOpen_Iio (a := Real.pi)).preimage hC) ‖z‖ hz
  let r : ℝ := ‖z‖ + ε / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr : r * magnusIntegratedNorm A t < Real.pi := hBall (by
    change |r - ‖z‖| < ε
    rw [abs_of_pos (sub_pos.mpr hzr)]; dsimp only [r]; linarith)
  have hIn {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) : ‖w‖ * magnusIntegratedNorm A t < Real.pi :=
    (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le hMt).trans_lt hr
  let L : ℂ → E →L[ℂ] E := fun w => magnusResolventIntegral (dysonEvolution (fun u => w • A u) t)
  let U : ℂ → E →L[ℂ] E := fun w => dysonEvolution (fun u => w • A u) t
  have hpR : p.radius = ∞ := dysonCouplingIncrement_radius_eq_top' A hA t ht
  have hpBall : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (by rw [hpR]; exact ENNReal.zero_lt_top)
  have hpAn (w : ℂ) : AnalyticAt ℂ p.sum w :=
    hpBall.analyticAt_of_mem (by rw [hpR]; exact Metric.mem_eball.mpr (edist_lt_top _ _))
  have hUeq : U = fun w => 1 + p.sum w := funext fun w => dysonEvolution_smul_eq A hA t ht w
  have hUAn (w : ℂ) : AnalyticAt ℂ U w := by
    rw [hUeq]; exact analyticAt_const.add (hpAn w)
  have hLAn (w : ℂ) (hw : ‖w‖ * magnusIntegratedNorm A t < Real.pi) : AnalyticAt ℂ L w := by
    have hU := magnus_coupled_segment_isUnit A hA t ht w hw
    have hComp := AnalyticAt.comp (g := magnusResolventIntegral) (f := U) (x := w)
      (analyticAt_magnusResolventIntegral (U w) hU) (hUAn w)
    exact hComp
  have hExpL : AnalyticOnNhd ℂ (fun w => NormedSpace.exp (L w)) (Metric.ball 0 r) := fun w hw => by
    have hComp := AnalyticAt.comp (g := NormedSpace.exp) (f := L) (x := w)
      (NormedSpace.exp_analytic (𝕂 := ℂ) (L w)) (hLAn w (hIn hw))
    exact hComp
  have hUOn : AnalyticOnNhd ℂ U (Metric.ball 0 r) := fun w _ => hUAn w
  have hp0 : p.sum 0 = 0 := by
    rw [FormalMultilinearSeries.sum]
    refine (tsum_congr (g := fun _ => (0 : E →L[ℂ] E)) fun n => ?_).trans tsum_zero
    by_cases hn : n = 0 <;>
      simp [p, dysonCouplingIncrement, ContinuousMultilinearMap.mkPiRing_apply, hn]
  have hSmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖p.sum w‖ < 1 := by
    have hc := (hpAn 0).continuousAt
    rw [ContinuousAt, hp0] at hc
    filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 one_pos)] with w hw
    simpa using hw
  have hNear : (fun w => NormedSpace.exp (L w)) =ᶠ[𝓝 0] U := by
    filter_upwards [hSmall] with w hw
    change NormedSpace.exp (magnusResolventIntegral (U w)) = U w
    rw [hUeq]
    beta_reduce
    rw [magnusResolventIntegral_one_add _ hw, exp_log_one_add _ hw]
  have hr0 : (0 : ℝ) < r := (norm_nonneg z).trans_lt hzr
  have hEqOn := hExpL.eqOn_of_preconnected_of_eventuallyEq hUOn
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr0) hNear
  exact hEqOn (mem_ball_zero_iff.mpr hzr)

/-- **Magnus–Moan–Niesen, exponential form.** When `‖z‖ · ∫₀ᵗ ‖A‖ < π`, the exponential of the
sum of the Magnus series equals the propagator `U_z(t)` of `U' = z A U`, `U(0) = 1`. At `z = 1`:
`exp Ω(t) = Y(t)` whenever `∫₀ᵗ ‖A‖ < π`. -/
theorem exp_tsum_magnusCouplingSeries_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) :
    NormedSpace.exp (∑' n, magnusCouplingSeries A t n (fun _ => z)) =
      dysonEvolution (fun u => z • A u) t := by
  have hC : Continuous (fun a : ℝ => a * magnusIntegratedNorm A t) :=
    continuous_id.mul continuous_const
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp ((isOpen_Iio (a := Real.pi)).preimage hC) ‖z‖ hz
  let r : ℝ := ‖z‖ + ε / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr : r * magnusIntegratedNorm A t < Real.pi := hBall (by
    change |r - ‖z‖| < ε
    rw [abs_of_pos (sub_pos.mpr hzr)]; dsimp only [r]; linarith)
  let R : ℝ≥0 := ⟨r, (norm_nonneg z).trans hzr.le⟩
  have hRpos : 0 < R := by
    change (0 : ℝ) < r; exact (norm_nonneg z).trans_lt hzr
  have hB := hasFPowerSeriesOnBall_magnusCouplingSeries_pi A hA t ht R hRpos hr
  have hzmem : z ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, mem_ball_zero_iff]; exact hzr
  have hSum := hB.hasSum hzmem
  rw [zero_add] at hSum
  rw [hSum.tsum_eq]
  exact exp_magnusResolventIntegral_pi A hA t ht z hz

end Operator

end Coelestis.QuantumDynamics
