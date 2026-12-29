import Coelestis.Nonequilibrium.MarkovJumpCurrentParabola
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PerronFrobenius

/-!
# NE-16 · Parabolic bound for the limiting current convex dual

For an irreducible generator the scaled log MGF of the current converges. The Perron
eigenline of the positive tilted semigroup at time one is invariant under the tilted
generator. Comparison with its positive eigenvector yields the limit for every initial
probability law. For a positive stationary law, reciprocal support and nonzero mean current,
the finite-time parabola passes to this limit and bounds its convex dual. Identification
with the empirical-current large-deviation rate function requires a probabilistic theorem.

Catalogue id: NE-16. See [Gingrich et al. (2016)](https://arxiv.org/html/1512.02212), Eq. (4).
-/

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open Filter

namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise limits of the scaled log MGF retain the stationary current parabola. -/
theorem markov_jump_current_scaled_limit_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hσ : 0 < markovEntropyRate Q π)
    (limit : ℝ)
    (hLimit : Tendsto
      (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
      atTop (𝓝 limit)) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    θ * j + θ ^ 2 * j ^ 2 / markovEntropyRate Q π ≤ limit := by
  dsimp only
  refine ge_of_tendsto hLimit ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [le_div_iff₀ hT, mul_comm]
  exact markov_jump_current_log_mgf_parabola Q π d Λ T θ hOff hRow hRev
    hPos hNorm hStat hAnti hΛ hT.le hσ

/-- For a genuine pointwise scaled log MGF limit, its convex dual obeys the entropy parabola. -/
theorem markov_jump_current_asymptotic_convex_dual_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ a : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hσ : 0 < markovEntropyRate Q π)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) (cgf : ℝ → ℝ)
    (hLimit : ∀ θ : ℝ, Tendsto
      (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
      atTop (𝓝 (cgf θ))) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    sSup (Set.range fun θ : ℝ => θ * a - cgf θ) ≤
      markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2) := by
  dsimp only
  let j := ∑ x, ∑ y, π x * Q x y * d x y
  let σ := markovEntropyRate Q π
  have hσ' : 0 < σ := hσ
  have hj' : j ≠ 0 := hj
  have hCoeff : 0 < 4 * j ^ 2 := by positivity
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  have hLower := markov_jump_current_scaled_limit_parabola Q π d Λ θ hOff hRow hRev
    hPos hNorm hStat hAnti hΛ hσ (cgf θ) (hLimit θ)
  have hQuadratic :
      θ * (a - j) - θ ^ 2 * j ^ 2 / σ ≤ σ * (a - j) ^ 2 / (4 * j ^ 2) := by
    apply (le_div_iff₀ hCoeff).mpr
    refine le_of_mul_le_mul_right ?_ hσ'
    have hCancel : (θ ^ 2 * j ^ 2 / σ) * σ = θ ^ 2 * j ^ 2 :=
      div_mul_cancel₀ _ hσ'.ne'
    have hSq := sq_nonneg (2 * θ * j ^ 2 - σ * (a - j))
    linear_combination hSq - (4 * j ^ 2) * hCancel
  change θ * j + θ ^ 2 * j ^ 2 / σ ≤ cgf θ at hLower
  refine le_trans ?_ hQuadratic
  linarith

private lemma matrix_semigroup_nonneg_and_pos_of_reaches
    (L : Matrix V V ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ L x y)
    (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    0 ≤ markovSemigroup L t x y ∧
      (0 < t → Relation.ReflTransGen (fun a b => 0 < L a b) x y →
        0 < markovSemigroup L t x y) := by
  let R := 1 + ∑ x, |L x x|
  have hR : 0 < R := by dsimp [R]; positivity
  let P := uniformizedKernel L R
  have hP (a b : V) : P a b = (if a = b then 1 else 0) + L a b / R := by
    simp [P, uniformizedKernel, Matrix.one_apply, div_eq_inv_mul]
  have hPdiag (a : V) : 0 < P a a := by
    rw [hP, if_pos rfl, show 1 + L a a / R = (R + L a a) / R by
      rw [add_div, div_self hR.ne']]
    have hD : |L a a| ≤ ∑ b, |L b b| :=
      Finset.single_le_sum (f := fun b => |L b b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    exact div_pos (by dsimp [R]; linarith [neg_abs_le (L a a)]) hR
  have hPN (a b : V) : 0 ≤ P a b := by
    by_cases hab : a = b
    · subst b
      exact (hPdiag a).le
    · rw [hP, if_neg hab, zero_add]
      exact div_nonneg (hOff a b hab) hR.le
  have hTerm (n : ℕ) :
      0 ≤ (ProbabilityTheory.poissonMeasure (Real.toNNReal (R * t))).real {n} *
        (P ^ n) x y := by
    apply mul_nonneg _ (Matrix.pow_apply_nonneg hPN n x y)
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
    positivity
  have hSum := uniformized_semigroup_hasSum L R t hR ht x y
  change HasSum (fun n =>
    (ProbabilityTheory.poissonMeasure (Real.toNNReal (R * t))).real {n} *
      (P ^ n) x y) _ at hSum
  rw [← hSum.tsum_eq]
  refine ⟨tsum_nonneg hTerm, ?_⟩
  intro ht' hReach
  have hPow : ∃ n : ℕ, 0 < (P ^ n) x y := by
    clear hTerm hSum
    induction hReach with
    | refl => exact ⟨0, by simp⟩
    | @tail a b hWalk hEdge ih =>
      obtain ⟨n, hn⟩ := ih
      have hStep : 0 < P a b := by
        by_cases hab : a = b
        · subst b
          exact hPdiag a
        · rw [hP, if_neg hab, zero_add]
          exact div_pos hEdge hR
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun k _ => mul_nonneg
        (Matrix.pow_apply_nonneg hPN n x k) (hPN k b))
        ⟨a, Finset.mem_univ _, mul_pos hn hStep⟩
  obtain ⟨n, hn⟩ := hPow
  refine lt_of_lt_of_le ?_ (hSum.summable.le_tsum n (fun k _ => hTerm k))
  refine mul_pos ?_ hn
  exact ProbabilityTheory.poissonMeasure_real_singleton_pos n
    (Real.toNNReal_pos.mpr (mul_pos hR ht'))

private lemma matrix_semigroup_eigenvector
    (L : Matrix V V ℝ) (eig : ℝ) (v : V → ℝ)
    (hv : L *ᵥ v = eig • v) (t : ℝ) :
    markovSemigroup L t *ᵥ v = Real.exp (t * eig) • v := by
  funext x
  let u (r : ℝ) := (markovSemigroup L r *ᵥ v) x
  have hu (r : ℝ) : HasDerivAt u (eig * u r) r := by
    have hD := HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ (Finset.univ : Finset V)) =>
      (markovSemigroup_hasDerivAt_forward L r x y).mul_const (v y)
    have hVal : ((markovSemigroup L r * L) *ᵥ v) x = eig * u r := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
      rfl
    rw [← hVal]
    simpa only [u, Matrix.mulVec, dotProduct] using hD
  have hExp (r : ℝ) :
      HasDerivAt (fun s => Real.exp (s * -eig)) (Real.exp (r * -eig) * -eig) r := by
    simpa only [id_eq, one_mul, mul_one] using ((hasDerivAt_id r).mul_const (-eig)).exp
  have hConst (r : ℝ) : HasDerivAt (fun s => Real.exp (s * -eig) * u s) 0 r := by
    convert (hExp r).mul (hu r) using 1 <;> ring
  have hValue := is_const_of_deriv_eq_zero (fun r => (hConst r).differentiableAt)
    (fun r => (hConst r).deriv) t 0
  have hZero : u 0 = v x := by simp [u, markovSemigroup_zero, Matrix.one_mulVec]
  simp only [zero_mul, Real.exp_zero, one_mul, hZero] at hValue
  rw [mul_neg, Real.exp_neg] at hValue
  change u t = Real.exp (t * eig) * v x
  exact (inv_mul_eq_iff_eq_mul₀ (Real.exp_pos _).ne').mp hValue

/-- The scaled log MGF converges to the tilted generator's eigenvalue with a positive right
eigenvector, for every initial probability law. -/
theorem markov_jump_current_scaled_log_mgf_tendsto
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hμ : ∀ x, 0 ≤ μ x) (hNorm : ∑ x, μ x = 1)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) :
    ∃ eig : ℝ, (∃ v : V → ℝ, (∀ x, 0 < v x) ∧
      tiltedGenerator Q d θ *ᵥ v = eig • v) ∧
      Tendsto (fun T =>
        Real.log (jumpCurrentExpect Q μ d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 eig) := by
  haveI : Nonempty V := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    letI : IsEmpty V := hn
    simpa using hNorm
  let L := tiltedGenerator Q d θ
  let S := markovSemigroup L 1
  have hOffL (x y : V) (hxy : x ≠ y) : 0 ≤ L x y :=
    mul_nonneg (hOff x y hxy) (Real.exp_pos _).le
  have hIrrL (x y : V) : Relation.ReflTransGen (fun a b => 0 < L a b) x y :=
    Relation.ReflTransGen.mono (fun _ _ h => mul_pos h (Real.exp_pos _)) x y (hIrr x y)
  have hS (x y : V) : 0 < S x y :=
    (matrix_semigroup_nonneg_and_pos_of_reaches L hOffL 1 zero_le_one x y).2
      zero_lt_one (hIrrL x y)
  obtain ⟨r, -, v, hv, hSv⟩ := Matrix.exists_pos_eigenvector_of_pos S hS
  have hComm : S * L = L * S :=
    Matrix.ext fun x y => (markovSemigroup_hasDerivAt_forward L 1 x y).unique
      (markovSemigroup_hasDerivAt_backward L 1 x y)
  have hSLv : S *ᵥ (L *ᵥ v) = r • (L *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hComm, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_smul]
  obtain ⟨eig, hLv⟩ := Matrix.eigenvector_eq_smul_of_pos S hS hv hSv hSLv
  refine ⟨eig, ⟨v, hv, hLv⟩, ?_⟩
  let C := 1 + ∑ x, v x
  let D := 1 + ∑ x, (v x)⁻¹
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun x _ => (hv x).le)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun x _ => (inv_pos.mpr (hv x)).le)
  have hCv (x : V) : v x / C ≤ 1 := by
    apply (div_le_iff₀ hC).mpr
    have h := Finset.single_le_sum (f := v) (fun x _ => (hv x).le) (Finset.mem_univ x)
    dsimp [C]
    linarith
  have hDv (x : V) : 1 ≤ D * v x := by
    have h := Finset.single_le_sum (f := fun x => (v x)⁻¹)
      (fun x _ => (inv_pos.mpr (hv x)).le) (Finset.mem_univ x)
    have h' : 1 / v x ≤ D := by dsimp [D]; rw [one_div]; linarith
    exact (div_le_iff₀ (hv x)).mp h'
  let k := μ ⬝ᵥ v
  have hk : 0 < k := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < μ x := by
      by_contra! h
      have hz : ∀ x, μ x = 0 := fun x => le_antisymm (h x) (hμ x)
      simp [hz] at hNorm
    exact Finset.sum_pos' (fun x _ => mul_nonneg (hμ x) (hv x).le)
      ⟨x, Finset.mem_univ _, mul_pos hx (hv x)⟩
  let F (t : ℝ) := jumpCurrentExpect Q μ d Λ t (fun s => Real.exp (θ * s))
  have hBounds (t : ℝ) (ht : 0 ≤ t) :
      (k / C) * Real.exp (t * eig) ≤ F t ∧ F t ≤ (D * k) * Real.exp (t * eig) := by
    let A := markovSemigroup L t
    have hA (x y : V) : 0 ≤ A x y :=
      (matrix_semigroup_nonneg_and_pos_of_reaches L hOffL t ht x y).1
    have hMon (f g : V → ℝ) (hfg : ∀ x, f x ≤ g x) :
        μ ⬝ᵥ (A *ᵥ f) ≤ μ ⬝ᵥ (A *ᵥ g) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfg y) (hA x y)) (hμ x)
    have hAv : A *ᵥ v = Real.exp (t * eig) • v :=
      matrix_semigroup_eigenvector L eig v hLv t
    have hl := hMon (C⁻¹ • v) (fun _ => 1) fun x => by
      simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hCv x
    have hu := hMon (fun _ => 1) (D • v) hDv
    simp only [Matrix.mulVec_smul, hAv, dotProduct_smul, smul_eq_mul] at hl hu
    rw [show F t = μ ⬝ᵥ (A *ᵥ fun _ => 1) from jump_current_mgf Q μ d Λ t hAnti hΛ ht θ]
    change C⁻¹ * (Real.exp (t * eig) * k) ≤ _ at hl
    change _ ≤ D * (Real.exp (t * eig) * k) at hu
    constructor
    · convert hl using 1 <;> simp only [div_eq_inv_mul] <;> ring
    · convert hu using 1 <;> ring
  have hShift (b : ℝ) : Tendsto (fun t : ℝ => b / t + eig) atTop (𝓝 eig) := by
    have hDiv : Tendsto (fun t : ℝ => b / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_add] using hDiv.add (tendsto_const_nhds (x := eig))
  change Tendsto (fun t => Real.log (F t) / t) _ _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hShift _) (hShift _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hb := (hBounds t ht.le).1
    have hp : 0 < (k / C) * Real.exp (t * eig) := by positivity
    have hl := Real.log_le_log hp hb
    rw [Real.log_mul (div_pos hk hC).ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have he : (Real.log (k / C) + t * eig) / t = Real.log (k / C) / t + eig := by
      rw [add_div, mul_comm t, mul_div_cancel_right₀ _ ht.ne']
    rw [← he]
    exact div_le_div_of_nonneg_right hl ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hb := hBounds t ht.le
    have hp : 0 < (k / C) * Real.exp (t * eig) := by positivity
    have hu := Real.log_le_log (hp.trans_le hb.1) hb.2
    rw [Real.log_mul (mul_pos hD hk).ne' (Real.exp_pos _).ne', Real.log_exp] at hu
    have he : (Real.log (D * k) + t * eig) / t = Real.log (D * k) / t + eig := by
      rw [add_div, mul_comm t, mul_div_cancel_right₀ _ ht.ne']
    rw [← he]
    exact div_le_div_of_nonneg_right hu ht.le

/-- The actual pointwise scaled log MGF exists and its convex dual satisfies the stationary
current parabola at every current value. -/
theorem markov_jump_current_limiting_dual_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hσ : 0 < markovEntropyRate Q π)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    ∃ cgf : ℝ → ℝ,
      (∀ θ : ℝ, Tendsto
        (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 (cgf θ))) ∧
      ∀ a : ℝ, sSup (Set.range fun θ : ℝ => θ * a - cgf θ) ≤
        markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2) := by
  dsimp only
  have hExists (θ : ℝ) : ∃ eig : ℝ, Tendsto
      (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
      atTop (𝓝 eig) := by
    obtain ⟨eig, -, hTendsto⟩ := markov_jump_current_scaled_log_mgf_tendsto Q π d Λ θ
      hOff hIrr (fun x => (hPos x).le) hNorm hAnti hΛ
    exact ⟨eig, hTendsto⟩
  choose cgf hLimit using hExists
  refine ⟨cgf, hLimit, fun a => ?_⟩
  exact markov_jump_current_asymptotic_convex_dual_parabola Q π d Λ a
    hOff hRow hRev hPos hNorm hStat hAnti hΛ hσ hj cgf hLimit

end Coelestis.Nonequilibrium
