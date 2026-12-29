import Coelestis.Nonequilibrium.MarkovJumpUniformization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv

/-!
# NE-16 · Quadratic bound for current fluctuations

For a finite continuous-time generator with a positive stationary law, reciprocal support and an
antisymmetric current increment, the log MGF per unit time is bounded below by a parabola. Its
Legendre–Fenchel transform is consequently bounded above by the entropy-production parabola.
The transform here is of the actual finite-time log MGF. Identification of an asymptotic
transform with an empirical-current large-deviation rate function requires a separate theorem.

The proof uses the hyperbolic cosine inequality for each reciprocal edge, stationarity to cancel
logarithmic gradients, the backward tilted evolution, and Jensen's inequality.

Catalogue id: NE-16. Compare the asymptotic bound in Gingrich et al.,
[PRL 116, 120601 (2016)](https://arxiv.org/html/1512.02212), Eq. (4).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Set

namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sinh_chord (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
    v * Real.sinh u ≤ u * Real.sinh v := by
  by_cases hv : v = 0
  · subst v
    obtain rfl := le_antisymm huv hu
    simp
  have hvPos : 0 < v := lt_of_le_of_ne (hu.trans huv) (Ne.symm hv)
  have hConv : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    apply convexOn_of_deriv2_nonneg (convex_Ici 0) Real.continuous_sinh.continuousOn
    · exact Real.differentiable_sinh.differentiableOn
    · simpa only [Real.deriv_sinh] using
        (Real.differentiable_cosh.differentiableOn :
          DifferentiableOn ℝ Real.cosh (interior (Set.Ici 0)))
    · intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_sinh, Real.deriv_cosh]
      exact Real.sinh_nonneg_iff.mpr (interior_subset hx)
  have h := hConv.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hvPos.le)
    (sub_nonneg.mpr ((div_le_one hvPos).mpr huv)) (div_nonneg hu hvPos.le)
    (show 1 - u / v + u / v = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [div_mul_cancel₀ u hv] at h
  have hScale := mul_le_mul_of_nonneg_left h hvPos.le
  have hCancel : v * (u / v) = u := by
    rw [mul_comm v, div_mul_cancel₀ _ hv]
  rwa [← mul_assoc, hCancel] at hScale

private lemma cosh_square_tangent (u v : ℝ) (hv : v ≠ 0) :
    Real.cosh v + Real.sinh v / (2 * v) * (u ^ 2 - v ^ 2) ≤ Real.cosh u := by
  suffices h : ∀ u v : ℝ, 0 ≤ u → 0 < v →
      Real.cosh v + Real.sinh v / (2 * v) * (u ^ 2 - v ^ 2) ≤ Real.cosh u by
    have hb := h |u| |v| (abs_nonneg _) (abs_pos.mpr hv)
    rw [Real.cosh_abs, Real.cosh_abs, sq_abs, sq_abs] at hb
    by_cases hvn : 0 ≤ v
    · simpa only [abs_of_nonneg hvn] using hb
    · have hvneg := lt_of_not_ge hvn
      rw [abs_of_neg hvneg, Real.sinh_neg, mul_neg, neg_div_neg_eq] at hb
      exact hb
  intro u v hu hv
  let f : ℝ → ℝ := fun x => Real.cosh x - (Real.sinh v / (2 * v)) * x ^ 2
  have hf (x : ℝ) :
      HasDerivAt f (Real.sinh x - Real.sinh v / v * x) x := by
    have hd := (Real.hasDerivAt_cosh x).sub
      (((hasDerivAt_id x).pow 2).const_mul (Real.sinh v / (2 * v)))
    convert hd using 1
    · funext y
      simp [f, Pi.sub_apply, Pi.pow_apply]
    · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      field_simp [hv.ne']
  have hCont : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).continuousAt)
  have hMin : f v ≤ f u := by
    rcases le_total u v with huv | hvu
    · have hMono : AntitoneOn f (Set.Icc 0 v) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 v) hCont.continuousOn
        · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc 0 v := interior_subset hx
          rw [(hf x).deriv, sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hv]
          simpa [mul_comm] using sinh_chord x v hx'.1 hx'.2
      exact hMono ⟨hu, huv⟩ ⟨hv.le, le_rfl⟩ huv
    · have hMono : MonotoneOn f (Set.Ici v) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici v) hCont.continuousOn
        · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : v ≤ x := interior_subset hx
          rw [(hf x).deriv, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hv]
          simpa [mul_comm] using sinh_chord v x hv.le hx'
      exact hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hvu) hvu
  dsimp [f] at hMin
  linarith

private lemma paired_exponential_bound (a b z k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    k * (a - b) * z - (k - 1) ^ 2 * ((a - b) * Real.log (a / b)) / 4 ≤
      a * (Real.exp z - 1) + b * (Real.exp (-z) - 1) := by
  let v := Real.log (a / b) / 2
  have he : Real.exp (2 * v) = a / b := by
    rw [show 2 * v = Real.log (a / b) by unfold v; ring, Real.exp_log (div_pos ha hb)]
  have hab : b * Real.exp (2 * v) = a := by
    rw [he]
    field_simp
  have hC (z : ℝ) :
      2 * (b * Real.exp v) * Real.cosh (z + v) =
        a * Real.exp z + b * Real.exp (-z) := by
    rw [Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add,
      show a = b * (Real.exp v * Real.exp v) by
        rw [← Real.exp_add, show v + v = 2 * v by ring, hab]]
    have hInv : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination b * Real.exp (-z) * hInv
  have hS : 2 * (b * Real.exp v) * Real.sinh v = a - b := by
    rw [Real.sinh_eq, ← hab, show 2 * v = v + v by ring, Real.exp_add]
    have hInv : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -b * hInv
  by_cases hv : v = 0
  · have hEq : a = b := by simpa [hv] using hab.symm
    rw [hEq]
    have h := add_le_add (Real.add_one_le_exp z) (Real.add_one_le_exp (-z))
    have hScale := mul_nonneg hb.le (show 0 ≤ (Real.exp z - 1) + (Real.exp (-z) - 1) by linarith)
    simpa [mul_add] using hScale
  have hScale : 0 < 2 * (b * Real.exp v) := by positivity
  have hTan := mul_le_mul_of_nonneg_left (cosh_square_tangent (z + v) v hv) hScale.le
  have hTan' : (a - b) * z + ((a - b) / (2 * v)) * z ^ 2 ≤
      a * (Real.exp z - 1) + b * (Real.exp (-z) - 1) := by
    have h0 := hC 0
    simp only [zero_add, neg_zero, Real.exp_zero, mul_one] at h0
    have hExpand :
        2 * (b * Real.exp v) *
            (Real.cosh v + Real.sinh v / (2 * v) * ((z + v) ^ 2 - v ^ 2)) =
          (a + b) + (a - b) / (2 * v) * ((z + v) ^ 2 - v ^ 2) := by
      rw [mul_add, h0, ← mul_assoc (2 * (b * Real.exp v)), ← mul_div_assoc, hS]
    rw [hExpand, hC] at hTan
    have hLinear : (a - b) / (2 * v) * (2 * v) = a - b :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hv)
    linear_combination hTan - z * hLinear
  have hw : 0 ≤ (a - b) / (2 * v) := by
    rw [← hS, mul_div_assoc]
    refine mul_nonneg hScale.le ?_
    rcases lt_or_gt_of_ne hv with hvNeg | hvPos
    · exact div_nonneg_of_nonpos (Real.sinh_nonpos_iff.mpr hvNeg.le) (by linarith)
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr hvPos.le) (by linarith)
  refine le_trans ?_ hTan'
  have hSq := mul_nonneg hw (sq_nonneg (z - (k - 1) * v))
  have hF : Real.log (a / b) = 2 * v := by unfold v; ring
  have hCancel : ((a - b) / (2 * v)) * (2 * v) = a - b :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hv)
  rw [hF]
  linear_combination hSq - (k - 1) * (z - (k - 1) * v / 2) * hCancel

private lemma tilted_log_derivative_bound
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (p : V → ℝ) (θ k : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y) :
    k * θ * (∑ x, ∑ y, π x * Q x y * d x y) - (k - 1) ^ 2 * markovEntropyRate Q π / 4 ≤
      ∑ x, ∑ y, π x * Q x y * (Real.exp (θ * d x y + (p y - p x)) - 1) := by
  let a (x y : V) := π x * Q x y
  let z (x y : V) := θ * d x y + (p y - p x)
  let cost (x y : V) := a x y * (Real.exp (z x y) - 1)
  let entropy (x y : V) :=
    if x = y then 0 else a x y * Real.log (a x y / a y x)
  have hz (x y : V) : z y x = -z x y := by
    dsimp [z]
    rw [hAnti x y]
    ring
  have hEdge (x y : V) :
      k * ((a x y - a y x) * z x y) -
        (k - 1) ^ 2 * (entropy x y + entropy y x) / 4 ≤ cost x y + cost y x := by
    by_cases hxy : x = y
    · subst y
      have hzz : z x x = 0 := by linarith [hz x x]
      simp [hzz, cost, entropy]
    by_cases hq : 0 < Q x y
    · have hA : 0 < a x y := mul_pos (hPos x) hq
      have hB : 0 < a y x := mul_pos (hPos y) (hRev x y hq)
      have hE : entropy x y + entropy y x = (a x y - a y x) * Real.log (a x y / a y x) := by
        simp only [entropy, if_neg hxy, if_neg (Ne.symm hxy),
          Real.log_div hA.ne' hB.ne', Real.log_div hB.ne' hA.ne']
        ring
      rw [hE]
      simpa only [cost, hz x y, mul_assoc] using
        paired_exponential_bound (a x y) (a y x) (z x y) k hA hB
    · have hQxy : Q x y = 0 := le_antisymm (le_of_not_gt hq) (hOff x y hxy)
      have hQyx : Q y x = 0 :=
        le_antisymm (le_of_not_gt (fun h => hq (hRev y x h))) (hOff y x (Ne.symm hxy))
      simp [a, cost, entropy, hQxy, hQyx]
  have hWeighted :
      (∑ x, ∑ y, a x y * z x y) = θ * (∑ x, ∑ y, π x * Q x y * d x y) := by
    have hRight : (∑ x, ∑ y, a x y * p y) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, a, hStat, zero_mul, Finset.sum_const_zero]
    have hLeft : (∑ x, ∑ y, a x y * p x) = 0 := by
      calc
        _ = ∑ x, (π x * p x) * ∑ y, Q x y := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            dsimp [a]
            ring
        _ = 0 := by simp [hRow]
    calc
      _ = θ * (∑ x, ∑ y, a x y * d x y) +
            (∑ x, ∑ y, a x y * p y) - ∑ x, ∑ y, a x y * p x := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          dsimp [z]
          ring
      _ = _ := by simp [hRight, hLeft, a]
  have hReverse : (∑ x, ∑ y, a y x * z x y) = -∑ x, ∑ y, a x y * z x y := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [hz x y, mul_neg]
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset V)) => hEdge x y))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, sub_mul] at h
  rw [hReverse, hWeighted, Finset.sum_comm (f := fun x y => entropy y x),
    Finset.sum_comm (f := fun x y => cost y x)] at h
  change _ ≤ (∑ x, ∑ y, cost x y)
  change k * θ * (∑ x, ∑ y, π x * Q x y * d x y) -
    (k - 1) ^ 2 * (∑ x, ∑ y, entropy x y) / 4 ≤ _
  linarith [h]

private lemma matrix_exp_one_pos (L : Matrix V V ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ L x y) (t : ℝ) (ht : 0 ≤ t) (x : V) :
    0 < (markovSemigroup L t *ᵥ fun _ => 1) x := by
  let Λ := 1 + ∑ x, |L x x|
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  have hNN (x y : V) : 0 ≤ uniformizedKernel L Λ x y := by
    have hApply : uniformizedKernel L Λ x y =
        (if x = y then 1 else 0) + L x y / Λ := by
      simp [uniformizedKernel, Matrix.one_apply, div_eq_inv_mul]
    rw [hApply]
    by_cases h : x = y
    · subst y
      rw [if_pos rfl, show 1 + L x x / Λ = (Λ + L x x) / Λ by
        rw [add_div, div_self hΛ.ne']]
      have hD : |L x x| ≤ ∑ y, |L y y| :=
        Finset.single_le_sum (f := fun y => |L y y|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ x)
      exact div_nonneg (by dsimp [Λ]; linarith [neg_abs_le (L x x)]) hΛ.le
    · rw [if_neg h, zero_add]
      exact div_nonneg (hOff x y h) hΛ.le
  have hTerm (y : V) (n : ℕ) :
      0 ≤ (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * t))).real {n} *
        (uniformizedKernel L Λ ^ n) x y := by
    apply mul_nonneg _ (Matrix.pow_apply_nonneg hNN n x y)
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
    positivity
  have hEntry (y : V) : 0 ≤ markovSemigroup L t x y := by
    rw [← (uniformized_semigroup_hasSum L Λ t hΛ ht x y).tsum_eq]
    exact tsum_nonneg (hTerm y)
  have hDiag : 0 < markovSemigroup L t x x := by
    have hSum := uniformized_semigroup_hasSum L Λ t hΛ ht x x
    rw [← hSum.tsum_eq]
    refine lt_of_lt_of_le ?_ (hSum.summable.le_tsum 0 (fun n _ => hTerm x n))
    simp [ProbabilityTheory.poissonMeasure_real_singleton, Matrix.one_apply, Real.exp_pos]
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact Finset.sum_pos' (fun y _ => hEntry y) ⟨x, Finset.mem_univ _, hDiag⟩

/-- The log MGF of the stationary uniformized current satisfies the quadratic lower bound. -/
theorem markov_jump_current_log_mgf_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T)
    (hσ : 0 < markovEntropyRate Q π) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    T * (θ * j + θ ^ 2 * j ^ 2 / markovEntropyRate Q π) ≤
      Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) := by
  dsimp only
  let j := ∑ x, ∑ y, π x * Q x y * d x y
  let σ := markovEntropyRate Q π
  let c := θ * j + θ ^ 2 * j ^ 2 / σ
  let L := tiltedGenerator Q d θ
  let u (t : ℝ) (x : V) := (markovSemigroup L t *ᵥ fun _ => 1) x
  have hOffL (x y : V) (hxy : x ≠ y) : 0 ≤ L x y :=
    mul_nonneg (hOff x y hxy) (Real.exp_pos _).le
  have hu (t : ℝ) (ht : 0 ≤ t) (x : V) : 0 < u t x :=
    matrix_exp_one_pos L hOffL t ht x
  have hDerivU (t : ℝ) (x : V) :
      HasDerivAt (fun s => u s x) ((L *ᵥ u t) x) t := by
    have hD := HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ (Finset.univ : Finset V)) =>
      markovSemigroup_hasDerivAt_backward L t x y
    rw [show (L *ᵥ u t) x = ((L * markovSemigroup L t) *ᵥ fun _ => 1) x by
      change (L *ᵥ (markovSemigroup L t *ᵥ fun _ => 1)) x = _
      rw [Matrix.mulVec_mulVec]]
    simpa only [u, Matrix.mulVec, dotProduct, mul_one] using hD
  have hSlope (t : ℝ) (ht : 0 ≤ t) : c ≤ ∑ x, π x * ((L *ᵥ u t) x / u t x) := by
    have h := tilted_log_derivative_bound Q π d (fun x => Real.log (u t x)) θ
      (1 + 2 * θ * j / σ) hOff hRow hRev hPos hStat hAnti
    have hOpt :
        (1 + 2 * θ * j / σ) * θ * j - (1 + 2 * θ * j / σ - 1) ^ 2 * σ / 4 = c := by
      dsimp [c]
      field_simp [show σ ≠ 0 from hσ.ne']
      <;> ring
    change (1 + 2 * θ * j / σ) * θ * j - (1 + 2 * θ * j / σ - 1) ^ 2 * σ / 4 ≤ _ at h
    rw [hOpt] at h
    refine le_trans h ?_
    apply le_of_eq
    refine Finset.sum_congr rfl fun x _ => ?_
    have hExp (y : V) : Real.exp (Real.log (u t y)) = u t y :=
      Real.exp_log (hu t ht y)
    calc
      _ = (∑ y, π x * Q x y * (Real.exp (θ * d x y) * (u t y / u t x))) -
          π x * ∑ y, Q x y := by
        simp only [Real.exp_add, Real.exp_sub, hExp, mul_sub, mul_one,
          Finset.sum_sub_distrib, Finset.mul_sum]
      _ = π x * ((L *ᵥ u t) x / u t x) := by
        rw [hRow, mul_zero, sub_zero]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by
          change π x * Q x y * (Real.exp (θ * d x y) * (u t y / u t x)) =
            π x * (Q x y * Real.exp (θ * d x y) * u t y / u t x)
          ring
  let f (t : ℝ) := (∑ x, π x * Real.log (u t x)) - t * c
  have hf (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f ((∑ x, π x * ((L *ᵥ u t) x / u t x)) - c) t := by
    have hD := HasDerivAt.fun_sum (u := Finset.univ) fun x (_ : x ∈ (Finset.univ : Finset V)) =>
      ((hDerivU t x).log (hu t ht x).ne').const_mul (π x)
    simpa only [f, id_eq, one_mul] using hD.fun_sub ((hasDerivAt_id t).mul_const c)
  have hMono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hf t ht0).deriv, sub_nonneg]
      exact hSlope t ht0
  have h0 : f 0 = 0 := by
    simp [f, u, markovSemigroup_zero, Matrix.one_mulVec]
  have hLog : T * c ≤ ∑ x, π x * Real.log (u T x) := by
    have h := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
    rw [h0] at h
    exact sub_nonneg.mp h
  rw [jump_current_mgf Q π d Λ T hAnti hΛ hT]
  change T * c ≤ Real.log (∑ x, π x * u T x)
  let m := ∑ x, π x * u T x
  have hm : 0 < m := by
    have hne : Nonempty V := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      letI : IsEmpty V := hn
      simpa using hNorm
    exact Finset.sum_pos (fun x _ => mul_pos (hPos x) (hu T hT x)) Finset.univ_nonempty
  apply hLog.trans
  have hJ (x : V) : π x * (Real.log (u T x) - Real.log m) ≤ π x * (u T x / m - 1) := by
    rw [← Real.log_div (hu T hT x).ne' hm.ne']
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hu T hT x) hm)) (hPos x).le
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hJ x)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_div_assoc,
    ← Finset.sum_div, mul_one, hNorm, one_mul] at h
  change (∑ x, π x * Real.log (u T x)) - Real.log m ≤ m / m - 1 at h
  rwa [div_self hm.ne', sub_self, sub_nonpos] at h

/-- Upper bound on the convex dual of the log MGF per unit time, at every current value. -/
theorem markov_jump_current_convex_dual_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T a : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 < T)
    (hσ : 0 < markovEntropyRate Q π)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    sSup (Set.range fun θ : ℝ =>
      θ * a - Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T) ≤
      markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2) := by
  dsimp only
  let j := ∑ x, ∑ y, π x * Q x y * d x y
  let σ := markovEntropyRate Q π
  have hQuad : ∀ θ : ℝ,
      θ * (a - j) - θ ^ 2 * j ^ 2 / σ ≤ σ * (a - j) ^ 2 / (4 * j ^ 2) := by
    intro θ
    have hCoeff : 0 < 4 * j ^ 2 := by positivity
    have hσ' : 0 < σ := hσ
    apply (le_div_iff₀ hCoeff).mpr
    have hSq := sq_nonneg (2 * θ * j ^ 2 - σ * (a - j))
    have hDiv : (θ ^ 2 * j ^ 2 / σ) * σ = θ ^ 2 * j ^ 2 := div_mul_cancel₀ _ hσ'.ne'
    refine le_of_mul_le_mul_right ?_ hσ'
    linear_combination hSq - (4 * j ^ 2) * hDiv
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  have hRaw := markov_jump_current_log_mgf_parabola Q π d Λ T θ hOff hRow hRev
    hPos hNorm hStat hAnti hΛ hT.le hσ
  have hTilt : θ * j + θ ^ 2 * j ^ 2 / σ ≤
      Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T := by
    rw [le_div_iff₀ hT, mul_comm]
    exact hRaw
  calc
    _ ≤ θ * (a - j) - θ ^ 2 * j ^ 2 / σ := by linarith [hTilt]
    _ ≤ _ := hQuad θ

end Coelestis.Nonequilibrium
