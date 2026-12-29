import Coelestis.Elasticity.DislocationPileUpComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# EA-13 · Existence of every finite ordered dislocation pile-up

For n mobile like dislocations on a straight slip line, a pinned site p,
positive reciprocal interaction A and positive driving stress τ, there
exists a unique strictly ordered equilibrium of the discrete force law.
The case n = 0 has just the pinned site.

For n > 0, maximize the product of all positive pair distances on the
closed ordered simplex with total displacement from the pin equal to A/τ
times the number of pairs. A positive trial product excludes collisions at
a maximizer. A one-coordinate variation followed by rescaling preserves
the total displacement. Its logarithmic derivative gives the reciprocal
glide balance. The existing comparison theorem supplies uniqueness.
Selecting the count for a prescribed grain size and passing to the
continuum remain separate results.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Filter Set
open scoped Topology

private abbrev Sites (n : ℕ) := Fin (n + 1)

private def pairs (n : ℕ) : Finset (Sites n × Sites n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2

private lemma mem_pairs {n : ℕ} {ij : Sites n × Sites n} :
    ij ∈ pairs n ↔ ij.1 < ij.2 := by simp [pairs]

private lemma pairs_pos (n : ℕ) (hn : 0 < n) : 0 < ((pairs n).card : ℝ) := by
  let i : Sites n := ⟨1, by omega⟩
  have hi : (0 : Sites n) < i := by change 0 < 1; decide
  exact_mod_cast (Finset.card_pos.mpr ⟨(0, i), mem_pairs.mpr hi⟩)

private def chamber (n : ℕ) (B : ℝ) : Set (Sites n → ℝ) :=
  {x | x 0 = 0 ∧ Monotone x ∧ ∑ i, x i = B}

private noncomputable def pairProduct {n : ℕ} (x : Sites n → ℝ) : ℝ :=
  ∏ ij ∈ pairs n, (x ij.2 - x ij.1)

private lemma chamber_compact (n : ℕ) (B : ℝ) : IsCompact (chamber n B) := by
  have hbox : IsCompact (Set.pi univ fun _ : Sites n => Icc (0 : ℝ) B) := by
    change IsCompact {x : Sites n → ℝ | ∀ i ∈ (univ : Set (Sites n)), x i ∈ Icc 0 B}
    simpa only [Set.mem_univ, true_implies] using
      (isCompact_pi_infinite (s := fun _ : Sites n => Icc (0 : ℝ) B) fun _ => isCompact_Icc)
  have hclosed : IsClosed (chamber n B) := by
    have hmono : IsClosed {x : Sites n → ℝ | Monotone x} := by
      have hEq : {x : Sites n → ℝ | Monotone x} =
          ⋂ i : Sites n, ⋂ j : Sites n, ⋂ _ : i ≤ j, {x : Sites n → ℝ | x i ≤ x j} := by
        ext x
        simp [Monotone]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j)
    have hpin : IsClosed {x : Sites n → ℝ | x 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hsum : IsClosed {x : Sites n → ℝ | ∑ i, x i = B} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact hpin.inter (hmono.inter hsum)
  apply hbox.of_isClosed_subset hclosed
  intro x hx
  rw [Set.mem_pi]
  intro i _
  have hn (j : Sites n) : 0 ≤ x j := hx.1 ▸ hx.2.1 (Fin.zero_le j)
  exact ⟨hn i, hx.2.2 ▸ Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)⟩

private lemma pairProduct_continuous (n : ℕ) : Continuous (pairProduct (n := n)) :=
  continuous_finsetProd (pairs n) fun ij _ =>
    (continuous_apply ij.2).sub (continuous_apply ij.1)

private lemma pairProduct_pos {n : ℕ} {x : Sites n → ℝ} (hx : StrictMono x) :
    0 < pairProduct x :=
  Finset.prod_pos fun ij hij => sub_pos.mpr (hx (mem_pairs.mp hij))

private lemma strict_of_pairProduct_pos {n : ℕ} {x : Sites n → ℝ} (hx : Monotone x)
    (hp : 0 < pairProduct x) : StrictMono x := by
  intro i j hij
  by_contra! he
  have hzero : x j - x i = 0 := sub_eq_zero.mpr (le_antisymm he (hx hij.le))
  have hz : pairProduct x = 0 :=
    Finset.prod_eq_zero (mem_pairs.mpr hij : (i, j) ∈ pairs n) hzero
  exact hp.ne' hz

private lemma chamber_has_strict (n : ℕ) (hn : 0 < n) (B : ℝ) (hB : 0 < B) :
    ∃ x ∈ chamber n B, StrictMono x := by
  let q (i : Sites n) := ((i : ℕ) : ℝ)
  let S : ℝ := ∑ i, q i
  have hS : 0 < S := by
    let i : Sites n := ⟨1, by omega⟩
    have hq : 0 < q i := by norm_num [q, i]
    have hle : q i ≤ S := Finset.single_le_sum (f := q)
      (fun j _ => Nat.cast_nonneg (j : ℕ)) (Finset.mem_univ i)
    exact hq.trans_le hle
  let x (i : Sites n) := (B / S) * q i
  have hx : StrictMono x := by
    intro i j hij
    have hq : q i < q j := by
      change ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ)
      exact_mod_cast Fin.lt_def.mp hij
    exact mul_lt_mul_of_pos_left hq (div_pos hB hS)
  refine ⟨x, ⟨by simp [x, q], hx.monotone, ?_⟩, hx⟩
  change (∑ i, B / S * q i) = B
  rw [← Finset.mul_sum]
  change B / S * S = B
  exact div_mul_cancel₀ B hS.ne'

private lemma pairVariation_sum {n : ℕ} (x : Sites n → ℝ) (k : Sites n) :
    (∑ ij ∈ pairs n,
      ((if ij.2 = k then (1 : ℝ) else 0) - (if ij.1 = k then 1 else 0)) /
        (x ij.2 - x ij.1)) = ∑ j, 1 / (x k - x j) := by
  let K (j : Sites n) : ℝ := 1 / (x k - x j)
  have hterm (i j : Sites n) :
      (if i < j then ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) /
        (x j - x i) else 0) =
      (if i = k then (if k < j then K j else 0) else 0) +
      (if j = k then (if i < k then K i else 0) else 0) := by
    by_cases hi : i = k
    · subst i
      by_cases hj : j = k
      · subst j
        simp
      · by_cases hlt : k < j
        · simp only [hlt, hj, ite_true, ite_false, zero_sub, add_zero, K]
          rw [neg_div, ← div_neg, neg_sub]
        · simp [hlt, hj]
    · by_cases hj : j = k
      · subst j
        by_cases hlt : i < k <;> simp [K, hlt, hi]
      · simp [hi, hj]
  unfold pairs
  rw [Finset.sum_filter, Finset.sum_product]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hFirst :
      (∑ i : Sites n, ∑ j : Sites n, if i = k then (if k < j then K j else 0) else 0) =
        ∑ j : Sites n, if k < j then K j else 0 := by
    rw [Finset.sum_comm]
    simp
  rw [hFirst]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp [K, hj, not_lt_of_gt hj]
  · simp [K]
  · simp [K, hj, not_lt_of_gt hj]

private lemma pairProduct_max_reciprocal {n : ℕ} (B : ℝ) (hB : 0 < B) (x : Sites n → ℝ)
    (hx : x ∈ chamber n B) (hxStrict : StrictMono x)
    (hmax : IsMaxOn pairProduct (chamber n B) x) (k : Sites n) (hk : k ≠ 0) :
    (∑ j, 1 / (x k - x j)) = ((pairs n).card : ℝ) / B := by
  let δ (j : Sites n) : ℝ := if j = k then 1 else 0
  let var (t : ℝ) (j : Sites n) := x j + δ j * t
  let scale (t : ℝ) := B / (B + t)
  let curve (t : ℝ) (j : Sites n) := scale t * var t j
  have hvar0 (j : Sites n) : var 0 j = x j := by simp [var]
  have hcurve0 : curve 0 = x := by
    funext j
    simp [curve, scale, hvar0, hB.ne']
  have hvar_cont (j : Sites n) : Continuous (fun t => var t j) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hvar_strict : ∀ᶠ t : ℝ in 𝓝 0, StrictMono (var t) := by
    have hpair : ∀ᶠ t : ℝ in 𝓝 0, ∀ ij ∈ pairs n, var t ij.1 < var t ij.2 :=
      (eventually_all_finset (pairs n)).mpr fun ij hij =>
        (isOpen_lt (hvar_cont ij.1) (hvar_cont ij.2)).mem_nhds (by
          change var 0 ij.1 < var 0 ij.2
          rw [hvar0, hvar0]
          exact hxStrict (mem_pairs.mp hij))
    filter_upwards [hpair] with t ht
    exact fun i j hij => ht (i, j) (mem_pairs.mpr hij)
  have hden_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < B + t := by
    filter_upwards [Ioi_mem_nhds (show -B < 0 by linarith)] with t ht
    have ht' : -B < t := ht
    linarith only [ht']
  have hcurve_good : ∀ᶠ t : ℝ in 𝓝 0, curve t ∈ chamber n B ∧ StrictMono (curve t) := by
    filter_upwards [hvar_strict, hden_pos] with t ht hBt
    have hst : StrictMono (curve t) := fun i j hij =>
      mul_lt_mul_of_pos_left (ht hij) (div_pos hB hBt)
    have hp : curve t 0 = 0 := by
      have hp0 : x 0 = 0 := hx.1
      simp [curve, var, δ, hk.symm, hp0]
    have hsum : (∑ i, curve t i) = B := by
      have hδ : ∑ i, δ i = 1 := by
        classical
        simp [δ]
      change (∑ i, scale t * (x i + δ i * t)) = B
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2.2, hδ, one_mul]
      exact div_mul_cancel₀ _ hBt.ne'
    exact ⟨⟨hp, hst.monotone, hsum⟩, hst⟩
  let L (t : ℝ) : ℝ := ∑ ij ∈ pairs n, Real.log (curve t ij.2 - curve t ij.1)
  have hlog (t : ℝ) (ht : StrictMono (curve t)) : L t = Real.log (pairProduct (curve t)) := by
    symm
    exact Real.log_prod fun ij hij => (sub_pos.mpr (ht (mem_pairs.mp hij))).ne'
  have hlocal : IsLocalMax L 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, L t ≤ L 0
    filter_upwards [hcurve_good] with t ht
    have hx0 : StrictMono (curve 0) := hcurve0.symm ▸ hxStrict
    rw [hlog t ht.2, hlog 0 hx0, hcurve0]
    exact Real.log_le_log (pairProduct_pos ht.2) (hmax ht.1)
  have hscale : HasDerivAt scale (-(1 / B)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) B).div ((hasDerivAt_id (0 : ℝ)).const_add B)
      (by simpa using hB.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, add_zero, zero_mul, mul_one, zero_sub, neg_div]
    field_simp [hB.ne']
  have hvarD (j : Sites n) : HasDerivAt (fun t => var t j) (δ j) 0 := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul (δ j)).const_add (x j)
  have hterm (ij : Sites n × Sites n) (hij : ij ∈ pairs n) :
      HasDerivAt (fun t => Real.log (curve t ij.2 - curve t ij.1))
        ((δ ij.2 - δ ij.1) / (x ij.2 - x ij.1) - 1 / B) 0 := by
    have hgap : x ij.2 - x ij.1 ≠ 0 := (sub_pos.mpr (hxStrict (mem_pairs.mp hij))).ne'
    have hexpr0 : scale 0 * (var 0 ij.2 - var 0 ij.1) ≠ 0 := by
      simp [scale, hvar0, hB.ne', hgap]
    have hder := (hscale.mul ((hvarD ij.2).sub (hvarD ij.1))).log hexpr0
    have heq (t : ℝ) : scale t * (var t ij.2 - var t ij.1) = curve t ij.2 - curve t ij.1 := by
      simp only [curve, mul_sub]
    have hder' := hder.congr_of_eventuallyEq
      (f₁ := fun t => Real.log (curve t ij.2 - curve t ij.1))
      (Eventually.of_forall fun t => congrArg Real.log (heq t).symm)
    refine hder'.congr_deriv ?_
    change (-(1 / B) * (var 0 ij.2 - var 0 ij.1) + scale 0 * (δ ij.2 - δ ij.1)) /
      (scale 0 * (var 0 ij.2 - var 0 ij.1)) = _
    rw [hvar0, hvar0]
    simp only [scale, add_zero, div_self hB.ne', one_mul]
    field_simp [hB.ne', hgap]
    ring
  have hD := HasDerivAt.fun_sum (u := pairs n) hterm
  have hz := hlocal.deriv_eq_zero
  rw [show deriv L 0 = _ from hD.deriv, Finset.sum_sub_distrib, Finset.sum_const] at hz
  change (∑ ij ∈ pairs n,
    ((if ij.2 = k then (1 : ℝ) else 0) - (if ij.1 = k then 1 else 0)) /
    (x ij.2 - x ij.1)) - _ = 0 at hz
  rw [pairVariation_sum x k, nsmul_eq_mul, mul_one_div] at hz
  exact sub_eq_zero.mp hz

private lemma exists_zero_pin (n : ℕ) (hn : 0 < n) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ) :
    ∃ x : Sites n → ℝ, x 0 = 0 ∧ StrictMono x ∧
      ∀ i : Sites n, i ≠ 0 → discretePileUpDrive x A τ i = 0 := by
  let N := ((pairs n).card : ℝ)
  let B := A * N / τ
  have hN : 0 < N := pairs_pos n hn
  have hB : 0 < B := div_pos (mul_pos hA hN) hτ
  obtain ⟨y, hy, hyStrict⟩ := chamber_has_strict n hn B hB
  obtain ⟨x, hx, hmax⟩ :=
    (chamber_compact n B).exists_isMaxOn ⟨y, hy⟩ (pairProduct_continuous n).continuousOn
  have hxStrict := strict_of_pairProduct_pos hx.2.1 ((pairProduct_pos hyStrict).trans_le (hmax hy))
  refine ⟨x, hx.1, hxStrict, fun i hi => ?_⟩
  have h := pairProduct_max_reciprocal B hB x hx hxStrict hmax i hi
  change (∑ j, 1 / (x i - x j)) = N / B at h
  have hscale : A * (N / B) = τ := by
    dsimp only [B]
    field_simp [hA.ne', hτ.ne', hN.ne']
  unfold discretePileUpDrive
  simp_rw [div_eq_mul_inv] at h ⊢
  rw [← Finset.mul_sum]
  simp only [one_mul] at h
  rw [h, ← div_eq_mul_inv, hscale, sub_self]

/-- A pile-up with a prescribed finite mobile count and a fixed pin has
exactly one strictly ordered reciprocal-force equilibrium. -/
theorem discretePileUp_equilibrium_existsUnique (n : ℕ) (p A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) :
    ∃! x : Fin (n + 1) → ℝ,
      x 0 = p ∧ StrictMono x ∧
        ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0 := by
  have hex : ∃ x : Sites n → ℝ, x 0 = p ∧ StrictMono x ∧
      ∀ i : Sites n, i ≠ 0 → discretePileUpDrive x A τ i = 0 := by
    cases n with
    | zero =>
        refine ⟨fun _ => p, rfl, ?_, ?_⟩
        · intro i j hij
          have hi := i.isLt
          have hj := j.isLt
          have h := Fin.lt_def.mp hij
          omega
        · intro i hi
          exfalso
          exact hi (Fin.ext (by have h := i.isLt; omega))
    | succ n =>
        obtain ⟨x, hpin, hx, hbal⟩ := exists_zero_pin (n + 1) (by omega) A τ hA hτ
        let y (i : Sites (n + 1)) := x i + p
        refine ⟨y, by simp [y, hpin], ?_, ?_⟩
        · intro i j hij
          change x i + p < x j + p
          linarith only [hx hij]
        · intro i hi
          unfold discretePileUpDrive
          have hdiff (j : Sites (n + 1)) : y i - y j = x i - x j := by unfold y; ring
          simp_rw [hdiff]
          exact hbal i hi
  obtain ⟨x, hpin, hx, hbal⟩ := hex
  exact ⟨x, ⟨hpin, hx, hbal⟩, fun y hy =>
    discretePileUp_equilibrium_unique y x A τ hA hy.2.1 hx (hy.1.trans hpin.symm) hy.2.2 hbal⟩

end Coelestis.Elasticity
