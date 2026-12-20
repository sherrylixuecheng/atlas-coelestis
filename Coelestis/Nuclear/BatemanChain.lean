import ChemPaperLib.NuclearAndRadiochemistry.DecayChains
import Mathlib.LinearAlgebra.Lagrange

/-!
# Bateman solution of a general serial decay chain

**Theory.** A serial chain `0 → 1 → 2 → ⋯` of radioactive species with pairwise distinct decay
constants `λ_0, λ_1, …`, in which only the parent (species `0`) is present at `t = 0`, with
population `N₀`. The populations obey

  `N_0' = −λ_0 N_0`,  `N_k' = λ_{k−1} N_{k−1} − λ_k N_k`  (`k ≥ 1`),
  `N_0(0) = N₀`,  `N_k(0) = 0`  (`k ≥ 1`),

and the unique solution is the Bateman closed form (`batemanChain`)

  `N_k(t) = N₀ (∏_{i<k} λ_i) ∑_{j≤k} e^{−λ_j t} / ∏_{m≤k, m≠j} (λ_m − λ_j)`.

**Indexing.** Species are indexed by `ℕ`, starting at `0` for the parent (the task's
`λ_1, …, λ_n` with `N_1(0) = N₀` become `λ_0, …, λ_{n−1}` with `N_0(0) = N₀`), and the decay
constants are a function `lam : ℕ → ℝ`. The products and sums run over `Finset.range`. The
bridge `hasDerivAt_batemanChain_chainRate` restates the rate equations for a chain of `n + 1`
species indexed by `Fin (n + 1)`, using FormalChem's `chainRate` (KN-11), which is the right-hand
side of FormalChem's `SerialChain`.

**Setting and assumptions** (explicit hypotheses):
* Distinct decay constants on the species considered: `Set.InjOn lam (Set.Iic n)` (hypothesis
  `hDistinct`). This is used for the rate equation of every daughter and for the initial
  condition `N_k(0) = 0`, which is the partial-fraction identity
  `∑_{j≤k} 1 / ∏_{m≤k, m≠j} (λ_m − λ_j) = 0` for `k ≥ 1` (`sum_one_div_prod_sub_eq_zero`, from
  Mathlib's Lagrange interpolation: it is the coefficient of `X^k` of the constant polynomial `1`).
* Physically the decay constants are positive and `N₀ ≥ 0`. Neither is needed for the identities
  proved here, which hold for any distinct real constants and any real `N₀`, so they are not
  hypotheses.
* Uniqueness is proved among differentiable families satisfying the rate equations for all real
  `t` (`eq_batemanChain_of_hasDerivAt`), by induction along the chain: each species obeys a scalar
  linear equation `y' = a(t) − λ_k y` with the source `a` fixed by the previous species, and the
  difference of two solutions times `e^{λ_k t}` has zero derivative.

**Branching (optional extension).** If only a fraction `b_{k−1}` of the decays of species `k − 1`
feeds species `k` (daughter source `b_{k−1} λ_{k−1} N_{k−1}`, physically `0 ≤ b_{k−1} ≤ 1`, a
condition not needed for the identity), the populations are
`(∏_{i<k} b_i) N_k(t)` (`batemanBranch`, rate equation `hasDerivAt_batemanBranch_succ`).

**Consistency with the two-member chain.** The first two members coincide with FormalChem's
`batemanN1` and `batemanN2 … 0` (KN-11, used by NR-03): `batemanChain_zero`, `batemanChain_one`.

Version: distinct decay constants, initially pure parent, all real times.

Proof sketch: differentiate the finite sum termwise. For `j < k + 1` the coefficient of
`e^{−λ_j t}` in `N_{k+1}` is that in `N_k` times `λ_k / (λ_{k+1} − λ_j)`, which gives the rate
equation; the term `j = k + 1` cancels against `−λ_{k+1} N_{k+1}`. The initial values are the
partial-fraction identity above. Uniqueness as described.

Not covered: equal decay constants (the degenerate, resonant case; FormalChem's `resonantN2`
treats two members), initially present daughters, uniqueness for the branched chain (only its rate
equations and initial values are proved), and the stable end product of the chain.

Catalogue id: NR-09 (extension of NR-03; related KN-11).
Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.Nuclear

open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Bateman population of species `k` (parent `k = 0`) of a serial chain with decay constants
`lam` and initial parent population `N0`:
`N0 (∏_{i<k} λ_i) ∑_{j≤k} e^{−λ_j t} / ∏_{m≤k, m≠j} (λ_m − λ_j)`. -/
noncomputable def batemanChain (lam : ℕ → ℝ) (N0 : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  N0 * (∏ i ∈ Finset.range k, lam i) *
    ∑ j ∈ Finset.range (k + 1),
      Real.exp (-lam j * t) / ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j)

/-- Branched chain: species `k` receives the fraction `br (k − 1)` of the decays of species
`k − 1`; its population is `(∏_{i<k} br i) · batemanChain lam N0 k t`. -/
noncomputable def batemanBranch (lam br : ℕ → ℝ) (N0 : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∏ i ∈ Finset.range k, br i) * batemanChain lam N0 k t

/-- The parent population is FormalChem's `batemanN1`: `N_0(t) = N₀ e^{−λ_0 t}`. -/
theorem batemanChain_zero (lam : ℕ → ℝ) (N0 t : ℝ) :
    batemanChain lam N0 0 t = batemanN1 (lam 0) N0 t := by
  simp [batemanChain, batemanN1, Finset.sum_range_one, Finset.range_one, Finset.erase_singleton]

/-- The first daughter is FormalChem's `batemanN2` with no daughter at `t = 0`. -/
theorem batemanChain_one (lam : ℕ → ℝ) (N0 t : ℝ) :
    batemanChain lam N0 1 t = batemanN2 (lam 0) (lam 1) N0 0 t := by
  have h0 : (Finset.range (1 + 1)).erase 0 = {1} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_singleton]
    omega
  have h1 : (Finset.range (1 + 1)).erase 1 = {0} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [batemanChain, Finset.sum_range_succ _ 1, Finset.sum_range_one, Finset.prod_range_one, h0,
    h1, Finset.prod_singleton, Finset.prod_singleton, batemanN2,
    show lam 0 - lam 1 = -(lam 1 - lam 0) by ring, div_neg]
  ring

/-- `N_0(0) = N₀`. -/
theorem batemanChain_zero_at_zero (lam : ℕ → ℝ) (N0 : ℝ) : batemanChain lam N0 0 0 = N0 := by
  simp [batemanChain_zero, batemanN1]

/-- **Partial-fraction identity.** For `k ≥ 1` distinct reals `λ_0, …, λ_k`,
`∑_{j≤k} 1 / ∏_{m≤k, m≠j} (λ_m − λ_j) = 0`. -/
theorem sum_one_div_prod_sub_eq_zero {lam : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hDistinct : Set.InjOn lam (Set.Iic k)) :
    ∑ j ∈ Finset.range (k + 1), 1 / ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j) = 0 := by
  have hv : Set.InjOn (fun i => -lam i) (Finset.range (k + 1) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    exact hDistinct (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (neg_inj.mp hab)
  have hdeg : (1 : Polynomial ℝ).degree < ((Finset.range (k + 1)).card : WithBot ℕ) := by
    rw [Polynomial.degree_one, Finset.card_range]
    exact_mod_cast (show 0 < k + 1 by omega)
  have h := Lagrange.coeff_eq_sum hv hdeg
  rw [Finset.card_range, Polynomial.coeff_one, if_neg (show k + 1 - 1 ≠ 0 by omega)] at h
  simp only [Polynomial.eval_one, neg_sub_neg] at h
  exact h.symm

/-- **Initial condition of the daughters.** `N_k(0) = 0` for `k ≥ 1`. -/
theorem batemanChain_at_zero_of_pos {lam : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hDistinct : Set.InjOn lam (Set.Iic k)) (N0 : ℝ) : batemanChain lam N0 k 0 = 0 := by
  unfold batemanChain
  simp only [mul_zero, Real.exp_zero]
  rw [sum_one_div_prod_sub_eq_zero hk hDistinct, mul_zero]

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)

/-- Termwise derivative of the closed form. -/
private lemma hasDerivAt_batemanChain_raw (lam : ℕ → ℝ) (N0 : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (batemanChain lam N0 k)
      (N0 * (∏ i ∈ Finset.range k, lam i) *
        ∑ j ∈ Finset.range (k + 1),
          -lam j * Real.exp (-lam j * t) /
            ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j)) t := by
  have hsum : HasDerivAt
      (fun s => ∑ j ∈ Finset.range (k + 1),
        Real.exp (-lam j * s) / ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j))
      (∑ j ∈ Finset.range (k + 1),
        -lam j * Real.exp (-lam j * t) /
          ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j)) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_exp_mul (-lam j) t).div_const _
  exact hsum.const_mul (N0 * ∏ i ∈ Finset.range k, lam i)

/-- Coefficient recursion: for `j ≤ k`, `(λ_{k+1} − λ_j) / ∏_{m≤k+1, m≠j} (λ_m − λ_j)` equals
`1 / ∏_{m≤k, m≠j} (λ_m − λ_j)`, and the `j = k + 1` term vanishes. -/
private lemma sum_shift {lam : ℕ → ℝ} {k : ℕ} (hNe : ∀ j < k + 1, lam (k + 1) ≠ lam j)
    (t : ℝ) :
    ∑ j ∈ Finset.range (k + 1 + 1), (lam (k + 1) - lam j) *
        (Real.exp (-lam j * t) / ∏ m ∈ (Finset.range (k + 1 + 1)).erase j, (lam m - lam j)) =
      ∑ j ∈ Finset.range (k + 1),
        Real.exp (-lam j * t) / ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j) := by
  rw [Finset.sum_range_succ _ (k + 1), sub_self, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k + 1 := Finset.mem_range.mp hj
  have hd : lam (k + 1) - lam j ≠ 0 := sub_ne_zero.mpr (hNe j hjk)
  have hQ : ∏ m ∈ (Finset.range (k + 1 + 1)).erase j, (lam m - lam j) =
      (lam (k + 1) - lam j) * ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j) := by
    rw [Finset.range_add_one (n := k + 1),
      Finset.erase_insert_of_ne (s := Finset.range (k + 1)) (show k + 1 ≠ j by omega),
      Finset.prod_insert (show k + 1 ∉ (Finset.range (k + 1)).erase j by simp)]
  rw [hQ, ← mul_div_assoc, mul_div_mul_left _ _ hd]

/-- **Rate equation of the parent.** `N_0' = −λ_0 N_0`. -/
theorem hasDerivAt_batemanChain_zero (lam : ℕ → ℝ) (N0 t : ℝ) :
    HasDerivAt (batemanChain lam N0 0) (-lam 0 * batemanChain lam N0 0 t) t := by
  have e : ∀ s, batemanChain lam N0 0 s = N0 * Real.exp (-lam 0 * s) := fun s => by
    rw [batemanChain_zero, batemanN1]
  rw [e t]
  exact (((hasDerivAt_exp_mul (-lam 0) t).const_mul N0).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall e)

/-- **Rate equation of a daughter.** For distinct `λ_0, …, λ_{k+1}`,
`N_{k+1}' = λ_k N_k − λ_{k+1} N_{k+1}`. -/
theorem hasDerivAt_batemanChain_succ {lam : ℕ → ℝ} {k : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic (k + 1))) (N0 t : ℝ) :
    HasDerivAt (batemanChain lam N0 (k + 1))
      (lam k * batemanChain lam N0 k t - lam (k + 1) * batemanChain lam N0 (k + 1) t) t := by
  have hNe : ∀ j < k + 1, lam (k + 1) ≠ lam j := by
    intro j hj hEq
    have := hDistinct (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (by omega)) hEq
    omega
  refine (hasDerivAt_batemanChain_raw lam N0 (k + 1) t).congr_deriv ?_
  unfold batemanChain
  rw [← sum_shift hNe t, Finset.prod_range_succ]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The Bateman populations solve FormalChem's chain equations** (KN-11 `chainRate`, the
right-hand side of `SerialChain`) for a chain of `n + 1` species indexed by `Fin (n + 1)`. -/
theorem hasDerivAt_batemanChain_chainRate {lam : ℕ → ℝ} {n : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic n)) (N0 : ℝ) (k : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (batemanChain lam N0 k)
      (chainRate (fun i : Fin (n + 1) => lam i) (fun i : Fin (n + 1) => batemanChain lam N0 i)
        k t) t := by
  rcases k with ⟨_ | k, hk⟩
  · simpa [chainRate] using hasDerivAt_batemanChain_zero lam N0 t
  · simpa [chainRate] using hasDerivAt_batemanChain_succ (k := k)
      (hDistinct.mono (Set.Iic_subset_Iic.mpr (show k + 1 ≤ n by omega))) N0 t

/-- Scalar uniqueness: two solutions of `y' = a(t) − c y` with the same value at `0` agree. -/
private lemma eq_of_hasDerivAt_linear {f g a : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (a t - c * f t) t) (hg : ∀ t, HasDerivAt g (a t - c * g t) t)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have hd : ∀ s, HasDerivAt (fun u => (f u - g u) * Real.exp (c * u)) 0 s := by
    intro s
    have hfg : HasDerivAt (fun u => f u - g u) ((a s - c * f s) - (a s - c * g s)) s :=
      (hf s).sub (hg s)
    have hm : HasDerivAt (fun u => (f u - g u) * Real.exp (c * u))
        (((a s - c * f s) - (a s - c * g s)) * Real.exp (c * s) +
          (f s - g s) * (c * Real.exp (c * s))) s :=
      hfg.mul (hasDerivAt_exp_mul c s)
    exact hm.congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [h0, sub_self, zero_mul] at hconst
  have hft := (mul_eq_zero.mp hconst).resolve_right (Real.exp_pos _).ne'
  exact sub_eq_zero.mp hft

/-- **Uniqueness.** Any family `M` that satisfies the chain rate equations and the initial
conditions `M_0(0) = N₀`, `M_k(0) = 0` (`1 ≤ k ≤ n`) for all real times equals the Bateman
closed form on species `0, …, n`, provided `λ_0, …, λ_n` are distinct. -/
theorem eq_batemanChain_of_hasDerivAt {lam : ℕ → ℝ} {n : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic n)) {N0 : ℝ} {M : ℕ → ℝ → ℝ}
    (hODE0 : ∀ t, HasDerivAt (M 0) (-lam 0 * M 0 t) t)
    (hODE : ∀ k < n, ∀ t, HasDerivAt (M (k + 1)) (lam k * M k t - lam (k + 1) * M (k + 1) t) t)
    (hInit0 : M 0 0 = N0) (hInit : ∀ k < n, M (k + 1) 0 = 0) :
    ∀ k ≤ n, ∀ t, M k t = batemanChain lam N0 k t := by
  intro k
  induction k with
  | zero =>
    intro _ t
    refine eq_of_hasDerivAt_linear (f := M 0) (g := batemanChain lam N0 0) (a := fun _ => 0)
      (c := lam 0) (fun s => ?_) (fun s => ?_) ?_ t
    · simpa using hODE0 s
    · simpa using hasDerivAt_batemanChain_zero lam N0 s
    · rw [hInit0, batemanChain_zero_at_zero]
  | succ k ih =>
    intro hk t
    have hprev : ∀ s, M k s = batemanChain lam N0 k s := ih (by omega)
    have hInj : Set.InjOn lam (Set.Iic (k + 1)) := hDistinct.mono (Set.Iic_subset_Iic.mpr hk)
    refine eq_of_hasDerivAt_linear (f := M (k + 1)) (g := batemanChain lam N0 (k + 1))
      (a := fun s => lam k * batemanChain lam N0 k s) (c := lam (k + 1))
      (fun s => ?_) (fun s => ?_) ?_ t
    · have h := hODE k (by omega) s
      rw [hprev s] at h
      exact h
    · exact hasDerivAt_batemanChain_succ hInj N0 s
    · rw [hInit k (by omega), batemanChain_at_zero_of_pos (k := k + 1) (by omega) hInj]

/-- **Branched chain, rate equation.** With branching fractions `br`, the population
`(∏_{i<k+1} br i) N_{k+1}` obeys
`N'_{k+1} = br_k λ_k N^{br}_k − λ_{k+1} N^{br}_{k+1}`. -/
theorem hasDerivAt_batemanBranch_succ {lam : ℕ → ℝ} {k : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic (k + 1))) (br : ℕ → ℝ) (N0 t : ℝ) :
    HasDerivAt (batemanBranch lam br N0 (k + 1))
      (br k * lam k * batemanBranch lam br N0 k t -
        lam (k + 1) * batemanBranch lam br N0 (k + 1) t) t := by
  refine ((hasDerivAt_batemanChain_succ hDistinct N0 t).const_mul
    (∏ i ∈ Finset.range (k + 1), br i)).congr_deriv ?_
  unfold batemanBranch
  rw [Finset.prod_range_succ]
  ring

/-- **Branched chain, initial values.** The parent starts at `N₀` and every daughter at `0`. -/
theorem batemanBranch_at_zero {lam : ℕ → ℝ} {k : ℕ} (hDistinct : Set.InjOn lam (Set.Iic k))
    (br : ℕ → ℝ) (N0 : ℝ) :
    batemanBranch lam br N0 k 0 = if k = 0 then N0 else 0 := by
  unfold batemanBranch
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [batemanChain_zero_at_zero]
  · rw [batemanChain_at_zero_of_pos hk hDistinct, mul_zero, if_neg hk.ne']

end Coelestis.Nuclear
