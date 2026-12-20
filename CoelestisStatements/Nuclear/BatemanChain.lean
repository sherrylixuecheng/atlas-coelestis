import ChemPaperLib.NuclearAndRadiochemistry.DecayChains
import Mathlib.LinearAlgebra.Lagrange

/-!
# Bateman solution of a general serial decay chain (statement)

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
  sorry

/-- The first daughter is FormalChem's `batemanN2` with no daughter at `t = 0`. -/
theorem batemanChain_one (lam : ℕ → ℝ) (N0 t : ℝ) :
    batemanChain lam N0 1 t = batemanN2 (lam 0) (lam 1) N0 0 t := by
  sorry

/-- `N_0(0) = N₀`. -/
theorem batemanChain_zero_at_zero (lam : ℕ → ℝ) (N0 : ℝ) : batemanChain lam N0 0 0 = N0 := by
  sorry

/-- **Partial-fraction identity.** For `k ≥ 1` distinct reals `λ_0, …, λ_k`,
`∑_{j≤k} 1 / ∏_{m≤k, m≠j} (λ_m − λ_j) = 0`. -/
theorem sum_one_div_prod_sub_eq_zero {lam : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hDistinct : Set.InjOn lam (Set.Iic k)) :
    ∑ j ∈ Finset.range (k + 1), 1 / ∏ m ∈ (Finset.range (k + 1)).erase j, (lam m - lam j) = 0 := by
  sorry

/-- **Initial condition of the daughters.** `N_k(0) = 0` for `k ≥ 1`. -/
theorem batemanChain_at_zero_of_pos {lam : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hDistinct : Set.InjOn lam (Set.Iic k)) (N0 : ℝ) : batemanChain lam N0 k 0 = 0 := by
  sorry

/-- **Rate equation of the parent.** `N_0' = −λ_0 N_0`. -/
theorem hasDerivAt_batemanChain_zero (lam : ℕ → ℝ) (N0 t : ℝ) :
    HasDerivAt (batemanChain lam N0 0) (-lam 0 * batemanChain lam N0 0 t) t := by
  sorry

/-- **Rate equation of a daughter.** For distinct `λ_0, …, λ_{k+1}`,
`N_{k+1}' = λ_k N_k − λ_{k+1} N_{k+1}`. -/
theorem hasDerivAt_batemanChain_succ {lam : ℕ → ℝ} {k : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic (k + 1))) (N0 t : ℝ) :
    HasDerivAt (batemanChain lam N0 (k + 1))
      (lam k * batemanChain lam N0 k t - lam (k + 1) * batemanChain lam N0 (k + 1) t) t := by
  sorry

/-- **The Bateman populations solve FormalChem's chain equations** (KN-11 `chainRate`, the
right-hand side of `SerialChain`) for a chain of `n + 1` species indexed by `Fin (n + 1)`. -/
theorem hasDerivAt_batemanChain_chainRate {lam : ℕ → ℝ} {n : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic n)) (N0 : ℝ) (k : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (batemanChain lam N0 k)
      (chainRate (fun i : Fin (n + 1) => lam i) (fun i : Fin (n + 1) => batemanChain lam N0 i)
        k t) t := by
  sorry

/-- **Uniqueness.** Any family `M` that satisfies the chain rate equations and the initial
conditions `M_0(0) = N₀`, `M_k(0) = 0` (`1 ≤ k ≤ n`) for all real times equals the Bateman
closed form on species `0, …, n`, provided `λ_0, …, λ_n` are distinct. -/
theorem eq_batemanChain_of_hasDerivAt {lam : ℕ → ℝ} {n : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic n)) {N0 : ℝ} {M : ℕ → ℝ → ℝ}
    (hODE0 : ∀ t, HasDerivAt (M 0) (-lam 0 * M 0 t) t)
    (hODE : ∀ k < n, ∀ t, HasDerivAt (M (k + 1)) (lam k * M k t - lam (k + 1) * M (k + 1) t) t)
    (hInit0 : M 0 0 = N0) (hInit : ∀ k < n, M (k + 1) 0 = 0) :
    ∀ k ≤ n, ∀ t, M k t = batemanChain lam N0 k t := by
  sorry

/-- **Branched chain, rate equation.** With branching fractions `br`, the population
`(∏_{i<k+1} br i) N_{k+1}` obeys
`N'_{k+1} = br_k λ_k N^{br}_k − λ_{k+1} N^{br}_{k+1}`. -/
theorem hasDerivAt_batemanBranch_succ {lam : ℕ → ℝ} {k : ℕ}
    (hDistinct : Set.InjOn lam (Set.Iic (k + 1))) (br : ℕ → ℝ) (N0 t : ℝ) :
    HasDerivAt (batemanBranch lam br N0 (k + 1))
      (br k * lam k * batemanBranch lam br N0 k t -
        lam (k + 1) * batemanBranch lam br N0 (k + 1) t) t := by
  sorry

/-- **Branched chain, initial values.** The parent starts at `N₀` and every daughter at `0`. -/
theorem batemanBranch_at_zero {lam : ℕ → ℝ} {k : ℕ} (hDistinct : Set.InjOn lam (Set.Iic k))
    (br : ℕ → ℝ) (N0 : ℝ) :
    batemanBranch lam br N0 k 0 = if k = 0 then N0 else 0 := by
  sorry

end Coelestis.Nuclear
