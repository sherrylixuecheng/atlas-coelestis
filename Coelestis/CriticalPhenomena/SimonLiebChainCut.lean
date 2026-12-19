import Mathlib

/-!
# CP-21 · Exact Simon cut factorization on a zero-field chain

Normalize each single bond between ±1 spins. A bond transmits the spin
observable with its single-bond correlation as eigenvalue. Composing
the finite kernels multiplies the transmission coefficients, so
splitting at any intervening site gives exact Simon factorization.
This derives the cut on a chain from its Gibbs transition factors.
The higher-dimensional graph inequality, where a cut has many sites,
requires a separate argument.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- Ising spin value indexed by a Boolean. -/
def simonChainSpin (s : Bool) : ℝ := if s then 1 else -1

/-- Normalized zero-field single-bond transition of assigned correlation `ρ`. -/
noncomputable def simonChainBond (ρ : ℝ) (s t : Bool) : ℝ :=
  (1 + ρ * simonChainSpin s * simonChainSpin t) / 2

/-- Transfer of the end spin through a sequence of normalized bonds. -/
noncomputable def simonChainEndSpin : List ℝ → Bool → ℝ
  | [], s => simonChainSpin s
  | ρ :: rest, s => ∑ t : Bool, simonChainBond ρ s t * simonChainEndSpin rest t

/-- The end-to-end correlation at zero field, averaging the initial spin uniformly. -/
noncomputable def simonChainCorrelation (bonds : List ℝ) : ℝ :=
  (∑ s : Bool, simonChainSpin s * simonChainEndSpin bonds s) / 2

/-- Exact Gibbs single-bond normalization for the chosen transmission parameter. -/
theorem simon_chain_bond_gibbs (K : ℝ) (s t : Bool) :
    simonChainBond ((Real.exp K - Real.exp (-K)) / (Real.exp K + Real.exp (-K))) s t =
      Real.exp (K * simonChainSpin s * simonChainSpin t) / (Real.exp K + Real.exp (-K)) := by
  have hp : Real.exp K + Real.exp (-K) ≠ 0 := by positivity
  cases s <;> cases t <;>
    simp only [simonChainBond, simonChainSpin, Bool.false_eq_true, if_false, if_true, mul_one,
      mul_neg, neg_mul, neg_neg]
  all_goals field_simp [hp] <;> ring

/-- Repeated transfer gives the product correlation of the bond responses. -/
theorem simon_chain_correlation_product (bonds : List ℝ) :
    simonChainCorrelation bonds = bonds.prod := by
  have hstep (ρ : ℝ) (s : Bool) :
      (∑ t : Bool, simonChainBond ρ s t * simonChainSpin t) = ρ * simonChainSpin s := by
    cases s <;> simp [Fintype.sum_bool, simonChainBond, simonChainSpin] <;> ring
  have hEnd (s : Bool) : simonChainEndSpin bonds s = bonds.prod * simonChainSpin s := by
    induction bonds generalizing s with
    | nil => simp [simonChainEndSpin]
    | cons ρ rest ih =>
      simp only [simonChainEndSpin, List.prod_cons, ih]
      calc
        _ = rest.prod * (∑ t : Bool, simonChainBond ρ s t * simonChainSpin t) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hstep]; ring
  simp [simonChainCorrelation, Fintype.sum_bool, hEnd, simonChainSpin]
  <;> ring

/-- The Simon inequality is an equality for a one-site separator on the chain. -/
theorem simon_chain_cut (left right : List ℝ) :
    simonChainCorrelation (left ++ right) =
      simonChainCorrelation left * simonChainCorrelation right := by
  rw [simon_chain_correlation_product, simon_chain_correlation_product,
    simon_chain_correlation_product, List.prod_append]

end Coelestis.CriticalPhenomena
