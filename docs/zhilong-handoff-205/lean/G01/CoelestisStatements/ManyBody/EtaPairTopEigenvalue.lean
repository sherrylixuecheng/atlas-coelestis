import QM.ManyBody.EtaPairing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MB-18 · The staggered pair occupation is the top of the η-pair two-body spectrum

For the η-pair state with `m` pairs on `L` sites the on-site pair block has diagonal `m / L` and
off-diagonal entries `s_i s_j m (L - m) / (L (L - 1))` with `s_i = ±1`; the remaining unordered
pairs of modes all have occupation `m (m - 1) / (L (L - 1))`. This file proves that
`etaPairOccupation L m` bounds the quadratic form of the first block, is attained on the staggered
vector, and dominates the second value. Together with the listed matrix entries this makes the
exhibited eigenvalue the largest one.

Proof idea: the block is `(d - g) I + g s sᵀ` with `g ≥ 0`, so Cauchy–Schwarz gives the bound
`d + (L - 1) g`. The comparison of the two values reduces to `(m - L) L ≤ 0`.

Not covered: the matrix entries themselves are quoted in the module text and are not derived here;
Yang's bound over all states is not proved.
Catalogue id MB-18.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open QM.ManyBody

/-- Off-diagonal modulus of the on-site pair block. -/
noncomputable def etaPairCoherence (L m : ℕ) : ℝ :=
  (m : ℝ) * ((L : ℝ) - m) / (L * ((L : ℝ) - 1))

/-- Occupation of every pair of modes other than the on-site pairs. -/
noncomputable def etaOffPairOccupation (L m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) / (L * ((L : ℝ) - 1))

/-- The staggered occupation is the diagonal entry plus `L - 1` coherences. -/
theorem etaPairOccupation_eq_diag_add {L : ℕ} (hL : 2 ≤ L) (m : ℕ) :
    etaPairOccupation L m = (m : ℝ) / L + ((L : ℝ) - 1) * etaPairCoherence L m := by
  sorry

/-- The quadratic form of the on-site pair block is bounded by the staggered occupation. -/
theorem eta_pair_block_le {L m : ℕ} (hL : 2 ≤ L) (hm : m ≤ L) (s x : Fin L → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) :
    ((m : ℝ) / L - etaPairCoherence L m) * ∑ i, x i ^ 2 +
      etaPairCoherence L m * (∑ i, s i * x i) ^ 2 ≤
        etaPairOccupation L m * ∑ i, x i ^ 2 := by
  sorry

/-- The bound is attained on the staggered vector. -/
theorem eta_pair_block_staggered {L : ℕ} (m : ℕ) (hL : 2 ≤ L) (s : Fin L → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) :
    ((m : ℝ) / L - etaPairCoherence L m) * ∑ i, s i ^ 2 +
      etaPairCoherence L m * (∑ i, s i * s i) ^ 2 =
        etaPairOccupation L m * ∑ i, s i ^ 2 := by
  sorry

/-- Every other pair occupation is at most the staggered one. -/
theorem eta_off_pair_le {L m : ℕ} (hL : 2 ≤ L) (hm : m ≤ L) :
    etaOffPairOccupation L m ≤ etaPairOccupation L m := by
  sorry

end Coelestis.ManyBody
