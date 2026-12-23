import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Basic

/-!
# PP-35 · Parity of the index entering the ordinary SU(2) anomaly

The highest-weight label `n = 2j` denotes the isospin-`j` multiplet, whose
doubled Cartan weights are `n, n - 2, ..., -n`. The quadratic index is normalized
to 1 on the doublet. Its parity has period four by Vandermonde's identity.

For a finite collection of left-handed Weyl multiplets, the sign from the
ordinary anomaly is modeled by independent factors `(-1)^index`. The relation
between this sign and the four-dimensional fermion measure is an external
physical input. The `π₄(SU(2))` computation, spectral flow, the five-dimensional
mod-two index theorem, and the anomaly on non-spin manifolds are outside this
model.
-/

namespace Coelestis.ParticlePhysics

open scoped BigOperators

/-- Quadratic index on the spin-`n/2` label, normalized to 1 on the doublet. -/
def su2QuadraticIndex (n : ℕ) : ℕ := (n + 2).choose 3

/-- The doubled Cartan weights have squared sum twice the doublet-normalized index. -/
theorem su2QuadraticIndex_weight_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((n : ℤ) - 2 * (k : ℤ)) ^ 2) =
      2 * (su2QuadraticIndex n : ℤ) := by
  sorry

/-- The index is odd precisely in the isospins `2r + 1/2`. -/
theorem su2QuadraticIndex_odd_iff (n : ℕ) :
    Odd (su2QuadraticIndex n) ↔ n % 4 = 1 := by
  sorry

/-- The modeled product of sign factors is trivial precisely when the number of
multiplets of isospin `2r + 1/2` is even, counting each species separately. -/
theorem su2_anomaly_sign_eq_one_iff {ι : Type*} (s : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ s, (-1 : ℤ) ^ su2QuadraticIndex (n i)) = 1 ↔
      Even (s.filter (fun i => n i % 4 = 1)).card := by
  sorry

/-- With doublets alone, invariance of the modeled fermion sign requires an even count. -/
theorem su2_doublet_sign_eq_one_iff (count : ℕ) :
    (∏ _i ∈ Finset.range count, (-1 : ℤ) ^ su2QuadraticIndex 1) = 1 ↔ Even count := by
  sorry

end Coelestis.ParticlePhysics
