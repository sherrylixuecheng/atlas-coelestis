import Mathlib
import CoelestisStatements.Embedding.DMFTSecondOrderLocality

/-!
# EM-11 · Shell count on the hypercubic lattice

EM-11.1 and EM-11.2 (`Embedding.DMFTSecondOrderLocality`) assume that the shell of sites at
distance `r` from a fixed site in dimension `D` has at most `K D^r` sites (`hCount`). This
module derives that bound for the hypercubic lattice `ℤ^D` with the lattice (ℓ¹, hopping)
distance, with `K = 2^r`, and restates the two second-order results with only the propagator
bound `hLines` as hypothesis.

Setting. The shell around the origin is `{x ∈ ℤ^D : Σᵢ |xᵢ| = r}` (`hypercubicShell D r`);
by translation invariance of the lattice this is the shell around any site. A site at distance
`r` is the endpoint of a walk of `r` nearest-neighbour steps, each step a choice of a direction
`i ∈ Fin D` and a sign. The walk map is onto the shell, so the shell has at most `(2D)^r`
sites (`hypercubicShell_card_le`). With `D = d + 1` this is `hCount` with `K = 2^r`.

Proof sketch. Induction on `r`: a nonzero site has a nonzero coordinate; one step towards the
origin along it lowers the ℓ¹ norm by one.

Not covered: the propagator bound `|G_{0x}| ≤ C D^{-r/2}` for the scaled hopping
`t*/√(2D)` (the remaining hypothesis `hLines`), the sum over all shells and higher skeleton
orders.

Catalogue: EM-11 (discharges `hCount` of EM-11.1/EM-11.2). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter
open scoped Topology

/-- The ℓ¹ shell of radius `r` around the origin of the hypercubic lattice `ℤ^D`: the sites
at lattice (nearest-neighbour hopping) distance exactly `r`. -/
def hypercubicShell (D r : ℕ) : Finset (Fin D → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r).filter fun x => ∑ i, |x i| = (r : ℤ)

/-- **Shell count.** The ℓ¹ shell of radius `r` in `ℤ^D` has at most `(2D)^r` sites. -/
theorem hypercubicShell_card_le (D r : ℕ) : (hypercubicShell D r).card ≤ (2 * D) ^ r := by
  sorry

/-- **EM-11 shell hypothesis, derived.** For `D = d + 1` the hypercubic shell satisfies the
bound `hCount` of EM-11.1 with `K = 2^r`. -/
theorem hypercubicShell_card_le_real (d r : ℕ) :
    ((hypercubicShell (d + 1) r).card : ℝ) ≤ 2 ^ r * ((d : ℝ) + 1) ^ r := by
  sorry

/-- **EM-11.1 on the hypercubic lattice.** On the ℓ¹ shell of radius `r` in `ℤ^(d+1)`, under
the propagator bound alone, the summed absolute second-order term is at most
`‖U‖² 2^r C³ / (√(d+1))^r`. -/
theorem hubbardSecondOrder_hypercubic_shell_bound (d r : ℕ) (U C : ℝ)
    (forwardSame forwardOpp reverseOpp : (Fin (d + 1) → ℤ) → ℂ)
    (hLineConst : 0 ≤ C)
    (hLines : ∀ j ∈ hypercubicShell (d + 1) r,
      ‖forwardSame j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖forwardOpp j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖reverseOpp j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r) :
    ∑ j ∈ hypercubicShell (d + 1) r,
        ‖hubbardSecondOrderTerm U (forwardSame j) (forwardOpp j) (reverseOpp j)‖
      ≤ ‖U‖ ^ 2 * 2 ^ r * C ^ 3 / (Real.sqrt ((d : ℝ) + 1)) ^ r := by
  sorry

/-- **EM-11.2 on the hypercubic lattice.** At fixed positive distance `r`, the summed absolute
second-order term on the ℓ¹ shell of `ℤ^(d+1)` tends to zero as `d → ∞`, under the uniform
propagator bound alone. -/
theorem hubbardSecondOrder_hypercubic_shell_tendsto_zero (r : ℕ) (hr : 0 < r) (U C : ℝ)
    (forwardSame forwardOpp reverseOpp : (d : ℕ) → (Fin (d + 1) → ℤ) → ℂ)
    (hLineConst : 0 ≤ C)
    (hLines : ∀ d j, j ∈ hypercubicShell (d + 1) r →
      ‖forwardSame d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖forwardOpp d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖reverseOpp d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r) :
    Tendsto (fun d : ℕ =>
      ∑ j ∈ hypercubicShell (d + 1) r,
        ‖hubbardSecondOrderTerm U (forwardSame d j) (forwardOpp d j) (reverseOpp d j)‖)
      atTop (𝓝 0) := by
  sorry

end Coelestis.Embedding
