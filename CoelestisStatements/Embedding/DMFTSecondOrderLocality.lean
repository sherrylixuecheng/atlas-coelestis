import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# EM-11 · Second-order self-energy shell suppression

For the two-vertex Hubbard skeleton contribution at a fixed imaginary-time difference, hold one
external site fixed. Each term contains two forward propagators and one reverse propagator.
Assume each of the three lines on a fixed-distance shell satisfies a uniform bound
`C / (sqrt D)^r` and that the finite shell contains at most `K * D^r` sites. Here the dimension
`D = d + 1` is positive. The sum of magnitudes over the shell is at most
`‖U‖² * K * C³ / (sqrt D)^r` and tends to zero for fixed `r > 0`.

Multiply the three line bounds, sum over the shell, and cancel the squared denominator against
the shell growth. The limit follows from divergence of the remaining denominator.

This is the fixed-shell power counting of Georges, Kotliar, Krauth and Rozenberg
(1996, doi:10.1103/RevModPhys.68.13, §III.B and Fig. 2), specialized to the two-vertex term.
The propagator and shell-size bounds are hypotheses. The lattice, the derivation from hopping,
the sum over all shells, and higher skeleton orders are outside the statement.
-/

namespace Coelestis.Embedding

open Filter
open scoped Topology

/-- Imaginary-time two-vertex self-energy factor for an on-site interaction. Its three line
arguments are `Gᵢⱼ,σ(τ)`, `Gᵢⱼ,−σ(τ)`, and `Gⱼᵢ,−σ(−τ)`. At particle-hole symmetry
with identical local spin propagators this sign convention reduces to the cubic term in Eq. (157)
of the review. -/
def hubbardSecondOrderTerm (U : ℝ) (forwardSame forwardOpp reverseOpp : ℂ) : ℂ :=
  -((U : ℂ) ^ 2) * forwardSame * forwardOpp * reverseOpp

/-- **EM-11.1.** The sum of absolute second-order terms in a finite shell retains one inverse
power of the distance-dependent scale after accounting for the shell size. -/
theorem hubbardSecondOrder_shell_bound {Site : Type*} (shell : Finset Site)
    (d r : ℕ) (U C K : ℝ) (forwardSame forwardOpp reverseOpp : Site → ℂ)
    (hLineConst : 0 ≤ C)
    (hCount : (shell.card : ℝ) ≤ K * ((d : ℝ) + 1) ^ r)
    (hLines : ∀ j ∈ shell,
      ‖forwardSame j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖forwardOpp j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖reverseOpp j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r) :
    ∑ j ∈ shell, ‖hubbardSecondOrderTerm U (forwardSame j) (forwardOpp j) (reverseOpp j)‖
      ≤ ‖U‖ ^ 2 * K * C ^ 3 / (Real.sqrt ((d : ℝ) + 1)) ^ r := by
  sorry

/-- **EM-11.2.** At any fixed positive shell distance the summed absolute second-order
contribution tends to zero. The site types and shells may vary with the dimension. -/
theorem hubbardSecondOrder_shell_tendsto_zero {Site : ℕ → Type*}
    (shell : (d : ℕ) → Finset (Site d)) (r : ℕ) (hr : 0 < r) (U C K : ℝ)
    (forwardSame forwardOpp reverseOpp : (d : ℕ) → Site d → ℂ)
    (hLineConst : 0 ≤ C)
    (hCount : ∀ d, ((shell d).card : ℝ) ≤ K * ((d : ℝ) + 1) ^ r)
    (hLines : ∀ d j, j ∈ shell d →
      ‖forwardSame d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖forwardOpp d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖reverseOpp d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r) :
    Tendsto (fun d : ℕ =>
      ∑ j ∈ shell d, ‖hubbardSecondOrderTerm U (forwardSame d j) (forwardOpp d j) (reverseOpp d j)‖)
      atTop (𝓝 0) := by
  sorry

end Coelestis.Embedding
