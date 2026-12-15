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
  let s := (Real.sqrt ((d : ℝ) + 1)) ^ r
  have hs : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = ((d : ℝ) + 1) ^ r := by
    dsimp only [s]
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  have hLineBound : 0 ≤ C / s := div_nonneg hLineConst hs.le
  calc
    _ ≤ ∑ _j ∈ shell, ‖U‖ ^ 2 * ((C / s) ^ 3) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hSame, hForward, hReverse⟩ := hLines j hj
      rw [hubbardSecondOrderTerm, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real]
      rw [show ‖U‖ ^ 2 * (C / s) ^ 3 =
        ‖U‖ ^ 2 * (C / s) * (C / s) * (C / s) by ring]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hSame (sq_nonneg _)) hForward
          (norm_nonneg _) (mul_nonneg (sq_nonneg _) hLineBound))
        hReverse (norm_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) hLineBound) hLineBound)
    _ = (shell.card : ℝ) * (‖U‖ ^ 2 * ((C / s) ^ 3)) := by simp
    _ ≤ (K * ((d : ℝ) + 1) ^ r) * (‖U‖ ^ 2 * ((C / s) ^ 3)) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = _ := by
      rw [← hs_sq]
      change K * s ^ 2 * (‖U‖ ^ 2 * (C / s) ^ 3) = ‖U‖ ^ 2 * K * C ^ 3 / s
      field_simp [hs.ne']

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
  have hDim : Tendsto (fun d : ℕ => (d : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1) tendsto_natCast_atTop_atTop
  have hScale : Tendsto (fun d : ℕ => (Real.sqrt ((d : ℝ) + 1)) ^ r) atTop atTop :=
    (tendsto_pow_atTop hr.ne').comp (Real.tendsto_sqrt_atTop.comp hDim)
  refine squeeze_zero (fun d => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := ‖U‖ ^ 2 * K * C ^ 3)).div_atTop hScale)
  intro d
  exact hubbardSecondOrder_shell_bound (shell d) d r U C K
    (forwardSame d) (forwardOpp d) (reverseOpp d) hLineConst (hCount d) (hLines d)

end Coelestis.Embedding
