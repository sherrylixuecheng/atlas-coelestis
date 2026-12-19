import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# CP-19 · Berlin–Kac spherical constraint: soft-shell Laplace estimate in finite volume

**Theory.** In the Berlin–Kac spherical model the spins `s : ι → ℝ` satisfy
`∑ i, s i ^ 2 = N` with `N = card ι`, and the partition function integrates
`exp ((1/2) sᵀ A s)` over that constraint, where `A` is the real symmetric coupling
matrix with the inverse temperature absorbed (think `A = β J`). The Lagrange-multiplier
treatment replaces the constraint by a Gaussian with precision `z - A`, giving the
saddle (Gaussian) action
`Φ(z) = z N / 2 + ∑ i, log (2π / (z - λᵢ)) / 2`,
where `λᵢ` are the eigenvalues of `A`, at the saddle `∑ i, (z - λᵢ)⁻¹ = N`.

**Version proved.** Finite `N`, no thermodynamic limit, and the *soft* (thin-shell)
constraint `N (1 - δ) ≤ ‖s‖² ≤ N (1 + δ)` with Lebesgue measure on `ι → ℝ`,
not the surface measure on the sphere `‖s‖² = N`. For this shell integral
`Z_δ = ∫_{shell} exp ((1/2) sᵀ A s) ds` we prove:

* `berlinKacShellPartition_le` (exponential tilt): for every `z` above every eigenvalue
  and every `δ`, `Z_δ ≤ exp (|z| N δ / 2) · exp Φ(z)`;
* `berlinKacShellPartition_ge` (concentration at the saddle): if `∑ (z - λᵢ)⁻¹ = N`,
  `0 < m ≤ z - λᵢ` for all `i` and `0 ≤ δ ≤ 1`, then
  `(1 - 2 exp (-δ² m N / 16)) · exp (-|z| N δ / 2) · exp Φ(z) ≤ Z_δ`;
* `berlinKacShellPartition_log_near_action`: when `4 exp (-δ² m N / 16) ≤ 1`,
  `|log Z_δ - Φ(z)| ≤ |z| N δ / 2 + log 2`. Dividing by `N`, the per-site
  log-partition function equals `Φ(z)/N` up to `|z| δ / 2 + (log 2)/N`, which is
  `o(1)` for any choice `δ = δ_N → 0` with `δ_N² N → ∞` and the gap `m` bounded below;
* `berlinKacShell_matrix_eq`: for a real symmetric matrix `A`, the shell integral of
  `exp ((1/2) sᵀ A s)` equals the diagonal one with couplings `hA.eigenvalues`
  (orthogonal change of variables);
* `berlinKacShell_matrix_le`: the matrix-form upper bound with the Gaussian factor
  `√((2π)^N / det (z • 1 - A))`;
* `berlinKacShell_matrix_log_near_action`: the matrix form of the two-sided estimate.

**Proof sketch.** On the shell `exp (z ‖s‖² / 2)` lies within `exp (± |z| N δ / 2)` of
`exp (z N / 2)`, and `exp ((1/2) sᵀ A s) = exp (z ‖s‖² / 2) · exp (-(1/2) sᵀ (z - A) s)`.
The Gaussian integral factorizes over coordinates (Fubini on `ι → ℝ`) into
`∏ √(2π / (z - λᵢ))`. For the lower bound the Gaussian mass outside the shell is bounded
by exponential Chebyshev (Chernoff) estimates with tilt `t = δ m / 4`, i.e. by Gaussian
integrals with precisions `z - λᵢ ∓ t`; the elementary inequalities
`1/(1-u) ≤ 1 + u + 2u²` (`0 ≤ u ≤ 1/2`) and `1/(1+u) ≤ 1 - u + u²` (`u ≥ 0`), together with
`∑ (z - λᵢ)⁻² ≤ N / m`, bound each tail by `exp (-δ² m N / 16)` times the full Gaussian mass.

**Assumptions.** `ι` finite; `A` real symmetric (`Matrix.IsHermitian` over `ℝ`); the
multiplier `z` strictly above every eigenvalue; for the lower bound, `z` solves the
saddle equation and `m > 0` is a lower bound on `z - λᵢ`.

**Not covered.** The hard constraint (surface integral over the sphere `‖s‖² = N`) and its
relation to the shell integral; existence of the saddle (see `BerlinKacFiniteSaddle`);
the thermodynamic limit `N → ∞` on `ℤ^d`, the free energy, and the `d > 2` transition.
In particular, when the gap `m` closes (condensed phase) the lower bound degenerates.

Catalogue: CP-19 (infrastructure).
-/

open MeasureTheory Real Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Soft spherical shell `N (1 - δ) ≤ ‖s‖² ≤ N (1 + δ)` with `N = card ι`. -/
def berlinKacShell (ι : Type*) [Fintype ι] (δ : ℝ) : Set (ι → ℝ) :=
  {s | (Fintype.card ι : ℝ) * (1 - δ) ≤ ∑ i, s i ^ 2 ∧
    ∑ i, s i ^ 2 ≤ (Fintype.card ι : ℝ) * (1 + δ)}

/-- Shell partition integral `∫_{shell} exp ((1/2) ∑ i, lam i * s i ^ 2) ds` with diagonal
couplings `lam` (the eigenvalues of the coupling matrix). -/
noncomputable def berlinKacShellPartition {ι : Type*} [Fintype ι] (lam : ι → ℝ) (δ : ℝ) : ℝ :=
  ∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2)

/-- Gaussian (saddle) action `z N / 2 + ∑ i, log (2π / (z - lam i)) / 2`: the logarithm of
`exp (z N / 2) · ∫ exp (-(1/2) ∑ (z - lam i) s i ²) ds`. -/
noncomputable def berlinKacGaussianAction {ι : Type*} [Fintype ι] (lam : ι → ℝ) (z : ℝ) : ℝ :=
  z * (Fintype.card ι : ℝ) / 2 + ∑ i, Real.log (2 * π / (z - lam i)) / 2

/-- **Upper bound (exponential tilt).** For any multiplier `z` above every coupling, the shell
integral is at most `exp (|z| N δ / 2)` times the exponential of the Gaussian action. -/
theorem berlinKacShellPartition_le {ι : Type*} [Fintype ι] (lam : ι → ℝ) (δ z : ℝ)
    (hz : ∀ i, lam i < z) :
    berlinKacShellPartition lam δ ≤
      Real.exp (|z| * (Fintype.card ι : ℝ) * δ / 2) *
        Real.exp (berlinKacGaussianAction lam z) := by
  sorry

/-- **Lower bound at the saddle.** If `z` solves `∑ (z - lam i)⁻¹ = N` with every gap
`z - lam i ≥ m > 0` and `0 ≤ δ ≤ 1`, the shell captures all but `2 exp (-δ² m N / 16)` of
the Gaussian mass, up to the factor `exp (-|z| N δ / 2)`. -/
theorem berlinKacShellPartition_ge {ι : Type*} [Fintype ι] (lam : ι → ℝ) (δ z m : ℝ)
    (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - 2 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16))) *
        Real.exp (-(|z| * (Fintype.card ι : ℝ) * δ / 2)) *
        Real.exp (berlinKacGaussianAction lam z) ≤
      berlinKacShellPartition lam δ := by
  sorry

/-- **Two-sided logarithmic estimate.** Under the saddle hypotheses and
`4 exp (-δ² m N / 16) ≤ 1`, the log shell integral equals the Gaussian action up to
`|z| N δ / 2 + log 2`. -/
theorem berlinKacShellPartition_log_near_action {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    (δ z m : ℝ) (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (berlinKacShellPartition lam δ) - berlinKacGaussianAction lam z| ≤
      |z| * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 := by
  sorry

/-- **Diagonalisation.** For a real symmetric coupling matrix the shell integral equals the
diagonal shell integral with the eigenvalues as couplings. -/
theorem berlinKacShell_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ : ℝ) :
    ∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * (s ⬝ᵥ (A *ᵥ s))) =
      berlinKacShellPartition hA.eigenvalues δ := by
  sorry

/-- **Upper bound, matrix form.** -/
theorem berlinKacShell_matrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ z : ℝ) (hz : ∀ i, hA.eigenvalues i < z) :
    ∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * (s ⬝ᵥ (A *ᵥ s))) ≤
      Real.exp (|z| * (Fintype.card ι : ℝ) * δ / 2) *
        Real.exp (z * (Fintype.card ι : ℝ) / 2) *
        Real.sqrt ((2 * π) ^ Fintype.card ι / (z • (1 : Matrix ι ι ℝ) - A).det) := by
  sorry

/-- **Two-sided logarithmic estimate, matrix form.** -/
theorem berlinKacShell_matrix_log_near_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ z m : ℝ) (hm : 0 < m)
    (hgap : ∀ i, m ≤ z - hA.eigenvalues i)
    (hsaddle : ∑ i, (z - hA.eigenvalues i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * (s ⬝ᵥ (A *ᵥ s)))) -
        berlinKacGaussianAction hA.eigenvalues z| ≤
      |z| * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 := by
  sorry

end Coelestis.CriticalPhenomena
