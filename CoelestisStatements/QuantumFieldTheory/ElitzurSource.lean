import CoelestisStatements.QuantumFieldTheory.FiniteElitzur
import Mathlib

/-!
# QF-29 · Uniform removal of a local gauge-breaking source

For finite groups, the variation of the log weight along a single-site
orbit controls a bounded orbit-mean-zero observable independently of volume.
The extensive source itself need not be bounded. The local variation and
observable bound must hold uniformly to take the simultaneous limit.
-/

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory

variable {G : Type*} [Group G] [Fintype G]

/-- Uniform source estimate for a finite system with log weight L. -/
theorem elitzur_source_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MulAction G Ω]
    (L A : Ω → ℝ) (M δ : ℝ) (hδ : 0 ≤ δ)
    (hL : ∀ (g : G) x, |L (g • x) - L x| ≤ δ)
    (hA : ∀ x, |A x| ≤ M) (hz : ∀ x, localGaugeAverage G A x = 0) :
    |finiteGaugeExpectation (fun x => Real.exp (L x)) A| ≤ (Real.exp δ - 1) * M := by
  sorry

/-- Along any sequence of finite volumes with common orbit bounds. -/
theorem elitzur_source_limit (Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    [∀ n, MulAction G (Ω n)] (L A : ∀ n, Ω n → ℝ) (M : ℝ) (δ : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hL : ∀ n (g : G) x, |L n (g • x) - L n x| ≤ δ n)
    (hA : ∀ n x, |A n x| ≤ M) (hz : ∀ n x, localGaugeAverage G (A n) x = 0) :
    Tendsto (fun n => finiteGaugeExpectation (fun x => Real.exp (L n x)) (A n)) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
