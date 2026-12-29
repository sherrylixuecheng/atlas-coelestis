import CoelestisStatements.CriticalPhenomena.IsingParitySector
import CoelestisStatements.CriticalPhenomena.IsingUniformStripError
import CoelestisStatements.CriticalPhenomena.OnsagerIsingLimit

/-!
# CP-05 · Even-sector growth and the positive transfer rate

For a periodic row of width `w + 1` at zero field, compare the projected
trace with the full trace by positivity and a uniform column ratio. For
positive isotropic coupling, the all-plus sign choice maximizes the even
sign sum of Kastening (2002), equations (37), (46) and (48). The identity
of that sum with the projected trace is a separate spectral hypothesis.
-/

set_option autoImplicit false
open Matrix Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- Trace of the transfer power composed with the even spin-flip projector. -/
noncomputable def isingEvenTrace (w : ℕ) (K : ℝ) (n : ℕ) : ℝ :=
  ∑ a, ((isingTorusTransfer w K ^ n) *ᵥ
    (isingEvenProjector (fun b => if b = a then 1 else 0))) a

/-- The all-plus log rate at the half-integer momenta. -/
noncomputable def isingEvenLogRate (w : ℕ) (K : ℝ) : ℝ :=
  ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
      onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))

/-- Each subset records the negative signs. The transfer normalization
is included once per row, and the empty subset gives the all-plus term. -/
noncomputable def isingEvenSignSum (w : ℕ) (K : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ (Finset.range (w + 1)).powerset.filter (fun s => Even s.card),
    Real.exp (((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        (if j ∈ s then -1 else 1) *
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) ^ n

theorem ising_even_trace_comparison (w : ℕ) (K : ℝ) (h : ℕ) :
    Matrix.trace (isingTorusTransfer w K ^ (h + 1)) ≤ 2 * isingEvenTrace w K (h + 1) ∧
    isingEvenTrace w K (h + 1) ≤ (1 + Real.exp (2 * |K| * ((w : ℝ) + 1))) *
      Matrix.trace (isingTorusTransfer w K ^ (h + 1)) := by
  sorry

theorem ising_even_sign_sum_bounds (K : ℝ) (hK : 0 < K) (w h : ℕ) :
    Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenSignSum w K (h + 1) ∧
    isingEvenSignSum w K (h + 1) ≤ (2 : ℝ) ^ (w + 1) * Real.exp (isingEvenLogRate w K) ^ (h + 1) := by
  sorry

theorem ising_even_bounds_of_sign_sum (K : ℝ) (hK : 0 < K) (w : ℕ)
    (hs : ∀ h : ℕ, isingEvenTrace w K (h + 1) = isingEvenSignSum w K (h + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenTrace w K (h + 1) ∧
      isingEvenTrace w K (h + 1) ≤ C * Real.exp (isingEvenLogRate w K) ^ (h + 1) := by
  sorry

theorem ising_log_perron_of_even_bounds (K : ℝ) (w : ℕ) (r : ℝ)
    (v : (Fin (w + 1) → Bool) → ℝ) (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTorusTransfer w K *ᵥ v = r • v)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenTrace w K (h + 1) ∧
      isingEvenTrace w K (h + 1) ≤ C * Real.exp (isingEvenLogRate w K) ^ (h + 1)) :
    Real.log r = isingEvenLogRate w K := by
  sorry

theorem ising_even_rate (K : ℝ) (w : ℕ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenTrace w K (h + 1) ∧
      isingEvenTrace w K (h + 1) ≤ C * Real.exp (isingEvenLogRate w K) ^ (h + 1)) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Real.log r = isingEvenLogRate w K := by
  sorry

theorem ising_even_rate_of_sign_sum (K : ℝ) (hK : 0 < K) (w : ℕ)
    (hs : ∀ h : ℕ, isingEvenTrace w K (h + 1) = isingEvenSignSum w K (h + 1)) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Real.log r = isingEvenLogRate w K := by
  sorry

end Coelestis.CriticalPhenomena
