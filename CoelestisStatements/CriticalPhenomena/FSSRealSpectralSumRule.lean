import CoelestisStatements.CriticalPhenomena.FSSFourierInfrared

/-!
# CP-105 · Real spectral sum rule on the periodic box

The oriented-bond form on the real site space admits an orthonormal eigenbasis.
Its spectrum counts every Fourier momentum with multiplicity, including the
self-inverse momenta. The proof compares the two Parseval identities through
the squared cosine and sine overlaps. For an even nonzero side length, a finite
nonzero single-site measure, measurable unit spins and positive inverse
temperature, the real positive modes obey the infrared bound. Subtracting their
total weight leaves the zero-mode second moment. This is a finite-volume result.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory WithLp
open scoped InnerProductSpace
namespace Coelestis.CriticalPhenomena

variable {d L : ℕ} [NeZero L]

/-- The oriented-bond form has a real orthonormal eigenbasis. -/
theorem fssRealEigenbasis_exists :
    ∃ (b : OrthonormalBasis (Fin (Fintype.card (Fin d → ZMod L))) ℝ
        (EuclideanSpace ℝ (Fin d → ZMod L))) (gap : Fin (Fintype.card (Fin d → ZMod L)) → ℝ),
      ∀ i (v : (Fin d → ZMod L) → ℝ),
        (∑ e : fssFITorusBond d L, (b i e.1.2 - b i e.1.1) * (v e.1.2 - v e.1.1)) =
          gap i * ∑ x, b i x * v x := by
  sorry

variable {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d → ZMod L))) (gap : ι → ℝ)
    (hMode : ∀ i (v : (Fin d → ZMod L) → ℝ),
      (∑ e : fssFITorusBond d L, (b i e.1.2 - b i e.1.1) * (v e.1.2 - v e.1.1)) =
        gap i * ∑ x, b i x * v x)

include hMode in
/-- The real and complex spectra agree with multiplicity, for every weight function. -/
theorem fssRealSpectralSum (weight : ℝ → ℝ) :
    ∑ i, weight (gap i) = ∑ p : Fin d → ZMod L, weight (fssFIEigenvalue p) := by
  sorry

include hMode in
/-- For a unit real eigenmode the factor of volume in the unnormalised Fourier
bound disappears. The inverse temperature factor is exactly 2/β. -/
theorem fssRealModeSecondMoment_le (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (k : Fin N) (i : ι) (hi : 0 < gap i) :
    (∫ ω, (∑ x, b i x * σ (ω x) k) ^ 2
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤ 2 / β / gap i := by
  sorry

include hMode in
/-- The expected squared real zero-mode projection, summed over all spin components,
is at least the total spin weight minus the nonzero Fourier contribution. -/
theorem fssRealZeroModeLower (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    (Fintype.card (Fin d → ZMod L) : ℝ) -
        N * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssFIEigenvalue p ≤
      ∫ ω, ∑ i, if gap i = 0 then ∑ k, (∑ x, b i x * σ (ω x) k) ^ 2 else 0
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β)) := by
  sorry

end Coelestis.CriticalPhenomena
