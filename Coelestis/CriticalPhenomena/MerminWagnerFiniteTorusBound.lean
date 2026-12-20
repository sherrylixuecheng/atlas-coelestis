import Coelestis.CriticalPhenomena.MerminWagnerSpinBonds

/-!
# CP-11 · Finite-torus infrared correlation bound

A finite periodic torus is represented by a finite site type and a selected set of
nonzero Fourier modes.  Continuous spin-rotation symmetry is supplied by the
local `MWSpinSites` commutator structure.  Given a positive infrared cutoff
kernel and a finite Gibbs/Bogoliubov budget, the squared order parameter is
bounded by the budget divided by the infrared sum.  This is a finite-volume
sum rule only.  It does not assert a one- or two-dimensional no-SSB theorem,
nor any thermodynamic-limit statement.
-/
set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.CriticalPhenomena

noncomputable def mwFiniteTorusInfraredSum {V : Type*} [Fintype V]
    (modes : Finset V) (kernel : V → ℝ) : ℝ := ∑ p ∈ modes, kernel p

theorem mw_finite_torus_correlation_bound {V ι : Type*} [Fintype V] [Fintype ι]
    {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (m : ℝ) (modes : Finset V) (kernel : V → ℝ) (budget : ℝ)
    (hModes : modes.Nonempty)
    (hCutoff : ∀ p ∈ modes, 0 < kernel p)
    (hBudget : m ^ 2 * mwFiniteTorusInfraredSum modes kernel ≤ budget) :
    m ^ 2 ≤ budget / mwFiniteTorusInfraredSum modes kernel := by
  have hsum : 0 < mwFiniteTorusInfraredSum modes kernel := by
    unfold mwFiniteTorusInfraredSum
    exact Finset.sum_pos (fun p hp => hCutoff p hp) hModes
  have hmul : m ^ 2 * mwFiniteTorusInfraredSum modes kernel ≤
      (budget / mwFiniteTorusInfraredSum modes kernel) *
        mwFiniteTorusInfraredSum modes kernel := by
    rw [div_mul_cancel₀ budget (ne_of_gt hsum)]
    exact hBudget
  nlinarith

end Coelestis.CriticalPhenomena
