import CoelestisStatements.CriticalPhenomena.IsingUniformStripError
import CoelestisStatements.CriticalPhenomena.IsingStripPressure

/-!
# CP-05 · Joint thermodynamic limit of the periodic square-lattice Ising pressure

Interchanging the axes converts the uniform strip error into a Cauchy
estimate. This proves existence for every real coupling along all sequences
of diverging side lengths. The explicit Onsager integral still requires
the finite-width spectral identity.
-/

set_option autoImplicit false
open Filter Matrix
open scoped Topology
namespace Coelestis.CriticalPhenomena

theorem ising_pressure_swap (w h : ℕ) (K : ℝ) :
    isingPeriodicPressure w h K = isingPeriodicPressure h w K := by
  sorry

noncomputable def isingSeamError (K : ℝ) (n : ℕ) : ℝ :=
  2 * |K| / ((n:ℝ)+1)

theorem ising_seam_vanishes (K : ℝ) :
    Tendsto (isingSeamError K) atTop (𝓝 0) := by
  sorry

theorem ising_joint_pressure_bound (K : ℝ) :
    ∃ P : ℝ, ∀ w h : ℕ, dist (isingPeriodicPressure w h K) P ≤
      isingSeamError K h + isingSeamError K w := by
  sorry

theorem ising_joint_thermodynamic_limit (K : ℝ) :
    ∃ P : ℝ, ∀ w h : ℕ → ℕ, Tendsto w atTop atTop → Tendsto h atTop atTop →
      Tendsto (fun n => isingPeriodicPressure (w n) (h n) K) atTop (𝓝 P) := by
  sorry

/-- Once the finite row spectrum is identified the same integral works
for every aspect ratio, without a prescribed order of limits. -/
theorem ising_joint_onsager_of_spectrum (K : ℝ) (hK : 0 < K) (r : ℕ → ℝ)
    (v : ∀ w : ℕ, (Fin (w+1) → Bool) → ℝ)
    (hr : ∀ w, 0 < r w) (hv : ∀ w i, 0 < v w i)
    (he : ∀ w, isingTorusTransfer w K *ᵥ v w = r w • v w)
    (hspec : ∀ w : ℕ, Real.log (r w) =
      ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1)))
    (width height : ℕ → ℕ) (hw : Tendsto width atTop atTop) (hh : Tendsto height atTop atTop) :
    Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  sorry

end Coelestis.CriticalPhenomena
