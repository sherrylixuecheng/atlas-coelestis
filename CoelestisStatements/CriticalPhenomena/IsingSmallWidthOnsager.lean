import CoelestisStatements.CriticalPhenomena.IsingFiniteTransferSpectrum

/-!
# CP-05 · Onsager transfer rate at periodic widths one and two

For the zero-field isotropic square lattice at positive coupling, each site
contributes one forward horizontal bond, including the self-bond at width one
and both parallel bonds at width two. The constant vector at width one and the
aligned/opposed reduction at width two give positive eigenpairs. Strip pressure
uniqueness then identifies every positive eigenpair's rate. The characteristic
equations select the nonnegative inverse hyperbolic cosine branch at the
half-integer momenta. This calculation covers only these two widths.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

/-- The exact half-integer momentum sum for every positive transfer eigenpair
at width `w + 1` with `w ≤ 1`. -/
theorem ising_small_width_onsager (K : ℝ) (hK : 0 < K) (w : ℕ) (hw : w ≤ 1)
    (r : ℝ) (v : (Fin (w+1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (he : isingTorusTransfer w K *ᵥ v = r • v) :
    Real.log r = ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1)) := by
  sorry

end Coelestis.CriticalPhenomena
