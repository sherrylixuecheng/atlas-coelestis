import CoelestisStatements.ContinuumMechanics.KolmogorovLongitudinal

/-!
# FL-15 · Four-fifths law with forcing and a moving viscous scale

The longitudinal velocity increment g takes values in a real Hilbert
space (e.g. scalar L²). Its gradient energy is bounded by the total G.
Uniform RMS increment and force bounds, finite limiting dissipation and
the sufficient separation condition √ν/r → 0 remove both remainders.
The stationary two-point transport and isotropic identities are explicit
inputs. This does not construct a family of turbulent solutions, prove a
nonzero dissipation anomaly, or assert a sharp dissipative cutoff.
-/

set_option autoImplicit false
open Filter Set Topology
open scoped InnerProductSpace
namespace Coelestis.ContinuumMechanics

/-- Estimate the viscous correction from the derivative of the actual
longitudinal second moment, with no uniform bound on the velocity gradient. -/
theorem khm_viscous_rms {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → E} {v : E} {r ν G U D : ℝ} (hr : 0 < r) (hν : 0 ≤ ν)
    (hd : HasDerivAt g v r) (hD : HasDerivAt (fun s => ‖g s‖ ^ 2) D r)
    (hu : ‖g r‖ ≤ U) (hg : ‖v‖^2 ≤ G) :
    |6 * ν * D / r| ≤ 12 * U * (Real.sqrt ν / r * Real.sqrt (ν * G)) := by
  sorry

/-- The normalized longitudinal third moment at moving separations.
Here νG is the dissipation rate, and e may be zero. -/
theorem khm_forced_four_fifths_limit
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν G R r : ℕ → ℝ) (A : ∀ n, KHMTrace H (ν n) (G n) (R n))
    (I : ∀ n, KHMIsotropy (A n)) (g : ℕ → ℝ → E) (v : ℕ → E)
    (U L e : ℝ) (hν : ∀ n, 0 ≤ ν n) (hr : ∀ n, r n ∈ Ioc 0 (R n))
    (hu : ∀ n s, s ∈ Icc 0 (R n) → ‖(A n).u s‖ ≤ U)
    (hf : ∀ n s, s ∈ Icc 0 (R n) → ‖(A n).force s‖ ≤ L * s)
    (hd : ∀ n, HasDerivAt (g n) (v n) (r n))
    (hD : ∀ n, HasDerivAt (fun s => ‖g n s‖ ^ 2) ((I n).D₂ (r n)) (r n))
    (hLong : ∀ n, ‖g n (r n)‖ ≤ U) (hgrad : ∀ n, ‖v n‖ ^ 2 ≤ G n)
    (hsep : Tendsto r atTop (𝓝 0))
    (hscale : Tendsto (fun n => Real.sqrt (ν n) / r n) atTop (𝓝 0))
    (he : Tendsto (fun n => ν n * G n) atTop (𝓝 e)) :
    Tendsto (fun n => (I n).S₃ (r n) / r n) atTop (𝓝 (-(4/5 : ℝ) * e)) := by
  sorry

end Coelestis.ContinuumMechanics
