import Coelestis.SolidElectronic.QuantumStress

/-!
# BS-55 · Finite-dimensional ground-state Nielsen–Martin stress identity

On a finite-dimensional complex Hilbert space `E`, a strain-dependent family
of operators `H` is `C²` and self-adjoint on a ball of radius `δ > 0` around
zero strain, with a continuous eigenvalue branch `Ev` separated from every
other eigenvalue by a uniform gap `g > 0` (`hGap`). The unit vector `u` is an
eigenvector of `H 0` with eigenvalue `Ev 0`. The conclusion is the directional
Hellmann–Feynman stress identity
`nmStress Ω Ev Δ = re ⟪u, (DH(0) Δ) u⟫ / Ω`.

A further hypothesis `_hGround` states that `Ev 0` is at most every eigenvalue
of `H 0`; it is not used by the proof. No nondegeneracy (simple-eigenvalue)
assumption is made: the identity holds for any eigenvector `u` of a branch
isolated by the uniform gap, whatever the multiplicity of `Ev 0`. (An earlier
hypothesis `_hSimple` said every eigenvalue of `H 0` equals `Ev 0`, which forces
`H 0` to be a multiple of the identity; it was unused and has been removed.)

Proof sketch: a direct application of `nm_stress_theorem` (BS-25 component).

Continuum periodic many-electron stress, unbounded domains, Ewald treatment,
thermodynamic limits, occupancy generality and Pulay stress are outside
scope. Catalogue: BS-55 (proposition BS-55.1), scope-closed child of BS-19.
-/

namespace Coelestis.SolidElectronic

theorem nm_ground_state_stress {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E]
    {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g Ω : ℝ} {u : E}
    (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u)
    (_hGround : ∀ (e : ℝ) (v : E), v ≠ 0 → H 0 v = (e : ℂ) • v → Ev 0 ≤ e)
    (Δ : NMStrain) :
    nmStress Ω Ev Δ = (inner ℂ u ((fderiv ℝ H 0 Δ) u)).re / Ω := by
  exact nm_stress_theorem hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig Ω Δ

end Coelestis.SolidElectronic
