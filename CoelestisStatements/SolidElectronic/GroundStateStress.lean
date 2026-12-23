import CoelestisStatements.SolidElectronic.QuantumStress

namespace Coelestis.SolidElectronic

/-! BS-55 · BS-19 scope-closed child: the finite-dimensional stress identity specialized to a
ground-state eigenbranch. The ground-state condition is explicit at zero strain. No
nondegeneracy assumption is made: the identity holds for any unit eigenvector of a branch
isolated by the uniform gap `hGap`. -/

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
  sorry

end Coelestis.SolidElectronic
