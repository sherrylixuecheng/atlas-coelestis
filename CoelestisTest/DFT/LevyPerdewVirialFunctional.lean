import Coelestis.DFT.LevyPerdewVirialFunctional

/-! # DF-22 · Tests of the Levy–Perdew virial theorems for the constrained-search functionals

* Known answer: for a linear potential `ℓ`, `r·∇ℓ(r) = ℓ(r)`, so the virial equals the
  unit-scale pairing `∫ ρ ℓ` (Euler's relation for degree-one homogeneity).
* Non-vacuity, exchange: the zero pair kernel in any dimension with the zero potential.
* Non-vacuity, exchange–correlation: one particle in dimension zero with the zero pair
  kernel. The configuration space is a single point, the constant wavefunction is a
  normalized state and it attains the search. This witness is degenerate (all energies
  vanish); a Gaussian H¹ witness in three dimensions is not provided.
-/

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology
open QM.ManyBody.CoordinateScaling DFT.Continuum.General.Scaling

/-- Known answer: the virial of a linear potential is its unit-scale pairing. -/
example {d : ℕ} (ρ : Site d → ℝ) (ℓ : Site d →L[ℝ] ℝ) :
    siteVirial ρ ℓ = scaledDensityPairing ρ ℓ 1 := by
  simp [siteVirial, scaledDensityPairing, scaleDensity, ContinuousLinearMap.fderiv]

/-- The pair kernel that vanishes identically. -/
def zeroKernel (d : ℕ) : PairKernel d where
  value _ _ := 0
  symmetric _ _ := rfl
  homogeneous _ _ _ := by simp

private theorem interaction_zeroKernel {d N : ℕ} (s : FormState d N) :
    s.interaction (zeroKernel d) = 0 := by
  simp [FormState.interaction, FormState.interactionIntegrand, PairKernel.potential, zeroKernel]

private theorem hartree_zeroKernel {d : ℕ} (ρ : Site d → ℝ) :
    hartree (zeroKernel d) ρ = 0 := by
  simp [hartree, hartreeIntegrand, zeroKernel]

private theorem exchange_zeroKernel {d : ℕ} (n : ℕ) (ρ : Site d → ℝ) :
    exchange n (zeroKernel d) ρ = 0 := by
  rw [exchange, hartreeExchange, hartree_zeroKernel]
  simp only [interaction_zeroKernel, Real.iInf_const_zero, sub_zero]

private theorem regular_zero_potential {d : ℕ} (ρ : Site d → ℝ) :
    SiteVirialRegularity ρ (fun _ => 0) := by
  constructor
  · exact Filter.Eventually.of_forall fun _ => differentiableAt_const 0
  · simp [aestronglyMeasurable_const]
  · simp
  · simp [aestronglyMeasurable_const]
  · refine ⟨Set.univ, Filter.univ_mem, fun _ => 0, integrable_zero _ _ _, ?_⟩
    exact Filter.Eventually.of_forall fun _ => by simp

/-- Non-vacuity of DF-22.3: zero kernel, zero potential, any density and dimension. -/
example {d : ℕ} (n : ℕ) (ρ : Site d → ℝ) :
    exchange n (zeroKernel d) ρ = -siteVirial ρ (fun _ => 0) := by
  apply levyPerdew_exchange_virial_functional n (zeroKernel d) ρ (fun _ => 0)
    (regular_zero_potential ρ)
  simpa [exchange_zeroKernel, scaledDensityPairing] using hasDerivAt_const (1 : ℝ) (0 : ℝ)

/-- The zero-dimensional site carries the unit point mass. -/
instance siteZeroProbability : IsProbabilityMeasure (volume : Measure (Site 0)) :=
  ⟨by rw [volume_pi, Measure.pi_univ]; simp⟩

/-- The normalized constant one-particle state in dimension zero. -/
noncomputable def pointState : FormState 0 1 where
  wave := Lp.const 2 volume (1 : ℂ)
  grad _ k := k.elim0
  deriv _ k := k.elim0
  normalized := by
    have h := Lp.norm_const' (E := ℂ) (p := 2) (μ := (volume : Measure (Config 0 1)))
      (c := 1) (by norm_num) (by norm_num)
    simpa using h
  antisymm σ := by
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    exact Filter.Eventually.of_forall fun x => by simp

private theorem kinetic_zero {N : ℕ} (s : FormState 0 N) : s.kinetic = 0 := by
  simp [FormState.kinetic]

private theorem cost_zero {n : ℕ} (ρ : Site 0 → ℝ) (coupling : ℝ)
    (s : Trial n (zeroKernel 0) ρ) : cost n (zeroKernel 0) ρ coupling s = 0 := by
  simp [cost, kinetic_zero, interaction_zeroKernel]

private theorem functional_zero {n : ℕ} (ρ : Site 0 → ℝ) (coupling : ℝ) :
    functional n (zeroKernel 0) ρ coupling = 0 := by
  simp [functional, cost_zero]

/-- The point state as a trial state at its own density. -/
noncomputable def pointTrial : Trial 0 (zeroKernel 0) pointState.density :=
  ⟨pointState, EventuallyEq.rfl, by
    simp [FormState.interactionIntegrand, PairKernel.potential, zeroKernel]⟩

/-- Non-vacuity of DF-22.4: every hypothesis holds for one particle in dimension zero. -/
example : xcEnergy 0 (zeroKernel 0) pointState.density
      + (pointTrial.val.kinetic - kineticEnergy 0 (zeroKernel 0) pointState.density)
      = -siteVirial pointState.density (fun _ => 0) := by
  apply levyPerdew_xc_virial_functional 0 (zeroKernel 0) pointState.density (fun _ => 0)
    (regular_zero_potential _)
  · simpa [xcEnergy, functional_zero, kineticEnergy, hartree_zeroKernel,
      scaledDensityPairing] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · exact Filter.Eventually.of_forall fun coupling =>
      ⟨0, by rintro _ ⟨t, rfl⟩; simp [cost_zero]⟩
  · simp [cost_zero, functional_zero]

end Coelestis.DFT
