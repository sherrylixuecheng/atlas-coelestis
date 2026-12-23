import Coelestis.SoftMatter.TubeNetDiffusivity

/-!
# PS-11 · Tests for the tube-renewal net diffusivity

Non-vacuity: on one-point probability spaces, unit waiting times `Dᵢ = 1` (minimum wait
`δ = 1`, independent and identically distributed as constants), the renewal count
`P t = ⌊t⌋₊` and vanishing coil steps (`v = 0`) satisfy every hypothesis of
`tube_net_diffusivity`; the steps are degenerate, so the limit is `0`. A deterministic count
also exercises `tube_step_sum_sq`. Known answers: zero count gives zero mean-square
displacement, and one step of size `2` gives `4`.
-/

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Function

namespace Coelestis.SoftMatter

/-- Known answer: no renewal, no displacement. -/
example {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (X : ℕ → Ξ → ℝ) (t : ℝ) :
    tubeNetMSD μ ν (fun _ _ => 0) X t = 0 := by
  simp [tubeNetMSD]

/-- Known answer: one step of size `2` gives mean-square displacement `4`. -/
example {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) : tubeNetMSD μ ν (fun _ _ => 1) (fun _ _ => 2) t = 4 := by
  norm_num [tubeNetMSD, integral_const]

/-- Through `tube_step_sum_sq` with vanishing steps. -/
example (n : ℕ) :
    (∫ ξ, (∑ i ∈ Finset.range n, (fun _ _ => (0 : ℝ)) i ξ) ^ 2 ∂(Measure.dirac ())) =
      (n : ℝ) * 0 :=
  tube_step_sum_sq (ν := Measure.dirac ()) (fun _ _ => 0) 0 (fun _ => memLp_const _)
    (fun _ _ _ => ProbabilityTheory.indepFun_const_left _ _) (fun _ => by simp)
    (fun _ => by simp) n

/-- Non-vacuity: unit waiting times and the floor renewal count satisfy all hypotheses. -/
example : Tendsto (fun t : ℝ => tubeNetMSD (Measure.dirac ()) (Measure.dirac ())
      (fun t _ => ⌊t⌋₊) (fun _ _ => (0 : ℝ)) t / (2 * t)) atTop
      (𝓝 (0 / (2 * ∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())))) :=
  tube_net_diffusivity (μ := Measure.dirac ()) (ν := Measure.dirac ())
    (fun _ _ => 1) (fun t _ => ⌊t⌋₊) (fun _ _ => 0) 0 1 one_pos le_rfl
    (integrable_const _)
    (fun _ _ _ => ProbabilityTheory.indepFun_const_left _ _)
    (fun _ => ProbabilityTheory.IdentDistrib.refl aemeasurable_const)
    (by simp)
    (fun _ => measurable_const)
    (Eventually.of_forall fun _ => ⟨fun _ => le_rfl, fun t ht => by
      simp [Nat.floor_le ht.le, Nat.lt_floor_add_one]⟩)
    (fun _ => memLp_const _)
    (fun _ _ _ => ProbabilityTheory.indepFun_const_left _ _)
    (fun _ => by simp)
    (fun _ => by simp)

/-! ### Rademacher coil steps: a non-degenerate witness -/

/-- A fair coin on `Bool`. -/
private noncomputable def coinPMF : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

/-- Independent fair coins indexed by step number. -/
private noncomputable abbrev coins : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => coinPMF.toMeasure)

/-- Step `±1` read from a coin. -/
private def rad (b : Bool) : ℝ := if b then 1 else -1

/-- The coil steps `Xᵢ(ξ) = ±1`, independent Rademacher variables. -/
private def radSteps (i : ℕ) (ξ : ℕ → Bool) : ℝ := rad (ξ i)

private theorem integral_coord (g : Bool → ℝ) (i : ℕ) :
    (∫ ξ, g (ξ i) ∂coins) = (g true + g false) / 2 := by
  have hmap := integral_map (μ := coins) (φ := fun ξ : ℕ → Bool => ξ i)
    (measurable_pi_apply i).aemeasurable (f := g) (Measurable.of_discrete).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at hmap
  rw [← hmap, PMF.integral_eq_sum]
  simp [coinPMF, Fintype.sum_bool, PMF.ofFintype_apply]
  ring

private theorem radSteps_memLp (i : ℕ) : MemLp (radSteps i) 2 coins := by
  refine MemLp.of_bound ((Measurable.of_discrete.comp (measurable_pi_apply i)).aestronglyMeasurable)
    1 (Eventually.of_forall fun ξ => ?_)
  unfold radSteps rad; split_ifs <;> simp

private theorem radSteps_indep : Pairwise ((· ⟂ᵢ[coins] ·) on radSteps) := fun i j hij =>
  (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => coinPMF.toMeasure)
    (X := fun _ => rad) (fun _ => Measurable.of_discrete)).indepFun hij

private theorem radSteps_mean (i : ℕ) : (∫ ξ, radSteps i ξ ∂coins) = 0 := by
  simpa [radSteps, rad] using integral_coord rad i

private theorem radSteps_var (i : ℕ) : (∫ ξ, (radSteps i ξ) ^ 2 ∂coins) = 1 := by
  simp [radSteps, rad]

/-- Known answer through `tube_step_sum_sq`: `n` independent `±1` steps have mean-square sum `n`
(the cross terms cancel by independence and zero mean). -/
example (n : ℕ) : (∫ ξ, (∑ i ∈ Finset.range n, radSteps i ξ) ^ 2 ∂coins) = (n : ℝ) * 1 :=
  tube_step_sum_sq radSteps 1 radSteps_memLp radSteps_indep radSteps_mean radSteps_var n

/-- Non-degenerate witness of `tube_net_diffusivity`: unit waiting times and `±1` coil steps
(variance `1`). The mean-square displacement over twice the time tends to `1 / (2 · 1) = 1/2`. -/
example : Tendsto (fun t : ℝ => tubeNetMSD (Measure.dirac ()) coins
      (fun t _ => ⌊t⌋₊) radSteps t / (2 * t)) atTop
      (𝓝 (1 / (2 * ∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())))) :=
  tube_net_diffusivity (μ := Measure.dirac ()) (ν := coins)
    (fun _ _ => 1) (fun t _ => ⌊t⌋₊) radSteps 1 1 one_pos zero_le_one
    (integrable_const _)
    (fun _ _ _ => ProbabilityTheory.indepFun_const_left _ _)
    (fun _ => ProbabilityTheory.IdentDistrib.refl aemeasurable_const)
    (by simp)
    (fun _ => measurable_const)
    (Eventually.of_forall fun _ => ⟨fun _ => le_rfl, fun t ht => by
      simp [Nat.floor_le ht.le, Nat.lt_floor_add_one]⟩)
    radSteps_memLp radSteps_indep radSteps_mean radSteps_var

end Coelestis.SoftMatter
