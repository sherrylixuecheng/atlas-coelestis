import Coelestis.Nonequilibrium.CramerRestrictedProduct

/-! Tests for NE-48 (joint truncation of an i.i.d. sample and the restricted Cramér lower
bound).

Concrete i.i.d. data: the coordinates of `ℕ → ℝ` under the infinite product of standard
Gaussian laws `N(0, 1)`. Independence, identical distribution, measurability and the
nonvanishing of the truncated law (`[-1, 1]` has positive Gaussian mass) are all discharged. -/

open MeasureTheory ProbabilityTheory Coelestis.Nonequilibrium

namespace CoelestisTest.Nonequilibrium.CramerRestrictedProduct

local notation "Pg" => Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

private theorem coord_law (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 0 1) Pg :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw

private theorem coord_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) Pg :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ (x : ℝ) => x)
    (fun _ => measurable_id)

private theorem coord_same (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) Pg Pg :=
  ⟨(coord_law i).aemeasurable, (coord_law 0).aemeasurable,
    (coord_law i).map_eq.trans (coord_law 0).map_eq.symm⟩

/-- The window `|Y| ≤ 1` has positive mass under the Gaussian coordinate. -/
private theorem window_ne_zero :
    (Pg).restrict {ω : ℕ → ℝ | |ω 0| ≤ ((1 : ℕ) : ℝ)} ≠ 0 := by
  rw [Ne, Measure.restrict_eq_zero]
  intro hZero
  have hS : MeasurableSet {x : ℝ | |x| ≤ ((1 : ℕ) : ℝ)} :=
    measurableSet_le measurable_id.abs measurable_const
  have hLaw : gaussianReal 0 1 {x : ℝ | |x| ≤ ((1 : ℕ) : ℝ)} = 0 := by
    rw [← (coord_law 0).map_eq, Measure.map_apply (measurable_pi_apply 0) hS]
    exact hZero
  have hVol := gaussianReal_absolutelyContinuous' 0 one_ne_zero hLaw
  have hIcc : {x : ℝ | |x| ≤ ((1 : ℕ) : ℝ)} = Set.Icc (-1) 1 := by
    ext x
    simp [abs_le]
  rw [hIcc, Real.volume_Icc] at hVol
  norm_num at hVol

/-- Known answer: the generating function of the zero variable is one. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : ℝ) : mgf (fun _ : Ω => (0 : ℝ)) μ t = 1 := by simp [mgf]

/-- Known answer: the untruncated Gaussian coordinate has `mgf(1) = e^{1/2}`. -/
example : mgf (fun ω : ℕ → ℝ => ω 0) Pg 1 = Real.exp (1 / 2) := by
  rw [mgf_gaussianReal (coord_law 0) 1]
  norm_num

/-- `cramer_restricted_product` for two Gaussian observations truncated to `[-1, 1]`, `t = 1`. -/
example :=
  cramer_restricted_product Pg (fun i ω => ω i) (fun i => measurable_pi_apply i) coord_indep
    (fun ω => ω 0) (measurable_pi_apply 0) coord_same 1 2 1

/-- `cramer_restricted_lower` for the Gaussian sample: window `N = 1`, tilt `t = 0`,
tolerance `δ = 1/2`, sample size `n = 4`; every hypothesis discharged. -/
example :=
  cramer_restricted_lower Pg (fun i ω => ω i) (fun i => measurable_pi_apply i) coord_indep
    (fun ω => ω 0) (measurable_pi_apply 0) coord_same 1 window_ne_zero 0 (1 / 2)
    (by norm_num) 4 (by norm_num)

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ) :
    mgf (fun ω => ∑ i : Fin 2, X i ω) (μ.restrict {ω | ∀ i : Fin 2, |X i ω| ≤ (1 : ℕ)}) 0 =
      (mgf Y (μ.restrict {ω | |Y ω| ≤ (1 : ℕ)}) 0) ^ 2 :=
  cramer_restricted_product μ X hx hi Y hy same 1 2 0

end CoelestisTest.Nonequilibrium.CramerRestrictedProduct
