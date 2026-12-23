import Coelestis.Plasma.VlasovPhaseLiouville

/-! Free streaming has unit position speed at unit velocity and zero divergence. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.ContinuumMechanics MeasureTheory

example : vlasovPhaseVector (fun _ _ => 0) 0 ![0, 1] = ![1, 0] := rfl

example (t : ℝ) (z : Fin 2 → ℝ) :
    materialFlowDivergence (Pi.basisFun ℝ (Fin 2))
      (vlasovPhaseVector (fun _ _ => 0)) t z = 0 :=
  vlasov_phase_divergence_zero (fun _ _ => 0) (fun _ => differentiable_const _) t z

/-- PL-49: the divergence vanishes for the nonuniform field `E(t, x) = sin x`. -/
example (t : ℝ) (z : Fin 2 → ℝ) :
    materialFlowDivergence (Pi.basisFun ℝ (Fin 2))
      (vlasovPhaseVector (fun _ x => Real.sin x)) t z = 0 :=
  vlasov_phase_divergence_zero (fun _ x => Real.sin x) (fun _ => Real.differentiable_sin) t z

/-- Known answer: at `(x, v) = (π/2, 2)` the phase vector of `E = sin x` is `(2, 1)`. -/
example : vlasovPhaseVector (fun _ x => Real.sin x) 0 ![Real.pi / 2, 2] = ![2, 1] := by
  simp [vlasovPhaseVector]

/-! Free-streaming characteristics `Φ t (x, v) = (x + t v, v)`: a genuine shear of phase space
for `t ≠ 0`, which `vlasov_phase_measure_preserving` shows to preserve Lebesgue measure. -/

private def shearMap (t : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 0 + t * z 1, z 1]

private lemma shearMap_continuous (t : ℝ) : Continuous (shearMap t) :=
  continuous_pi fun i => by fin_cases i <;> simp [shearMap] <;> fun_prop

private def shearEquiv (t : ℝ) : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun := shearMap t
  invFun := shearMap (-t)
  left_inv z := by
    funext i
    fin_cases i <;> simp [shearMap]
  right_inv z := by
    funext i
    fin_cases i <;> simp [shearMap]
  measurable_toFun := (shearMap_continuous t).measurable
  measurable_invFun := (shearMap_continuous (-t)).measurable

private lemma shear_joint_contDiff :
    ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => shearEquiv z.1 z.2) :=
  contDiff_pi.2 fun i => by
    fin_cases i <;> simp [shearEquiv, shearMap] <;> fun_prop

example (t : ℝ) : MeasureTheory.MeasurePreserving (shearEquiv t) volume volume := by
  refine vlasov_phase_measure_preserving shearEquiv (fun _ _ => 0) shear_joint_contDiff
    (fun _ => differentiable_const _) (fun x => ?_) (fun s x => ?_) t
  · funext i
    fin_cases i <;> simp [shearEquiv, shearMap]
  · have hDiff : DifferentiableAt ℝ (fun z : ℝ × (Fin 2 → ℝ) => shearEquiv z.1 z.2) (s, x) :=
      (shear_joint_contDiff.differentiable (by norm_num)).differentiableAt
    have hLine : HasDerivAt (fun r : ℝ => ((r, x) : ℝ × (Fin 2 → ℝ))) ((1, 0)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    have hComp := hDiff.hasFDerivAt.comp_hasDerivAt s hLine
    have hDirect : HasDerivAt (fun r : ℝ => shearEquiv r x) ![x 1, 0] s := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [shearEquiv, shearMap] using
          ((hasDerivAt_id' s).mul_const (x 1)).const_add (x 0)
      · simpa [shearEquiv, shearMap] using hasDerivAt_const s (x 1)
    rw [hComp.unique hDirect]
    funext i
    fin_cases i <;> simp [vlasovPhaseVector, shearEquiv, shearMap]

end CoelestisTest.Plasma
