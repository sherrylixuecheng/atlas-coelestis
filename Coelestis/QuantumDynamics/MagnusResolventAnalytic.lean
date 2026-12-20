import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-!
# QD-11 · Analyticity of the resolvent integral

The affine segment from the identity to an endpoint in a complex Banach algebra
defines an element of the Banach algebra of continuous maps on the unit interval.
If the segment is pointwise invertible, it is invertible in that algebra.
Analytic inversion followed by bounded linear integration gives analytic
dependence of the resolvent integral on the endpoint, with no small-norm
assumption. Identifying the integral with the local logarithm germ is separate.
-/

set_option autoImplicit false

open MeasureTheory
open scoped unitInterval

namespace Coelestis.QuantumDynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The affine segment from the unit to the endpoint. -/
noncomputable def magnusResolventPath (U : B) : C(I, B) :=
  ⟨fun s => 1 + ((s : ℝ) : ℂ) • (U - 1), by fun_prop⟩

/-- Resolvent integral of the endpoint, defined by inverse in the path algebra. -/
noncomputable def magnusResolventIntegral (U : B) : B :=
  ∫ s : I, Ring.inverse (magnusResolventPath U) s * (U - 1)

/-- Pointwise invertibility makes the path-algebra integral the usual
integral of the individual resolvents. -/
theorem magnusResolventIntegral_eq (U : B)
    (hUnit : ∀ s : I, IsUnit (1 + ((s : ℝ) : ℂ) • (U - 1))) :
    magnusResolventIntegral U =
      ∫ s : I, Ring.inverse (1 + ((s : ℝ) : ℂ) • (U - 1)) * (U - 1) := by
  have hu : IsUnit (magnusResolventPath U) :=
    (ContinuousMap.isUnit_iff_forall_isUnit _).mpr hUnit
  unfold magnusResolventIntegral
  congr 1
  funext s
  have hMul : ((magnusResolventPath U) s) * (Ring.inverse (magnusResolventPath U)) s = 1 :=
    congrArg (fun f : C(I, B) => f s) (Ring.mul_inverse_cancel _ hu)
  have hUnitAt : IsUnit (magnusResolventPath U s) := hUnit s
  have hInv : (Ring.inverse (magnusResolventPath U)) s =
      Ring.inverse ((magnusResolventPath U) s) := by
    calc
      _ = Ring.inverse ((magnusResolventPath U) s) *
          (magnusResolventPath U s * Ring.inverse (magnusResolventPath U) s) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hUnitAt, one_mul]
      _ = _ := by rw [hMul, mul_one]
  exact congrArg (fun x : B => x * (U - 1)) hInv

/-- Pointwise invertibility on the closed segment guarantees analyticity
of the resolvent integral in the endpoint operator. -/
theorem analyticAt_magnusResolventIntegral (U : B)
    (hUnit : ∀ s : I, IsUnit (1 + ((s : ℝ) : ℂ) • (U - 1))) :
    AnalyticAt ℂ magnusResolventIntegral U := by
  let c : B →L[ℂ] C(I, B) := ContinuousLinearMap.const (R := ℂ) I
  let a : C(I, B) := ⟨fun s => ((s : ℝ) : ℂ) • (1 : B), by fun_prop⟩
  have integrablePath (f : C(I, B)) : Integrable (fun s : I => f s) :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  let integrate : C(I, B) →L[ℂ] B :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ s : I, f s
        map_add' := fun f g => integral_add (integrablePath f) (integrablePath g)
        map_smul' := fun k f => integral_smul k (fun s : I => f s) }
      1 (fun f => by
        simpa [MeasureTheory.measureReal_def] using
          (norm_integral_le_of_norm_le_const (μ := (volume : Measure I))
            (Filter.Eventually.of_forall fun s : I => f.norm_coe_le_norm s)))
  have hSub : AnalyticAt ℂ (fun V : B => V - 1) U :=
    (analyticAt_id (𝕜 := ℂ) (z := U)).sub (analyticAt_const (v := (1 : B)))
  have hC : AnalyticAt ℂ (fun V : B => c (V - 1)) U :=
    AnalyticAt.fun_comp (f := fun V : B => V - 1) (x := U)
      (c.analyticAt (U - 1)) hSub
  have hPath : AnalyticAt ℂ magnusResolventPath U := by
    have hEq : magnusResolventPath = fun V => 1 + a * c (V - 1) := by
      funext V
      ext s
      change 1 + ((s : ℝ) : ℂ) • (V - 1) =
        1 + (((s : ℝ) : ℂ) • (1 : B)) * (V - 1)
      rw [smul_mul_assoc, one_mul]
    rw [hEq]
    exact analyticAt_const.add (analyticAt_const.mul hC)
  have hu : IsUnit (magnusResolventPath U) :=
    (ContinuousMap.isUnit_iff_forall_isUnit _).mpr hUnit
  have hInverse : AnalyticAt ℂ (fun V : B => Ring.inverse (magnusResolventPath V)) U := by
    exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq hPath hu.unit_spec.symm
  exact (integrate.analyticAt _).comp (hInverse.mul hC)

end Coelestis.QuantumDynamics
