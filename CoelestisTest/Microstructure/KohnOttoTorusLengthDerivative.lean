import Coelestis.Microstructure.KohnOttoTorusLengthDerivative
import CoelestisTest.Microstructure.KohnOttoTorusCoarsening

/-!
# Tests for MK-15 · Differentiability of the `Ḣ⁻¹` length

Known answers: `⟨f, f⟩_{Ḣ⁻¹} = ‖f‖²_{Ḣ⁻¹}` for every continuous field, derived from the quadratic
expansion `torusHMinusOneNorm_sq_add_smul` with `h = 1` and homogeneity; the zero field has
inner product `0` with every field.
Non-vacuity: the path `u(s) = (1 + s) u₀`, with `u₀` the public witness of the coarsening tests
(nonzero `Ḣ⁻¹` norm by the interpolation theorem), satisfies every hypothesis of
`torusHMinusOneNorm_hasDerivAt` at `s = 0`; the derivative it gives is `‖u₀‖_{Ḣ⁻¹}`, as it must
be for `s ↦ |1 + s| ‖u₀‖`.

Not instantiated: `chTorus_coarsening_cahnHilliard_smooth`. It needs a nonconstant Cahn–Hilliard
solution with zero mean and `E(0) ≤ 1/48`; none is available in closed form and existence theory
is not formalized (constant states have `L = 0` and energy too large).
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology
open Coelestis.Microstructure

noncomputable section

namespace CoelestisTest.Microstructure.KohnOttoTorusLengthDerivative

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Known answer: `⟨f, f⟩_{Ḣ⁻¹} = ‖f‖²_{Ḣ⁻¹}`. -/
private theorem inner_self {d : Type} [Fintype d] (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    torusHMinusOneInner f f = torusHMinusOneNorm f ^ 2 := by
  have h := torusHMinusOneNorm_sq_add_smul f f hf hf 1
  have e : (fun y => f y + 1 * f y) = fun y => 2 * f y := by funext y; ring
  rw [e, torusHMinusOneNorm_smul f hf 2] at h
  norm_num at h
  nlinarith

example (f : UnitAddTorus (Fin 2) → ℝ) (hf : Continuous f) :
    torusHMinusOneInner f f = torusHMinusOneNorm f ^ 2 := inner_self f hf

/-- Known answer: the zero field is `Ḣ⁻¹`-orthogonal to everything. -/
example (g : UnitAddTorus (Fin 2) → ℝ) : torusHMinusOneInner (fun _ => 0) g = 0 := by
  simp [torusHMinusOneInner, mFourierCoeff]

open CoelestisTest.Microstructure.KohnOttoTorusCoarsening in
private theorem u0_norm_ne_zero : torusHMinusOneNorm u0 ≠ 0 := by
  intro h0
  have hI := chTorus_energy_length_interpolation (by norm_num [ε0]) u0 γ0 u0_continuous
    γ0_continuous u0_grad u0_mean u0_energy
  rw [h0, mul_zero] at hI
  norm_num [ε0] at hI

/-- Along `u(s) = (1 + s) f`, for any continuous `f` with nonzero length, the length has
derivative `‖f‖_{Ḣ⁻¹}` at `s = 0`. -/
private theorem ray_deriv {d : Type} [Fintype d] (f : UnitAddTorus d → ℝ) (hf : Continuous f)
    (hne : torusHMinusOneNorm f ≠ 0) :
    HasDerivAt (fun s : ℝ => torusHMinusOneNorm (fun y => (1 + s) * f y))
      (torusHMinusOneNorm f) 0 := by
  have hzero : torusHMinusOneNorm (d := d) (fun _ => 0) = 0 := by
    simp [torusHMinusOneNorm, mFourierCoeff]
  have hVel : Tendsto (fun h => torusHMinusOneNorm
      (fun y => ((1 + (0 + h)) * f y - (1 + 0) * f y) / h - f y)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    have e : (fun y => ((1 + (0 + h)) * f y - (1 + 0) * f y) / h - f y) = fun _ => 0 := by
      funext y; field_simp; ring
    rw [e, hzero]
  have e1 : (fun y => (1 + (0 : ℝ)) * f y) = f := by funext y; simp
  have hpos : torusHMinusOneNorm (fun y => (1 + (0 : ℝ)) * f y) ≠ 0 := by rw [e1]; exact hne
  have h := torusHMinusOneNorm_hasDerivAt (fun s y => (1 + s) * f y) (fun _ => f) 0
    (fun s => continuous_const.mul hf) hf hVel hpos
  refine h.congr_deriv ?_
  show torusHMinusOneInner (fun y => (1 + (0 : ℝ)) * f y) f /
    torusHMinusOneNorm (fun y => (1 + (0 : ℝ)) * f y) = torusHMinusOneNorm f
  rw [e1, inner_self f hf]
  field_simp

open CoelestisTest.Microstructure.KohnOttoTorusCoarsening in
/-- Non-vacuity and known answer with the witness `u₀`: along `u(s) = (1 + s) u₀` the length has
derivative `‖u₀‖_{Ḣ⁻¹}` at `s = 0`. -/
example : HasDerivAt (fun s : ℝ => torusHMinusOneNorm (fun y => (1 + s) * u0 y))
    (torusHMinusOneNorm u0) 0 :=
  ray_deriv u0 u0_continuous u0_norm_ne_zero

end CoelestisTest.Microstructure.KohnOttoTorusLengthDerivative
