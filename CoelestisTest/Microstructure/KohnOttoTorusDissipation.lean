import Coelestis.Microstructure.KohnOttoTorusDissipation

/-!
# Tests for MK-15 · Energy dissipation of smooth Cahn–Hilliard solutions on the torus

Known answers on the circle `𝕋¹` with `C(x) = cos 2πx`, `S(x) = sin 2πx` (coordinate partials
`∂C = -2πS`, `∂S = 2πC`, checked here from the definitions):
* `∫ S = 0` from `integral_torusPartial_eq_zero`;
* `∫ S² = 1/2` from `torus_integration_by_parts` (`∫ S² = ∫ C²`) and `C² + S² = 1`;
* `‖ΔC‖²_{Ḣ⁻¹} = ∫ |∇C|² = 2π²` from `torusHMinusOneNorm_sq_laplacian`, hence
  `‖C‖²_{Ḣ⁻¹} = 1/(8π²)` (the Fourier coefficients of `C` are `1/2` at `k = ±1`).
Non-vacuity: the path `u(t) = t C` satisfies the hypotheses of the `Ḣ⁻¹` velocity theorem; every
constant state `u ≡ c` (with `μ ≡ 2c³ - 2c`) is a smooth Cahn–Hilliard solution and satisfies all
hypotheses of the dissipation identity and of mass conservation.

Not instantiated: `chTorus_coarsening_cahnHilliard`. Its hypotheses ask for a nonconstant
Cahn–Hilliard solution with zero mean and `E(0) ≤ 1/48` on `[0, T]` with `T` long enough; no such
solution is available in closed form, and existence theory for the equation is not formalized.
Its components are tested here and in the `KohnOttoTorusCoarsening` and
`KohnOttoTorusGradientFlow` tests.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Real Filter
open scoped Topology
open Coelestis.Microstructure

noncomputable section

namespace CoelestisTest.Microstructure.KohnOttoTorusDissipation

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- `cos 2πx` and `sin 2πx` on the circle. -/
private def cs (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).re
private def sn (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).im

private theorem fourier_one_coe (t : ℝ) :
    AddCircle.fourier 1 (t : UnitAddCircle) = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; ring

private theorem cs_coe (t : ℝ) : cs (t : UnitAddCircle) = Real.cos (2 * π * t) := by
  rw [cs, fourier_one_coe, Complex.exp_ofReal_mul_I_re]

private theorem sn_coe (t : ℝ) : sn (t : UnitAddCircle) = Real.sin (2 * π * t) := by
  rw [sn, fourier_one_coe, Complex.exp_ofReal_mul_I_im]

private theorem cs_continuous : Continuous cs :=
  Complex.continuous_re.comp (AddCircle.fourier 1).continuous
private theorem sn_continuous : Continuous sn :=
  Complex.continuous_im.comp (AddCircle.fourier 1).continuous

private theorem cs_sq_add_sn_sq (x : UnitAddCircle) : cs x ^ 2 + sn x ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [cs_coe, sn_coe, Real.cos_sq_add_sin_sq]

/-- A circle function lifted from a differentiable function of `ℝ` has the lifted derivative as
its coordinate partial. -/
private theorem partial_of_lift (F G : UnitAddCircle → ℝ) (φ φ' : ℝ → ℝ)
    (hF : ∀ t : ℝ, F t = φ t) (hG : ∀ t : ℝ, G t = φ' t) (hφ : ∀ t, HasDerivAt φ (φ' t) t) :
    TorusPartial (fun y : UnitAddTorus (Fin 1) => F (y 0)) (fun y => G (y 0)) 0 := by
  intro y
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (y 0)
  have hfun : (fun s : ℝ => F ((y + torusProj (Pi.single (0 : Fin 1) s)) 0)) =
      fun s => φ (x + s) := by
    funext s
    have e : (y + torusProj (Pi.single (0 : Fin 1) s)) 0 = ((x + s : ℝ) : UnitAddCircle) := by
      simp only [Pi.add_apply, torusProj, Pi.single_eq_same]
      rw [AddCircle.coe_add, ← hx]
    rw [e, hF]
  show HasDerivAt (fun s : ℝ => F ((y + torusProj (Pi.single (0 : Fin 1) s)) 0)) (G (y 0)) 0
  rw [hfun, ← hx]
  have h : HasDerivAt (fun s => φ (x + s)) (φ' x) 0 :=
    HasDerivAt.comp_const_add x 0 (by simpa using hφ x)
  rw [show (QuotientAddGroup.mk x : UnitAddCircle) = ((x : ℝ) : UnitAddCircle) from rfl, hG]
  exact h

private def C1 (y : UnitAddTorus (Fin 1)) : ℝ := cs (y 0)
private def S1 (y : UnitAddTorus (Fin 1)) : ℝ := sn (y 0)

private theorem C1_continuous : Continuous C1 := cs_continuous.comp (continuous_apply 0)
private theorem S1_continuous : Continuous S1 := sn_continuous.comp (continuous_apply 0)

private theorem hasDerivAt_cos2pi (a : ℝ) (t : ℝ) :
    HasDerivAt (fun t => a * Real.cos (2 * π * t)) (-(2 * π * a) * Real.sin (2 * π * t)) t := by
  have h := (((hasDerivAt_id t).const_mul (2 * π)).cos).const_mul a
  refine h.congr_deriv ?_
  simp; ring

private theorem hasDerivAt_sin2pi (a : ℝ) (t : ℝ) :
    HasDerivAt (fun t => a * Real.sin (2 * π * t)) (2 * π * a * Real.cos (2 * π * t)) t := by
  have h := (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul a
  refine h.congr_deriv ?_
  simp; ring

/-- `∂ (a C) = -2πa S`. -/
private theorem C1_partial (a : ℝ) :
    TorusPartial (fun y => a * C1 y) (fun y => -(2 * π * a) * S1 y) 0 :=
  partial_of_lift (fun x => a * cs x) (fun x => -(2 * π * a) * sn x) _ _
    (fun t => by simp only [cs_coe]) (fun t => by simp only [sn_coe]) (hasDerivAt_cos2pi a)

/-- `∂ (a S) = 2πa C`. -/
private theorem S1_partial (a : ℝ) :
    TorusPartial (fun y => a * S1 y) (fun y => 2 * π * a * C1 y) 0 :=
  partial_of_lift (fun x => a * sn x) (fun x => 2 * π * a * cs x) _ _
    (fun t => by simp only [sn_coe]) (fun t => by simp only [cs_coe]) (hasDerivAt_sin2pi a)

private theorem C1_partial_one : TorusPartial C1 (fun y => -(2 * π) * S1 y) 0 := by
  have h := C1_partial 1
  simp only [one_mul, mul_one] at h
  exact h

/-- Known answer: `∫ sin 2πx = 0`, from the vanishing integral of a partial derivative. -/
example : ∫ y, S1 y = 0 := by
  have h := integral_torusPartial_eq_zero C1 (fun y => -(2 * π) * S1 y) 0 C1_continuous
    (continuous_const.mul S1_continuous) C1_partial_one
  rw [integral_const_mul] at h
  have hpi : -(2 * π) ≠ 0 := by have := Real.pi_pos; linarith
  exact (mul_eq_zero.1 h).resolve_left hpi

private theorem S1_sq : ∫ y, S1 y ^ 2 = 1 / 2 := by
  have hS := S1_partial 1
  simp only [one_mul, mul_one] at hS
  have h := torus_integration_by_parts C1 (fun y => -(2 * π) * S1 y) S1 (fun y => 2 * π * C1 y) 0
    C1_continuous (continuous_const.mul S1_continuous) S1_continuous
    (continuous_const.mul C1_continuous) C1_partial_one hS
  have i1 : Integrable fun y => S1 y ^ 2 :=
    (S1_continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable fun y => C1 y ^ 2 :=
    (C1_continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ y, -(2 * π) * S1 y * S1 y = -(2 * π) * ∫ y, S1 y ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  have e2 : ∫ y, C1 y * (2 * π * C1 y) = 2 * π * ∫ y, C1 y ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  rw [e1, e2] at h
  have hpi := Real.pi_pos
  have hsame : ∫ y, S1 y ^ 2 = ∫ y, C1 y ^ 2 := by nlinarith
  have hone : ∫ y, (C1 y ^ 2 + S1 y ^ 2) = 1 := by
    have : (fun y => C1 y ^ 2 + S1 y ^ 2) = fun _ => (1 : ℝ) := by
      funext y; exact cs_sq_add_sn_sq (y 0)
    rw [this]; simp
  rw [integral_add i2 i1] at hone
  linarith

/-- Known answer: `∫ sin² 2πx = 1/2`, from integration by parts. -/
example : ∫ y, S1 y ^ 2 = 1 / 2 := S1_sq

/-- Known answer: `‖Δ cos 2πx‖²_{Ḣ⁻¹} = ∫ |∇ cos 2πx|² = 2π²`. -/
private theorem laplacian_C1 :
    torusHMinusOneNorm (fun y => ∑ _j : Fin 1, -(4 * π ^ 2) * C1 y) ^ 2 = 2 * π ^ 2 := by
  have hM : TorusPartial (fun y => -(2 * π) * S1 y) (fun y => -(4 * π ^ 2) * C1 y) 0 := by
    have h := S1_partial (-(2 * π))
    have e : (fun y => 2 * π * -(2 * π) * C1 y) = fun y => -(4 * π ^ 2) * C1 y := by
      funext y; ring
    rw [e] at h; exact h
  have h := torusHMinusOneNorm_sq_laplacian C1 (fun y _ => -(2 * π) * S1 y)
    (fun y _ => -(4 * π ^ 2) * C1 y) C1_continuous
    (continuous_pi fun _ => continuous_const.mul S1_continuous)
    (continuous_pi fun _ => continuous_const.mul C1_continuous)
    (fun j => by rw [Subsingleton.elim j 0]; exact C1_partial_one)
    (fun j => by rw [Subsingleton.elim j 0]; exact hM)
  rw [h]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have e : (fun y => (-(2 * π) * S1 y) ^ 2) = fun y => 4 * π ^ 2 * S1 y ^ 2 := by
    funext y; ring
  rw [e, integral_const_mul, S1_sq]; ring

example : torusHMinusOneNorm (fun y => ∑ _j : Fin 1, -(4 * π ^ 2) * C1 y) ^ 2 = 2 * π ^ 2 :=
  laplacian_C1

/-- Known answer: `‖cos 2πx‖²_{Ḣ⁻¹} = 1/(8π²)`. -/
example : torusHMinusOneNorm C1 ^ 2 = 1 / (8 * π ^ 2) := by
  have h := laplacian_C1
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [torusHMinusOneNorm_smul C1 C1_continuous, mul_pow, sq_abs] at h
  have hpi := Real.pi_pos
  have hp : (0 : ℝ) < (4 * π ^ 2) ^ 2 := by positivity
  rw [neg_sq] at h
  field_simp
  nlinarith

/-- Non-vacuity of `torusHMinusOneNorm_slope_tendsto`: the path `u(t) = t cos 2πx` has velocity
`cos 2πx`. -/
example (t : ℝ) :
    Tendsto (fun h => torusHMinusOneNorm (fun y => ((t + h) * C1 y - t * C1 y) / h - C1 y))
      (𝓝[≠] 0) (𝓝 0) :=
  torusHMinusOneNorm_slope_tendsto (fun s y => s * C1 y) (fun _ y => C1 y) t
    (continuous_fst.mul (C1_continuous.comp continuous_snd)) (C1_continuous.comp continuous_snd)
    (fun s y => by simpa using (hasDerivAt_id s).mul_const (C1 y))

/-- Constant states are smooth Cahn–Hilliard solutions; the dissipation identity holds with
`E' = -‖0‖² = 0`. -/
example (ε c t : ℝ) :
    HasDerivAt (fun s => chTorusEnergy (d := Fin 2) ε ((fun _ _ => c) s) ((fun _ _ _ => 0) s))
      (-torusHMinusOneNorm ((fun (_ : ℝ) (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) t) ^ 2) t :=
  chTorusEnergy_hasDerivAt_cahnHilliard ε (fun _ _ => c) (fun _ _ => 0) (fun _ _ => 2 * c ^ 3 - 2 * c)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) continuous_const
    continuous_const continuous_const (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ _ => hasDerivAt_const _ _)
    (fun _ _ _ => hasDerivAt_const _ _) (fun _ _ _ => hasDerivAt_const _ _)
    (fun _ _ _ => hasDerivAt_const _ _) (fun _ _ _ => hasDerivAt_const _ _)
    (fun _ _ => by simp) (fun _ _ => by simp) t

/-- Known answer: the energy of a constant state `c` is `(1 - c²)²/2` and its `Ḣ⁻¹` dissipation
is zero. -/
example (ε c : ℝ) : chTorusEnergy (d := Fin 2) ε (fun _ => c) (fun _ _ => 0) = (1 - c ^ 2) ^ 2 / 2 ∧
    torusHMinusOneNorm (d := Fin 2) (fun _ => 0) = 0 := by
  constructor
  · simp [chTorusEnergy]
  · simp [torusHMinusOneNorm, mFourierCoeff]

/-- Non-vacuity of `chTorus_mean_conserved` for a constant state. -/
example (c t : ℝ) : ∫ _y : UnitAddTorus (Fin 2), c = ∫ _y : UnitAddTorus (Fin 2), c :=
  chTorus_mean_conserved (fun _ _ => c) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    continuous_const continuous_const (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ => hasDerivAt_const _ _) (fun _ _ _ => hasDerivAt_const _ _) (fun _ _ => by simp) t

end CoelestisTest.Microstructure.KohnOttoTorusDissipation
