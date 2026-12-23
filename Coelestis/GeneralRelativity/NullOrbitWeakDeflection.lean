import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Weak deflection in the linearized Schwarzschild null orbit (GR-46)

Start from the normalized orbital equation u'' + u = 3ε u² with
unperturbed profile cos φ. The chosen symmetric first-order correction
solves the forced linear equation. The outgoing zero of the truncated
orbit gives a deflection derivative of four at ε = 0, where ε = GM/(bc²).
The exit angle is tied to the truncated profile for ε in a neighborhood of zero.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The symmetric first-order correction for the normalized Schwarzschild null orbit. -/
noncomputable def nullOrbitFirstCorrection (φ : ℝ) : ℝ :=
  3 / 2 - Real.cos (2 * φ) / 2

/-- Candidate outgoing cosine of the first-order profile, rationalized at ε = 0. -/
noncomputable def firstOrderNullExitCos (ε : ℝ) : ℝ :=
  -4 * ε / (1 + Real.sqrt (1 + 8 * ε ^ 2))

/-- The symmetric first-order correction solves the normalized forcing equation. -/
theorem schwarzschild_null_orbit_first_correction (φ : ℝ) :
    deriv (deriv nullOrbitFirstCorrection) φ + nullOrbitFirstCorrection φ = 3 * Real.cos φ ^ 2 := by
  have h (x : ℝ) : HasDerivAt nullOrbitFirstCorrection (Real.sin (2 * x)) x := by
    have hC := ((hasDerivAt_id' x).const_mul 2).cos
    exact ((hC.div_const 2).const_sub (3 / 2)).congr_deriv (by ring)
  have hS := ((hasDerivAt_id' φ).const_mul 2).sin
  rw [show deriv nullOrbitFirstCorrection = _ from funext fun x => (h x).deriv, hS.deriv]
  unfold nullOrbitFirstCorrection
  rw [Real.cos_two_mul]
  ring

/-- The symmetric first-order zero yields the weak-deflection coefficient 4. -/
theorem schwarzschild_first_order_deflection_derivative :
    HasDerivAt (fun ε => 2 * Real.arccos (firstOrderNullExitCos ε) - Real.pi) 4 0 := by
  have hSq := ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 8 |>.const_add 1
  have hRoot := hSq.sqrt (by norm_num)
  have hDen := hRoot.const_add 1
  have hNum := (hasDerivAt_id' (0 : ℝ)).const_mul (-4)
  have hDiv : HasDerivAt firstOrderNullExitCos (-2) 0 := by
    exact (hNum.div hDen (by norm_num)).congr_deriv (by norm_num)
  have hZero : firstOrderNullExitCos 0 = 0 := by simp [firstOrderNullExitCos]
  have hArc := (Real.hasDerivAt_arccos (x := firstOrderNullExitCos 0)
    (by rw [hZero]; norm_num) (by rw [hZero]; norm_num)).comp 0 hDiv
  refine ((hArc.const_mul 2).sub_const Real.pi).congr_deriv ?_
  norm_num [hZero]

/-- The candidate cosine solves the algebraic exit equation of the truncated orbit. -/
theorem schwarzschild_first_order_exit_equation (ε : ℝ) :
    firstOrderNullExitCos ε + ε * (2 - firstOrderNullExitCos ε ^ 2) = 0 := by
  let s := Real.sqrt (1 + 8 * ε ^ 2)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 8 * ε ^ 2 by positivity)
  have hDen : 1 + s ≠ 0 := by dsimp [s]; positivity
  change -4 * ε / (1 + s) + ε * (2 - (-4 * ε / (1 + s)) ^ 2) = 0
  field_simp
  change s ^ 2 = 1 + 8 * ε ^ 2 at hs
  linear_combination (2 * ε) * hs

private theorem nullOrbitFirstCorrection_eq (φ : ℝ) :
    nullOrbitFirstCorrection φ = 2 - Real.cos φ ^ 2 := by
  unfold nullOrbitFirstCorrection
  rw [Real.cos_two_mul]
  ring

/-- Near zero, the angle used in the deflection formula is a zero of the truncated orbit. -/
theorem schwarzschild_first_order_profile_at_exit {ε : ℝ}
    (hε : ε ∈ Set.Icc (-(1 / 4)) (1 / 4)) :
    Real.cos (Real.arccos (firstOrderNullExitCos ε)) +
      ε * nullOrbitFirstCorrection (Real.arccos (firstOrderNullExitCos ε)) = 0 := by
  have hDen : 0 < 1 + Real.sqrt (1 + 8 * ε ^ 2) := by positivity
  have hLower : -1 ≤ firstOrderNullExitCos ε := by
    unfold firstOrderNullExitCos
    apply (le_div_iff₀ hDen).2
    nlinarith [Real.sqrt_nonneg (1 + 8 * ε ^ 2), hε.2]
  have hUpper : firstOrderNullExitCos ε ≤ 1 := by
    unfold firstOrderNullExitCos
    apply (div_le_iff₀ hDen).2
    nlinarith [Real.sqrt_nonneg (1 + 8 * ε ^ 2), hε.1]
  rw [nullOrbitFirstCorrection_eq, Real.cos_arccos hLower hUpper]
  exact schwarzschild_first_order_exit_equation ε

def pointLensEquation (β θ θE : ℝ) : Prop := θ ^ 2 - β * θ - θE ^ 2 = 0
noncomputable def pointLensImagePlus (β θE : ℝ) : ℝ := (β + Real.sqrt (β ^ 2 + 4 * θE ^ 2)) / 2
noncomputable def pointLensImageMinus (β θE : ℝ) : ℝ := (β - Real.sqrt (β ^ 2 + 4 * θE ^ 2)) / 2

theorem point_lens_equation_of_deflection_geometry {β θ θE α : ℝ}
    (hDeflect : α * θ = θE ^ 2) (hGeom : β = θ - α) : pointLensEquation β θ θE := by
  dsimp [pointLensEquation]
  nlinarith [congrArg (fun x : ℝ => x * θ) hGeom]

theorem point_lens_image_roots {β θE : ℝ} (hθE : 0 ≤ θE) :
    pointLensEquation β (pointLensImagePlus β θE) θE ∧ pointLensEquation β (pointLensImageMinus β θE) θE := by
  have hs : (Real.sqrt (β ^ 2 + 4 * θE ^ 2)) ^ 2 = β ^ 2 + 4 * θE ^ 2 := by rw [Real.sq_sqrt]; positivity
  constructor <;> dsimp [pointLensEquation, pointLensImagePlus, pointLensImageMinus] <;> nlinarith

theorem point_lens_image_sum_product (β θE : ℝ) :
    pointLensImagePlus β θE + pointLensImageMinus β θE = β ∧ pointLensImagePlus β θE * pointLensImageMinus β θE = -θE ^ 2 := by
  have hs : (Real.sqrt (β ^ 2 + 4 * θE ^ 2)) ^ 2 = β ^ 2 + 4 * θE ^ 2 := by rw [Real.sq_sqrt]; positivity
  constructor
  · dsimp [pointLensImagePlus, pointLensImageMinus]; ring
  · dsimp [pointLensImagePlus, pointLensImageMinus]; nlinarith

theorem point_lens_einstein_ring_pair {θE : ℝ} (hθE : 0 ≤ θE) :
    pointLensImagePlus 0 θE = θE ∧ pointLensImageMinus 0 θE = -θE := by
  have hs : Real.sqrt (4 * θE ^ 2) = 2 * θE := by
    rw [show 4 * θE ^ 2 = (2 * θE) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  constructor
  · norm_num [pointLensImagePlus, hs]
  · norm_num [pointLensImageMinus, hs]
    ring

end Coelestis.GeneralRelativity
