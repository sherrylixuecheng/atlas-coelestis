import Coelestis.CondensedMatter.TKNNCompositeEdgeGauge
import Coelestis.Electromagnetism.FaradayRectangleEMF
import Coelestis.SolidElectronic.WannierCompositeFrameCurvature

/-!
# CD-12 · Chern integrality for a composite occupied projector

A twice continuously differentiable rectangular orthonormal frame gives the
occupied projector on a momentum square of side 2π. Opposite edges are
identified by differentiable unitary matrices with supplied differentiable real
determinant phase lifts. The projector trace curvature integrates to 2π times
an integer, even when a basis of individual isolated occupied bands is unavailable.

We use the positive imaginary-part convention for the trace connection. The
counterclockwise boundary gives the right-edge determinant phase increment
minus the top-edge increment. The two corner identifications make this
difference an integer multiple of 2π. Equality of the occupied projectors on opposite edges
also suffices: it determines the transition matrices from the overlaps of the
two frames, and their determinants have differentiable phase lifts. A smooth
frame on the square is still supplied.
-/

set_option autoImplicit false

open MeasureTheory Set Coelestis.Electromagnetism Coelestis.SolidElectronic
open scoped Matrix ComplexConjugate

namespace Coelestis.CondensedMatter

local notation "τ" => (2 * Real.pi)

private theorem composite_boundary_integral (A B : ℝ × ℝ → ℝ)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) :
    (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, berryConnectionCurl A B (x, y)) =
      (∫ y in (0 : ℝ)..τ, (B (τ, y) - B (0, y))) -
      (∫ x in (0 : ℝ)..τ, (A (x, τ) - A (x, 0))) := by
  have hτ : 0 ≤ τ := by positivity
  have hCurl : Continuous (berryConnectionCurl A B) :=
    ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hRectangle : (∫ k in Icc ((0 : ℝ), (0 : ℝ)) (τ, τ), berryConnectionCurl A B k) =
      ∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, berryConnectionCurl A B (x, y) := by
    rw [← Set.Icc_prod_Icc, Measure.volume_eq_prod,
      setIntegral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact hCurl.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    simp_rw [intervalIntegral.integral_of_le hτ, integral_Icc_eq_integral_Ioc]
  have hAedge (y : ℝ) : IntervalIntegrable (fun x => A (x, y)) volume 0 τ :=
    (hA.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hBedge (x : ℝ) : IntervalIntegrable (fun y => B (x, y)) volume 0 τ :=
    (hB.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [← hRectangle, ← show rectEMF A B 0 τ 0 τ =
    ∫ k in Icc ((0 : ℝ), (0 : ℝ)) (τ, τ), berryConnectionCurl A B k from
      rectEMF_eq_integral_curl A B 0 τ 0 τ hτ hτ hA hB, rectEMF,
    intervalIntegral.integral_sub (hBedge τ) (hBedge 0),
    intervalIntegral.integral_sub (hAedge τ) (hAedge 0)]
  ring

private theorem composite_corner_winding {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (Gx Gy : ℝ → Matrix r r ℂ) (α β : ℝ → ℝ)
    (hOrigin : (U (0, 0))ᴴ * U (0, 0) = 1)
    (hRight : ∀ y, U (τ, y) = U (0, y) * Gx y)
    (hTop : ∀ x, U (x, τ) = U (x, 0) * Gy x)
    (hDetX : ∀ y, (Gx y).det = Complex.exp ((α y : ℂ) * Complex.I))
    (hDetY : ∀ x, (Gy x).det = Complex.exp ((β x : ℂ) * Complex.I)) :
    ∃ C : ℤ, (α τ - α 0) - (β τ - β 0) = τ * C := by
  have hCorner : U (0, 0) * (Gy 0 * Gx τ) = U (0, 0) * (Gx 0 * Gy τ) := by
    calc
      _ = U (τ, τ) := by rw [← Matrix.mul_assoc, ← hTop 0, ← hRight τ]
      _ = _ := by rw [← Matrix.mul_assoc, ← hRight 0, ← hTop τ]
  have hTransitions : Gy 0 * Gx τ = Gx 0 * Gy τ := by
    have h := congrArg (fun M : Matrix n r ℂ => (U (0, 0))ᴴ * M) hCorner
    simpa only [← Matrix.mul_assoc, hOrigin, Matrix.one_mul] using h
  have hExp : Complex.exp ((β 0 : ℂ) * Complex.I + (α τ : ℂ) * Complex.I) =
      Complex.exp ((α 0 : ℂ) * Complex.I + (β τ : ℂ) * Complex.I) := by
    have h := congrArg Matrix.det hTransitions
    simpa only [Matrix.det_mul, hDetX, hDetY, Complex.exp_add] using h
  obtain ⟨C, hC⟩ := Complex.exp_eq_exp_iff_exists_int.mp hExp
  refine ⟨C, ?_⟩
  rw [← Complex.ofReal_ofNat] at hC
  have him := congrArg Complex.im hC
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, mul_zero, add_zero, zero_mul, sub_zero, mul_one] at him
  linarith

/-- The integrated trace curvature is 2π times the determinant winding of
the unitary transition matrices, with the right-edge increment taken positively. -/
theorem tknn_composite_projector_flux_integer {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (Gx Gy : ℝ → Matrix r r ℂ) (α β : ℝ → ℝ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hGx : ∀ i j, ContDiff ℝ 1 (fun y => Gx y i j))
    (hGy : ∀ i j, ContDiff ℝ 1 (fun x => Gy x i j))
    (hUnitX : ∀ y, (Gx y)ᴴ * Gx y = 1)
    (hUnitY : ∀ x, (Gy x)ᴴ * Gy x = 1)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y, U (τ, y) = U (0, y) * Gx y)
    (hTop : ∀ x, U (x, τ) = U (x, 0) * Gy x)
    (hDetX : ∀ y, (Gx y).det = Complex.exp ((α y : ℂ) * Complex.I))
    (hDetY : ∀ x, (Gy x).det = Complex.exp ((β x : ℂ) * Complex.I)) :
    ∃ C : ℤ,
      (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ,
        wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) (x, y)) =
        τ * C ∧
      (α τ - α 0) - (β τ - β 0) = τ * C := by
  let A := tknnCompositeConnection U (1, 0)
  let B := tknnCompositeConnection U (0, 1)
  have hConn (v : ℝ × ℝ) : ContDiff ℝ 1 (tknnCompositeConnection U v) := by
    unfold tknnCompositeConnection berrySectionConnection
    apply Complex.imCLM.contDiff.comp
    apply ContDiff.sum
    intro p _
    have hp := hSmooth p.1 p.2
    exact (Complex.conjCLE.contDiff.comp (hp.of_le (by norm_num))).mul
      ((hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hR (y : ℝ) : B (τ, y) - B (0, y) = deriv α y :=
    tknn_composite_right_connection_shift U Gx α τ hSmooth hIso hGx hUnitX hα hRight hDetX y
  have hT (x : ℝ) : A (x, τ) - A (x, 0) = deriv β x :=
    tknn_composite_top_connection_shift U Gy β τ hSmooth hIso hGy hUnitY hβ hTop hDetY x
  have hIntegral (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
      (∫ t in (0 : ℝ)..τ, deriv θ t) = θ τ - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hθ.differentiable one_ne_zero t).hasDerivAt)
      (hθ.continuous_deriv_one.intervalIntegrable _ _)
  obtain ⟨C, hC⟩ := composite_corner_winding U Gx Gy α β (hIso (0, 0)) hRight hTop
    hDetX hDetY
  refine ⟨C, ?_, hC⟩
  calc
    _ = (∫ y in (0 : ℝ)..τ, (B (τ, y) - B (0, y))) -
        (∫ x in (0 : ℝ)..τ, (A (x, τ) - A (x, 0))) := by
      simp only [wannier_composite_projector_curvature_eq_curl U hSmooth hIso]
      exact composite_boundary_integral A B (hConn (1, 0)) (hConn (0, 1))
    _ = τ * C := by
      simp only [hR, hT, hIntegral α hα, hIntegral β hβ, hC]

private theorem composite_transition {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (L R : ℝ → Matrix n r ℂ)
    (hL : ∀ i j, ContDiff ℝ 1 (fun t => L t i j))
    (hR : ∀ i j, ContDiff ℝ 1 (fun t => R t i j))
    (hIso : ∀ t, (R t)ᴴ * R t = 1)
    (hSame : ∀ t, R t * (R t)ᴴ = L t * (L t)ᴴ) :
    ∃ G : ℝ → Matrix r r ℂ,
      (∀ i j, ContDiff ℝ 1 (fun t => G t i j)) ∧
      (∀ t, (G t)ᴴ * G t = 1) ∧
      (∀ t, R t = L t * G t) := by
  let G (t : ℝ) : Matrix r r ℂ := (L t)ᴴ * R t
  have hSeam (t : ℝ) : R t = L t * G t := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, ← hSame, Matrix.mul_assoc, hIso, Matrix.mul_one]
  refine ⟨G, ?_, ?_, hSeam⟩
  · intro i j
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiff.sum fun m _ => (Complex.conjCLE.contDiff.comp (hL m i)).mul (hR m j)
  · intro t
    calc
      (G t)ᴴ * G t = (R t)ᴴ * (L t * G t) := by
        dsimp only [G]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [← hSeam, hIso]

/-- A smooth orthonormal frame for an edge-periodic projector gives integer total
projector curvature. The unitary edge transitions and their phase lifts follow
from the projector edge equalities. -/
theorem tknn_composite_periodic_projector_flux_integer {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hPeriodicX : ∀ y, U (τ, y) * (U (τ, y))ᴴ = U (0, y) * (U (0, y))ᴴ)
    (hPeriodicY : ∀ x, U (x, τ) * (U (x, τ))ᴴ = U (x, 0) * (U (x, 0))ᴴ) :
    ∃ C : ℤ,
      (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ,
        wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) (x, y)) =
        τ * C := by
  have hAxis (k : ℝ → ℝ × ℝ) (hk : ContDiff ℝ 1 k) (i : n) (j : r) :
      ContDiff ℝ 1 (fun t => U (k t) i j) :=
    ((hSmooth i j).of_le (by norm_num)).comp hk
  obtain ⟨Gx, hGx, hUnitX, hRight⟩ :=
    composite_transition (fun y => U (0, y)) (fun y => U (τ, y))
      (hAxis (fun y => (0, y)) (by fun_prop)) (hAxis (fun y => (τ, y)) (by fun_prop))
      (fun y => hIso (τ, y)) hPeriodicX
  obtain ⟨Gy, hGy, hUnitY, hTop⟩ :=
    composite_transition (fun x => U (x, 0)) (fun x => U (x, τ))
      (hAxis (fun x => (x, 0)) (by fun_prop)) (hAxis (fun x => (x, τ)) (by fun_prop))
      (fun x => hIso (x, τ)) hPeriodicY
  obtain ⟨α, hα, hDetX⟩ := tknn_composite_det_phase_lift Gx hGx hUnitX
  obtain ⟨β, hβ, hDetY⟩ := tknn_composite_det_phase_lift Gy hGy hUnitY
  obtain ⟨C, hFlux, _⟩ := tknn_composite_projector_flux_integer
    U Gx Gy α β hSmooth hIso hGx hGy hUnitX hUnitY hα hβ hRight hTop hDetX hDetY
  exact ⟨C, hFlux⟩

end Coelestis.CondensedMatter
