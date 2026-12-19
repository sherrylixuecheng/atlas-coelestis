import Coelestis.Elasticity.KelvinKernelDerivative
import Coelestis.Elasticity.KelvinOffPoleNavier

/-!
# EA-21 · Exact Kelvin traction on a sphere

Apply the directional derivative of the Kelvin displacement to each
Cartesian basis vector. The three contractions of this gradient determine
the Lamé traction on an enclosing sphere. Its averaged resultant is the
negative of the source force when the angular average has the spherical
second moment. This supplies the flux of the actual kernel at every radius.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Actual Lamé traction of the Kelvin displacement at r n, contracted
with the supplied unit normal n. -/
noncomputable def kelvinSphereTraction (μ lam ν r : ℝ) (F n : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  let D := fun i j => kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j
    (fun k => r * n k)
  lam * (∑ j, D j j) * n i +
    μ * ((∑ j, D i j * n j) + ∑ j, D j i * n j)

private theorem kelvin_gradient_on_sphere (μ ν r : ℝ) (F n : Fin 3 → ℝ)
    (hA : 0 < 16 * Real.pi * μ * (1 - ν)) (hr : 0 < r)
    (hn : ∑ k, n k ^ 2 = 1) (i j : Fin 3) :
    kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j (fun k => r * n k) =
      (-(3 - 4 * ν) * F i * n j + F j * n i +
        (n ⬝ᵥ F) * (if i = j then 1 else 0) - 3 * n j * (n ⬝ᵥ F) * n i) /
        (16 * Real.pi * μ * (1 - ν) * r ^ 2) := by
  have hsq (t : ℝ) :
      (∑ k, kelvinTranslate (fun k => r * n k) j t k ^ 2) =
        r ^ 2 + 2 * r * n j * t + t ^ 2 := by
    simp only [Fin.sum_univ_three] at hn
    fin_cases j <;> norm_num [kelvinTranslate, Fin.sum_univ_three] <;>
      linear_combination r ^ 2 * hn
  have hdot (t : ℝ) :
      (∑ k, kelvinTranslate (fun k => r * n k) j t k * F k) =
        r * (n ⬝ᵥ F) + t * F j := by
    fin_cases j <;> norm_num [kelvinTranslate, dotProduct, Fin.sum_univ_three] <;> ring
  have heq :
      (fun t => kelvinDisplacement μ ν F (kelvinTranslate (fun k => r * n k) j t) i) =
      kelvinRay (16 * Real.pi * μ * (1 - ν)) ν r (n j) 1
        (F i) (n i) (if i = j then 1 else 0) (n ⬝ᵥ F) (F j) := by
    funext t
    simp only [kelvinDisplacement, kelvinInvRadius, hsq, hdot]
    simp only [kelvinRay, kelvinTranslate, one_mul, div_eq_mul_inv, inv_pow]
    ring
  rw [kelvinPartial, heq, (kelvinRay_derivative _ ν r (n j) 1 (F i) (n i)
    (if i = j then 1 else 0) (n ⬝ᵥ F) (F j) hA hr).deriv]

set_option maxHeartbeats 600000 in
/-- The pointwise spherical traction has one constant and one quadrupole term. -/
theorem kelvin_sphere_traction_formula (μ lam ν r : ℝ) (F n : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hn : ∑ k, n k ^ 2 = 1) (i : Fin 3) :
    kelvinSphereTraction μ lam ν r F n i =
      (μ * (4 * ν - 2) * F i - 6 * μ * (n ⬝ᵥ F) * n i) /
        (16 * Real.pi * μ * (1 - ν) * r ^ 2) := by
  have hν' : 0 < 1 - ν := by linarith
  have hA : 0 < 16 * Real.pi * μ * (1 - ν) := by positivity
  let S := n ⬝ᵥ F
  let A := 16 * Real.pi * μ * (1 - ν) * r ^ 2
  let numerator := fun i j => -(3 - 4 * ν) * F i * n j + F j * n i +
    S * (if i = j then 1 else 0) - 3 * n j * S * n i
  have hGrad (i j : Fin 3) :
      kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j (fun k => r * n k) =
        numerator i j / A := kelvin_gradient_on_sphere μ ν r F n hA hr hn i j
  have hS : F 0 * n 0 + F 1 * n 1 + F 2 * n 2 = S := by
    simp [S, dotProduct, Fin.sum_univ_three, mul_comm]
  simp only [Fin.sum_univ_three] at hn
  have hN : ∑ j, numerator i j * n j = -((3 - 4 * ν) * F i) - S * n i := by
    fin_cases i <;> norm_num [numerator, Fin.sum_univ_three]
    · linear_combination (-(3 - 4 * ν) * F 0 - 3 * S * n 0) * hn + n 0 * hS
    · linear_combination (-(3 - 4 * ν) * F 1 - 3 * S * n 1) * hn + n 1 * hS
    · linear_combination (-(3 - 4 * ν) * F 2 - 3 * S * n 2) * hn + n 2 * hS
  have hT : ∑ j, numerator j i * n j = F i - (5 - 4 * ν) * S * n i := by
    fin_cases i <;> norm_num [numerator, Fin.sum_univ_three]
    · linear_combination (F 0 - 3 * S * n 0) * hn - (3 - 4 * ν) * n 0 * hS
    · linear_combination (F 1 - 3 * S * n 1) * hn - (3 - 4 * ν) * n 1 * hS
    · linear_combination (F 2 - 3 * S * n 2) * hn - (3 - 4 * ν) * n 2 * hS
  have hD : ∑ j, numerator j j = (4 * ν - 2) * S := by
    norm_num [numerator, Fin.sum_univ_three]
    linear_combination (4 * ν - 2) * hS - 3 * S * hn
  have hLam' : lam * (4 * ν - 2) = -4 * μ * ν := by
    linear_combination -2 * hLam
  simp only [kelvinSphereTraction, hGrad, div_mul_eq_mul_div, ← Finset.sum_div, hD, hN, hT]
  change lam * ((4 * ν - 2) * S / A) * n i +
    μ * ((-((3 - 4 * ν) * F i) - S * n i) / A +
      (F i - (5 - 4 * ν) * S * n i) / A) =
    (μ * (4 * ν - 2) * F i - 6 * μ * S * n i) / A
  have hA' : A ≠ 0 := (mul_pos hA (sq_pos_of_pos hr)).ne'
  field_simp [hA']
  linear_combination S * n i * hLam'

/-- An angular measure supported on unit normals has the Kelvin resultant
whenever its normalized second moment is isotropic. The linear functional
is stated on the sphere itself so no unit-normal condition is needed off it. -/
theorem kelvin_sphere_actual_resultant (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (average : ({n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} → ℝ) →ₗ[ℝ] ℝ)
    (hAvgOne : average (fun _ => 1) = 1)
    (hAvgMoment : ∀ i, average (fun n => (n.val ⬝ᵥ F) * n.val i) = F i / 3)
    (i : Fin 3) :
    4 * Real.pi * r ^ 2 * average (fun n => kelvinSphereTraction μ lam ν r F n.val i) =
      -F i := by
  let A := 16 * Real.pi * μ * (1 - ν) * r ^ 2
  have hForm : (fun n : {n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} =>
      kelvinSphereTraction μ lam ν r F n.val i) =
      (μ * (4 * ν - 2) * F i / A) • (fun _ => 1) +
        (-6 * μ / A) • (fun n => (n.val ⬝ᵥ F) * n.val i) := by
    funext n
    rw [kelvin_sphere_traction_formula μ lam ν r F n.val hμ hν hr hLam n.property]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, sub_div]
    ring
  rw [hForm, map_add, map_smul, map_smul, hAvgOne, hAvgMoment]
  simp only [smul_eq_mul, A]
  have hν' : 1 - ν ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, hμ.ne', hr.ne', hν'] <;> ring

open Filter MeasureTheory Set
open scoped Topology

/-- A test-weighted angular flux converges to the source force applied
to the value of the test at the pole. The angular measure is normalized,
supported on unit normals, and has the isotropic second moment. The
bulk integration by parts on the punctured domain is a separate step. -/
theorem kelvin_sphere_weighted_pole (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (ω : Measure (Fin 3 → ℝ)) [IsLocallyFiniteMeasure ω]
    (hSupp : ∀ᵐ n ∂ω.restrict K, ∑ k, n k ^ 2 = 1)
    (hOne : (∫ n in K, (1 : ℝ) ∂ω) = 1)
    (hMom : ∀ i, (∫ n in K, (n ⬝ᵥ F) * n i ∂ω) = F i / 3)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    Tendsto (fun r : ℝ => ∫ n in K, 4 * Real.pi * r ^ 2 *
      kelvinSphereTraction μ lam ν r F n i * φ (fun j => r * n j) ∂ω)
      (𝓝[>] 0) (𝓝 (-F i * φ 0)) := by
  let q (n : Fin 3 → ℝ) :=
    ((4 * ν - 2) * F i - 6 * ((n ⬝ᵥ F) * n i)) / (4 * (1 - ν))
  have hcDot : Continuous (fun n : Fin 3 → ℝ => (n ⬝ᵥ F) * n i) := by
    unfold dotProduct
    fun_prop
  have hcq : Continuous q := by
    unfold q
    exact (continuous_const.sub (hcDot.const_mul 6)).div_const _
  let G (r : ℝ) (n : Fin 3 → ℝ) := q n * φ (fun j => r * n j)
  have hG : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry
    exact (hcq.comp continuous_snd).mul
      (hφ.comp (continuous_pi fun j => continuous_fst.mul
        ((continuous_apply j).comp continuous_snd)))
  have hGc := continuous_parametric_integral_of_continuous (μ := ω) hG hK
  have hz : (∫ n in K, G 0 n ∂ω) = -F i * φ 0 := by
    have hk (n : Fin 3 → ℝ) : G 0 n = q n * φ 0 := by simp [G, Pi.zero_def]
    simp_rw [hk, integral_mul_const]
    have hqi : (∫ n in K, q n ∂ω) = -F i := by
      have hi : IntegrableOn (fun n : Fin 3 → ℝ => (n ⬝ᵥ F) * n i) K ω :=
        hcDot.continuousOn.integrableOn_compact hK
      have hci : IntegrableOn (fun _ : Fin 3 → ℝ => (4 * ν - 2) * F i) K ω :=
        continuous_const.continuousOn.integrableOn_compact hK
      have hConst : (∫ n in K, (4 * ν - 2) * F i ∂ω) = (4 * ν - 2) * F i := by
        calc
          (∫ n in K, (4 * ν - 2) * F i ∂ω) =
              ∫ n in K, ((4 * ν - 2) * F i) * (1 : ℝ) ∂ω := by simp
          _ = _ := by rw [integral_const_mul, hOne, mul_one]
      simp only [q, div_eq_mul_inv]
      rw [integral_mul_const, integral_sub hci (hi.const_mul 6), hConst, integral_const_mul, hMom]
      have hν' : 1 - ν ≠ 0 := by linarith
      field_simp [hν'] <;> ring
    rw [hqi]
  have hlim : Tendsto (fun r : ℝ => ∫ n in K, G r n ∂ω)
      (𝓝[>] 0) (𝓝 (-F i * φ 0)) := by
    rw [← hz]
    exact (hGc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  apply integral_congr_ae
  filter_upwards [hSupp] with n hn
  rw [kelvin_sphere_traction_formula μ lam ν r F n hμ hν hr hLam hn]
  unfold G q
  have hν' : 1 - ν ≠ 0 := by linarith
  field_simp [hν', hμ.ne', hr.ne', Real.pi_ne_zero] <;> ring

end Coelestis.Elasticity
