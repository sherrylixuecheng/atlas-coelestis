import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# PS-20 · Helfrich energy density under parallel normal offsets

Use the curvature convention in which the normal derivative in principal
direction v is k v. Translating by t along the normal changes the tangent
to (1+tk)v and the principal curvature to k/(1+tk). When both stretch
factors are positive, their product is the area multiplier in the principal
frame. The pulled-back Gaussian curvature density is exactly unchanged.
This gives the local first derivative of the Helfrich bending and area
tension density including spontaneous curvature.

The initial principal-direction normal derivatives are supplied, and the
offset is evaluated in the same principal chart. This version does not
derive a general shape equation for spatially varying deformations or
exchange an integral with a derivative. The constitutive energy is from
Helfrich (1973), DOI 10.1515/znc-1973-11-1209.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Principal curvature at a regular parallel offset. -/
noncomputable def helfrichOffsetPrincipal (k t : ℝ) : ℝ :=
  k / (1 + t * k)

/-- Area multiplier of the two oriented principal tangent stretches. -/
noncomputable def helfrichOffsetArea (a b t : ℝ) : ℝ :=
  (1 + t * a) * (1 + t * b)

/-- Bending, Gaussian and tension densities at the offset, per unit original area. -/
noncomputable def helfrichParallelDensity (κ κG c₀ σ a b t : ℝ) : ℝ :=
  (κ / 2 * (helfrichOffsetPrincipal a t + helfrichOffsetPrincipal b t - c₀) ^ 2 +
    κG * (helfrichOffsetPrincipal a t * helfrichOffsetPrincipal b t) + σ) *
      helfrichOffsetArea a b t

/-- Differentiate a principal curve and its normal: the normal derivative
unchanged along the parallel chart equals the offset curvature times the
offset tangent. -/
theorem helfrich_parallel_principal_kinematics {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x n : ℝ → E) (v : E) (k t : ℝ)
    (hx : HasDerivAt x v 0) (hn : HasDerivAt n (k • v) 0) (hRegular : 1 + t * k ≠ 0) :
    HasDerivAt (fun s => x s + t • n s) ((1 + t * k) • v) 0 ∧
    HasDerivAt n (helfrichOffsetPrincipal k t • ((1 + t * k) • v)) 0 := by
  constructor
  · simpa only [Pi.add_def, Pi.smul_apply, add_smul, one_smul, mul_smul] using
      hx.add (hn.const_smul t)
  · simpa only [helfrichOffsetPrincipal, ← mul_smul, div_mul_cancel₀ _ hRegular] using hn

/-- The pulled-back Gaussian curvature density is exactly preserved. -/
theorem helfrich_parallel_gaussian_density (a b t : ℝ)
    (ha : 1 + t * a ≠ 0) (hb : 1 + t * b ≠ 0) :
    (helfrichOffsetPrincipal a t * helfrichOffsetPrincipal b t) * helfrichOffsetArea a b t =
      a * b := by
  unfold helfrichOffsetPrincipal helfrichOffsetArea
  have ha' : 1 + a * t ≠ 0 := by simpa only [mul_comm a t] using ha
  have hb' : 1 + b * t ≠ 0 := by simpa only [mul_comm b t] using hb
  field_simp [ha, hb, ha', hb']

/-- The exact pulled-back density separates the curvature-difference square,
the unchanged Gaussian term and the spontaneous-curvature and tension terms. -/
theorem helfrich_parallel_density_expand (κ κG c₀ σ a b t : ℝ)
    (ha : 1 + t * a ≠ 0) (hb : 1 + t * b ≠ 0) :
    helfrichParallelDensity κ κG c₀ σ a b t =
      κ / 2 * ((a - b) ^ 2 / helfrichOffsetArea a b t + 4 * a * b -
        2 * c₀ * (a + b + 2 * t * a * b) + c₀ ^ 2 * helfrichOffsetArea a b t) +
        κG * (a * b) + σ * helfrichOffsetArea a b t := by
  unfold helfrichParallelDensity helfrichOffsetPrincipal helfrichOffsetArea
  have ha' : 1 + a * t ≠ 0 := by simpa only [mul_comm a t] using ha
  have hb' : 1 + b * t ≠ 0 := by simpa only [mul_comm b t] using hb
  field_simp [ha, hb, ha', hb']
  ring

private theorem helfrich_offset_principal_deriv (k : ℝ) :
    HasDerivAt (helfrichOffsetPrincipal k) (-k ^ 2) 0 := by
  have hAff : HasDerivAt (fun t : ℝ => 1 + t * k) k 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const k).const_add 1
  change HasDerivAt (fun t : ℝ => k / (1 + t * k)) (-k ^ 2) 0
  simpa [pow_two] using
    (hasDerivAt_const (0 : ℝ) k).fun_div hAff (by norm_num : 1 + 0 * k ≠ 0)

private theorem helfrich_offset_area_deriv (a b : ℝ) :
    HasDerivAt (helfrichOffsetArea a b) (a + b) 0 := by
  have hd (k : ℝ) : HasDerivAt (fun t : ℝ => 1 + t * k) k 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const k).const_add 1
  change HasDerivAt (fun t : ℝ => (1 + t * a) * (1 + t * b)) (a + b) 0
  simpa [Pi.mul_def] using (hd a).mul (hd b)

/-- First variation of the local density under a uniform normal offset.
The Gaussian modulus disappears, since its local pullback was constant. -/
theorem helfrich_parallel_density_derivative (κ κG c₀ σ a b : ℝ) :
    HasDerivAt (helfrichParallelDensity κ κG c₀ σ a b)
      ((a + b) * (σ + κ / 2 * (c₀ ^ 2 - (a - b) ^ 2)) - 2 * κ * c₀ * a * b) 0 := by
  have ha := helfrich_offset_principal_deriv a
  have hb := helfrich_offset_principal_deriv b
  have hBend := (((ha.add hb).sub_const c₀).fun_pow 2).const_mul (κ / 2)
  have hGauss := (ha.mul hb).const_mul κG
  have hFull := ((hBend.add hGauss).add_const σ).mul (helfrich_offset_area_deriv a b)
  apply hFull.congr_deriv
  norm_num [helfrichOffsetPrincipal, helfrichOffsetArea] <;> ring

end Coelestis.SoftMatter
