import Coelestis.Elasticity.KelvinSurfaceMoment

/-!
# EA-21 · Kelvin traction against tests on Euclidean spheres

For the Kelvin displacement in three-dimensional isotropic elasticity, integrate the
outward Lamé traction against a continuous scalar test on a sphere of radius r.
The surface measure is the pushforward of r² times the Euclidean angular measure
under n ↦ r • n. Assume μ > 0, ν < 1/2, and (1 − 2ν) λ = 2μν.

The radius factor cancels the r⁻² traction scaling. The exact resultant gives the
constant-test contribution −Fᵢ φ(0). Bounding the centered test on the sphere gives
a linear error in r for tests Lipschitz at the origin. Continuity alone gives the
right-sided limit. The distributional Navier equation requires a separate bulk
integration by parts on the punctured domain.
-/

set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

/-- Component i of the outward Kelvin traction on the radius-r sphere, weighted by φ. -/
noncomputable def kelvinWeightedSurfaceFlux (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (φ : E₃ → ℝ) (i : Fin 3) : ℝ :=
  ∫ n : S₂, (r ^ 2 * kelvinSphereTraction μ lam ν r F (fun j => n.val j) i) *
    φ (r • n.val) ∂ω₂

private lemma norm_unit_normal (n : S₂) : ‖n.val‖ = 1 := by
  have hn := n.property
  simp only [mem_sphere, dist_zero_right] at hn
  exact hn

private noncomputable def angularTraction (ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3)
    (n : S₂) : ℝ :=
  ((4 * ν - 2) * F i - 6 * (((fun j => n.val j) ⬝ᵥ F) * n.val i)) /
    (16 * Real.pi * (1 - ν))

private lemma continuous_angularTraction (ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    Continuous (angularTraction ν F i) := by
  have hc (j : Fin 3) : Continuous (fun n : S₂ => n.val j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp continuous_subtypeVal
  have hdot : Continuous (fun n : S₂ => (fun j => n.val j) ⬝ᵥ F) :=
    continuous_finsetSum _ (fun j _ => (hc j).mul continuous_const)
  exact (continuous_const.sub ((hdot.mul (hc i)).const_mul 6)).div_const _

private lemma rescaled_traction (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (i : Fin 3) (n : S₂) :
    r ^ 2 * kelvinSphereTraction μ lam ν r F (fun j => n.val j) i =
      angularTraction ν F i n := by
  have hsq : ‖n.val‖ ^ 2 = 1 := by rw [norm_unit_normal n, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  rw [kelvin_sphere_traction_formula μ lam ν r F _ hμ hν hr hLam hsq i, angularTraction]
  have hν' : 1 - ν ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, hμ.ne', hr.ne', hν']

private lemma angular_traction_resultant (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (i : Fin 3) :
    (∫ n : S₂, angularTraction ν F i n ∂ω₂) = -F i := by
  have hresultant := kelvin_surface_traction_resultant μ lam ν 1 F hμ hν one_pos hLam i
  rw [← integral_const_mul] at hresultant
  simpa only [rescaled_traction μ lam ν 1 F hμ hν one_pos hLam i] using hresultant

/-- Subtracting the pole contribution is equivalent to centering the test at the pole. -/
theorem kelvin_weighted_surface_flux_centered (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    kelvinWeightedSurfaceFlux μ lam ν r F φ i - (-F i * φ 0) =
      kelvinWeightedSurfaceFlux μ lam ν r F (fun x => φ x - φ 0) i := by
  let : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
  have hkernel := continuous_angularTraction ν F i
  have htest : Continuous (fun n : S₂ => φ (r • n.val)) :=
    hφ.comp ((continuous_subtypeVal : Continuous ((↑) : S₂ → E₃)).const_smul r)
  have hweighted : Integrable (fun n : S₂ => angularTraction ν F i n * φ (r • n.val)) ω₂ :=
    (hkernel.mul htest).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconstant : Integrable (fun n : S₂ => angularTraction ν F i n * φ 0) ω₂ :=
    (hkernel.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [kelvinWeightedSurfaceFlux, rescaled_traction μ lam ν r F hμ hν hr hLam i, mul_sub]
  rw [integral_sub hweighted hconstant, integral_mul_const,
    angular_traction_resultant μ lam ν F hμ hν hLam i]

/-- An anchored Lipschitz bound on the radius-r ball yields an explicit linear flux error. -/
theorem kelvin_weighted_surface_flux_error (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x, ‖x‖ ≤ r → |φ x - φ 0| ≤ L * ‖x‖) (i : Fin 3) :
    |kelvinWeightedSurfaceFlux μ lam ν r F φ i - (-F i * φ 0)| ≤
      (|4 * ν - 2| * |F i| + 6 * ∑ j, |F j|) / (4 * (1 - ν)) * (L * r) := by
  have hν' : 0 < 1 - ν := by linarith
  let B := |4 * ν - 2| * |F i| + 6 * ∑ j, |F j|
  let A := 16 * Real.pi * (1 - ν)
  have hA : 0 < A := by dsimp [A]; positivity
  have harea : (ω₂).real univ = 4 * Real.pi := by
    rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)] <;> ring
  rw [kelvin_weighted_surface_flux_centered μ lam ν r F hμ hν hr hLam φ hφ i]
  simp_rw [kelvinWeightedSurfaceFlux, rescaled_traction μ lam ν r F hμ hν hr hLam i]
  calc
    _ ≤ (B / A * (L * r)) * (ω₂).real univ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le_const
      filter_upwards with n
      have hcoord (j : Fin 3) : |n.val j| ≤ 1 := by
        simpa only [Real.norm_eq_abs, norm_unit_normal n] using PiLp.norm_apply_le n.val j
      have hdot : |(fun j => n.val j) ⬝ᵥ F| ≤ ∑ j, |F j| := by
        unfold dotProduct
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hcoord j)
      have hquad : |((fun j => n.val j) ⬝ᵥ F) * n.val i| ≤ ∑ j, |F j| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hcoord i)).trans hdot
      have hangular : |angularTraction ν F i n| ≤ B / A := by
        unfold angularTraction
        rw [abs_div, abs_of_pos hA]
        apply div_le_div_of_nonneg_right _ hA.le
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul (4 * ν - 2) (F i), abs_mul (6 : ℝ),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℝ) ≤ 6))
      have hnorm : ‖r • n.val‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_unit_normal n, mul_one]
      have hvariation : |φ (r • n.val) - φ 0| ≤ L * r := by
        simpa only [hnorm] using hLip (r • n.val) hnorm.le
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left hvariation (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hangular (mul_nonneg hL hr.le))
    _ = _ := by
      rw [harea]
      change B / A * (L * r) * (4 * Real.pi) = B / (4 * (1 - ν)) * (L * r)
      dsimp [A]
      field_simp [Real.pi_ne_zero, hν'.ne'] <;> ring

/-- The outward Kelvin traction tested on Euclidean spheres converges to −Fᵢ φ(0). -/
theorem kelvin_weighted_surface_flux_tendsto (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    Tendsto (fun r => kelvinWeightedSurfaceFlux μ lam ν r F φ i)
      (𝓝[>] 0) (𝓝 (-F i * φ 0)) := by
  let : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
  let G (r : ℝ) (n : S₂) := angularTraction ν F i n * φ (r • n.val)
  have hG : Continuous (Function.uncurry G) :=
    ((continuous_angularTraction ν F i).comp continuous_snd).mul
      (hφ.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)))
  have hI : Continuous (fun r => ∫ n : S₂, G r n ∂ω₂) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ω₂) hG isCompact_univ)
  have hzero : (∫ n : S₂, G 0 n ∂ω₂) = -F i * φ 0 := by
    simp only [G, zero_smul, integral_mul_const, angular_traction_resultant μ lam ν F hμ hν hLam i]
  have hlim : Tendsto (fun r => ∫ n : S₂, G r n ∂ω₂) (𝓝[>] 0) (𝓝 (-F i * φ 0)) := by
    rw [← hzero]
    exact (hI.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [G, kelvinWeightedSurfaceFlux, rescaled_traction μ lam ν r F hμ hν hr hLam i]

end Coelestis.Elasticity
