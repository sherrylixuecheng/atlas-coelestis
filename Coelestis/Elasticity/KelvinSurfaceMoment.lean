import Coelestis.Elasticity.KelvinExactTraction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# EA-21 · Euclidean surface moments and the Kelvin resultant

Use Mathlib's polar surface measure on the Euclidean unit sphere. Its
mass is 4π by the volume of the ball. Sign flips eliminate the cross
moments and coordinate permutations equate the diagonal moments.
This gives the Kelvin traction resultant for the actual angular
measure at every radius. Punctured-domain integration by parts
remains to be proved.
-/

set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

private noncomputable def kelvinSphereMap (e : E₃ ≃ₗᵢ[ℝ] E₃) : S₂ ≃ᵐ S₂ where
  toFun n := ⟨e n.val, by simpa [mem_sphere, dist_zero_right] using n.property⟩
  invFun n := ⟨e.symm n.val, by simpa [mem_sphere, dist_zero_right] using n.property⟩
  left_inv n := Subtype.ext (e.symm_apply_apply n.val)
  right_inv n := Subtype.ext (e.apply_symm_apply n.val)
  measurable_toFun := (e.continuous.measurable.comp measurable_subtypeVal).subtype_mk
  measurable_invFun := (e.symm.continuous.measurable.comp measurable_subtypeVal).subtype_mk

private theorem kelvin_sphere_preserving (e : E₃ ≃ₗᵢ[ℝ] E₃) :
    MeasurePreserving (kelvinSphereMap e) ω₂ ω₂ := by
  refine ⟨(kelvinSphereMap e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (kelvinSphereMap e).measurable hs, Measure.toSphere_apply' _ (hs.preimage
    (kelvinSphereMap e).measurable), Measure.toSphere_apply' _ hs]
  congr 1
  have heq :
      Ioo (0 : ℝ) 1 • (Subtype.val '' (kelvinSphereMap e ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨r, hr, e v.val, ⟨kelvinSphereMap e v, hv, rfl⟩, (e.map_smul r v.val).symm⟩
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hx⟩
      let u := (kelvinSphereMap e).symm v
      refine ⟨r, hr, u.val, ⟨u, ?_, rfl⟩, ?_⟩
      · simpa [u] using hv
      · apply e.injective
        rw [e.map_smul]
        change r • e (e.symm v.val) = e x
        rw [e.apply_symm_apply]
        exact hx
  rw [heq, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

private lemma kelvin_surface_area : (∫ _ : S₂, (1 : ℝ) ∂ω₂) = 4 * Real.pi := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.toSphere_real_apply_univ,
    measureReal_def, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)] <;> ring

theorem kelvin_surface_second_moment (i j : Fin 3) :
    (∫ n : S₂, n.val i * n.val j ∂ω₂) = if i = j then 4 * Real.pi / 3 else 0 := by
  have hdiag (k l : Fin 3) : (∫ n : S₂, n.val k * n.val k ∂ω₂) =
      ∫ n : S₂, n.val l * n.val l ∂ω₂ := by
    let e : E₃ ≃ₗᵢ[ℝ] E₃ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k l)
    have he (v : E₃) : e v l = v k := by
      simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    simpa [kelvinSphereMap, he] using (kelvin_sphere_preserving e).integral_comp'
      (fun n : S₂ => n.val l * n.val l)
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have hUnit (n : S₂) : ∑ k, n.val k * n.val k = 1 := by
      have hn : ‖n.val‖ = 1 := by simpa [mem_sphere, dist_zero_right] using n.property
      have hsq : ‖n.val‖^2 = 1 := by rw [hn, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [pow_two] using hsq
    letI : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
    have hi (k : Fin 3) : Integrable (fun n : S₂ => n.val k * n.val k) ω₂ := by
      have hc := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) k).comp
        (continuous_subtypeVal : Continuous ((↑) : S₂ → E₃))
      exact (hc.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ht : (∑ k : Fin 3, ∫ n : S₂, n.val k * n.val k ∂ω₂) = 4 * Real.pi := by
      rw [← integral_finsetSum Finset.univ (fun k _ => hi k)]
      simp only [hUnit, kelvin_surface_area]
    have hall : ∀ k : Fin 3, (∫ n : S₂, n.val k * n.val k ∂ω₂) =
        ∫ n : S₂, n.val i * n.val i ∂ω₂ := fun k => hdiag k i
    rw [Finset.sum_congr rfl (fun k _ => hall k), Fin.sum_univ_three] at ht
    linarith only [ht]
  · rw [if_neg hij]
    let e : E₃ ≃ₗᵢ[ℝ] E₃ := LinearIsometryEquiv.piLpCongrRight 2
      (fun k : Fin 3 => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    have hi (v : E₃) : e v i = -v i := by
      simp [e, LinearIsometryEquiv.piLpCongrRight_apply]
    have hj (v : E₃) : e v j = v j := by
      simp [e, LinearIsometryEquiv.piLpCongrRight_apply, Ne.symm hij]
    have h := (kelvin_sphere_preserving e).integral_comp' (fun n : S₂ => n.val i * n.val j)
    change (∫ n : S₂, e n.val i * e n.val j ∂ω₂) = _ at h
    simp only [hi, hj, neg_mul, integral_neg] at h
    linarith only [h]

private lemma kelvin_surface_force_moment (F : Fin 3 → ℝ) (i : Fin 3) :
    (∫ n : S₂, ((fun j => n.val j) ⬝ᵥ F) * n.val i ∂ω₂) = (4 * Real.pi / 3) * F i := by
  letI : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
  simp only [dotProduct, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [show ∀ (j : Fin 3) (n : S₂),
        n.val j * F j * n.val i = F j * (n.val j * n.val i) by intros; ring,
      integral_const_mul, kelvin_surface_second_moment, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_comm (F i)]
  · intro j _
    have hj := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp
      (continuous_subtypeVal : Continuous ((↑) : S₂ → E₃))
    have hi := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i).comp
      (continuous_subtypeVal : Continuous ((↑) : S₂ → E₃))
    exact ((hj.mul continuous_const).mul hi).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem kelvin_surface_traction_resultant (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (i : Fin 3) :
    r^2 * (∫ n : S₂, kelvinSphereTraction μ lam ν r F (fun j => n.val j) i ∂ω₂) =
      -F i := by
  let q (n : S₂) := ((fun j => n.val j) ⬝ᵥ F) * n.val i
  let A := 16 * Real.pi * μ * (1 - ν) * r^2
  have hq : (∫ n : S₂, q n ∂ω₂) = (4 * Real.pi / 3) * F i :=
    kelvin_surface_force_moment F i
  have heq (n : S₂) : kelvinSphereTraction μ lam ν r F (fun j => n.val j) i =
      (μ * (4 * ν - 2) * F i - 6 * μ * q n) / A := by
    have hn : ‖n.val‖ = 1 := by simpa [mem_sphere, dist_zero_right] using n.property
    have hsq : ‖n.val‖^2 = 1 := by rw [hn, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    have hn' : ∑ k : Fin 3, n.val k ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    rw [kelvin_sphere_traction_formula μ lam ν r F _ hμ hν hr hLam hn']
    dsimp [q, A]
    ring
  letI : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
  have hc (j : Fin 3) : Continuous (fun n : S₂ => n.val j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp continuous_subtypeVal
  have hC : Continuous q := by
    unfold q dotProduct
    exact (continuous_finsetSum _ (fun j _ => (hc j).mul continuous_const)).mul (hc i)
  have hI : Integrable q ω₂ :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)
  have hconst : Integrable (fun _ : S₂ => μ * (4 * ν - 2) * F i) ω₂ :=
    integrable_const _
  have hconst' : (∫ _ : S₂, μ * (4 * ν - 2) * F i ∂ω₂) =
      (μ * (4 * ν - 2) * F i) * (4 * Real.pi) := by
    rw [← kelvin_surface_area, ← integral_const_mul]
    simp
  have hdiv (n : S₂) : (μ * (4 * ν - 2) * F i - 6 * μ * q n) / A =
      (μ * (4 * ν - 2) * F i - 6 * μ * q n) * A⁻¹ := div_eq_mul_inv ..
  simp_rw [heq, hdiv, integral_mul_const,
    integral_sub hconst (hI.const_mul (6 * μ)), hconst', integral_const_mul, hq]
  dsimp [A]
  have hν' : 1 - ν ≠ 0 := by linarith
  field_simp [hμ.ne', hr.ne', hν', Real.pi_ne_zero] <;> ring

end Coelestis.Elasticity
