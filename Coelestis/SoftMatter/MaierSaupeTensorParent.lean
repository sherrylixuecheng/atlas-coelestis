import Coelestis.SoftMatter.MaierSaupeSphereTransition
import Coelestis.SoftMatter.MaierSaupeBiaxialExclusion
import Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# PS-14 · Full tensor Maier–Saupe energy on the unit sphere

The standard spherical orientation law is embedded into Euclidean space.
The interaction is the double average of the squared pairwise inner
product. Its reduction to the squared second-moment tensor gives the
finite-dimensional molecular field. The Gibbs equality criterion
identifies global density minimizers at the field of their own tensor.
An eigenframe self-consistent triple on this concrete sphere cannot have
three distinct eigenvalues, without additional measure hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Matrix Coelestis.NuclearPhysics
open scoped ENNReal InnerProductSpace BigOperators

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- Standard spherical probability, included in the ambient Euclidean space. -/
noncomputable def maierSaupeTensorLaw : Measure E :=
  maierSaupeSphereLaw.map (Subtype.val : MaierSaupeSphere → E)

/-- The uncentered second-moment matrix of a density. -/
noncomputable def maierSaupeTensorMoment (f : E → ℝ) : Mat :=
  fun i j => ∫ x, f x * (x i * x j) ∂maierSaupeTensorLaw

/-- The squared-dot-product Maier–Saupe pair interaction after averaging. -/
noncomputable def maierSaupeTensorInteraction (f : E → ℝ) : ℝ :=
  ∫ x, (∫ y, f x * f y * ⟪x, y⟫_ℝ ^ 2 ∂maierSaupeTensorLaw) ∂maierSaupeTensorLaw

/-- Tensor free energy in the uncentered second-moment convention. -/
noncomputable def maierSaupeTensorEnergy (α : ℝ) (f : E → ℝ) : ℝ :=
  (∫ x, f x * Real.log (f x) ∂maierSaupeTensorLaw) -
    α / 2 * maierSaupeTensorInteraction f

/-- The complete Frobenius-square of a real matrix. -/
noncomputable def maierSaupeTensorSquare (A : Mat) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

/-- The tensor field acting on one orientation. -/
noncomputable def maierSaupeTensorField (α : ℝ) (A : Mat) (x : E) : ℝ :=
  α * ∑ i, ∑ j, A i j * (x i * x j)

/-- The partition function for an arbitrary tensor field. -/
noncomputable def maierSaupeTensorZ (α : ℝ) (A : Mat) : ℝ :=
  ∫ x, Real.exp (maierSaupeTensorField α A x) ∂maierSaupeTensorLaw

/-- The normalized Gibbs density of a tensor field. -/
noncomputable def maierSaupeTensorGibbs (α : ℝ) (A : Mat) (x : E) : ℝ :=
  Real.exp (maierSaupeTensorField α A x) / maierSaupeTensorZ α A

/-- The dual tensor potential, with Frobenius penalty and logarithmic partition function. -/
noncomputable def maierSaupeTensorPotential (α : ℝ) (A : Mat) : ℝ :=
  α / 2 * maierSaupeTensorSquare A - Real.log (maierSaupeTensorZ α A)

/-- Admissible probability densities for the full spherical interaction. -/
def IsMaierSaupeTensorDensity (f : E → ℝ) : Prop :=
  (∀ᵐ x ∂maierSaupeTensorLaw, 0 ≤ f x) ∧
    Integrable f maierSaupeTensorLaw ∧
    (∫ x, f x ∂maierSaupeTensorLaw) = 1 ∧
    Integrable (fun x => f x * Real.log (f x)) maierSaupeTensorLaw

/-- Global equilibria for the full pair interaction. -/
def IsMaierSaupeTensorMinimizer (α : ℝ) (f : E → ℝ) : Prop :=
  IsMaierSaupeTensorDensity f ∧ ∀ g, IsMaierSaupeTensorDensity g →
    maierSaupeTensorEnergy α f ≤ maierSaupeTensorEnergy α g

private theorem tensorLaw_eq :
    maierSaupeTensorLaw = (ENNReal.ofReal (4 * Real.pi))⁻¹ • sphereMeasure := by
  rw [maierSaupeTensorLaw, maierSaupeSphereLaw, Measure.map_smul _ measurable_subtypeVal.aemeasurable]
  rfl

local instance tensorLaw_probability : IsProbabilityMeasure maierSaupeTensorLaw := ⟨by
  rw [tensorLaw_eq, smul_apply, sphereMeasure_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
    ENNReal.ofReal_ne_top⟩

private theorem tensorLaw_ae_sphere : ∀ᵐ x ∂maierSaupeTensorLaw, ‖x‖ = 1 := by
  unfold maierSaupeTensorLaw
  rw [ae_map_iff (p := fun x : E => ‖x‖ = 1) measurable_subtypeVal.aemeasurable
    ((isClosed_eq continuous_norm continuous_const).measurableSet)]
  exact ae_of_all _ (fun z : MaierSaupeSphere => by simpa [Metric.mem_sphere] using z.property)

private theorem tensorLaw_map_isometry (L : E ≃ₗᵢ[ℝ] E) :
    maierSaupeTensorLaw.map L = maierSaupeTensorLaw := by
  rw [tensorLaw_eq, Measure.map_smul _ L.continuous.measurable.aemeasurable, sphereMeasure_map_isometry]

private theorem coord_cont (i : Fin 3) : Continuous (fun x : E => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private theorem tensorLaw_rotation (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
    maierSaupeTensorLaw.map (maierSaupePlaneRotation i j t) = maierSaupeTensorLaw := by
  let R : E →ₗ[ℝ] E :=
    { toFun := maierSaupePlaneRotation i j t
      map_add' := fun x y => by
        ext k
        simp only [maierSaupePlaneRotation, PiLp.toLp_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun a x => by
        ext k
        simp only [maierSaupePlaneRotation, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }
  have hRi (x : E) : R x i = Real.cos t * x i - Real.sin t * x j := by
    simp [R, maierSaupePlaneRotation, PiLp.toLp_apply]
  have hRj (x : E) : R x j = Real.sin t * x i + Real.cos t * x j := by
    simp [R, maierSaupePlaneRotation, PiLp.toLp_apply, hij.symm]
  have hRk (x : E) (k : Fin 3) (hi : k ≠ i) (hj : k ≠ j) : R x k = x k := by
    simp [R, maierSaupePlaneRotation, PiLp.toLp_apply, hi, hj]
  have hNorm (x : E) : ‖R x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    let s := ((Finset.univ : Finset (Fin 3)).erase i).erase j
    have hj : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
      Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
    have hSplit (g : Fin 3 → ℝ) : (∑ k, g k) = (∑ k ∈ s, g k) + g j + g i := by
      dsimp only [s]
      rw [Finset.sum_erase_add _ g hj, Finset.sum_erase_add _ g (Finset.mem_univ i)]
    rw [hSplit (fun k => (R x k) ^ 2), hSplit (fun k => x k ^ 2), hRi, hRj]
    have hRest : (∑ k ∈ s, (R x k) ^ 2) = ∑ k ∈ s, x k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hRk x k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]
    rw [hRest]
    linear_combination (x i ^ 2 + x j ^ 2) * Real.cos_sq_add_sin_sq t
  let T : E →ₗᵢ[ℝ] E := ⟨R, hNorm⟩
  exact tensorLaw_map_isometry (LinearIsometryEquiv.ofSurjective T
    (LinearMap.injective_iff_surjective.mp T.injective))

private theorem tensorLaw_nondegenerate :
    0 < maierSaupeTensorLaw {x | x 0 ≠ 0 ∧ x 1 ^ 2 ≠ x 2 ^ 2} := by
  let U : Set E := {x | x 0 ≠ 0 ∧ x 1 ^ 2 ≠ x 2 ^ 2}
  have hU : IsOpen U :=
    (isOpen_ne_fun (coord_cont 0) continuous_const).inter
      (isOpen_ne_fun ((coord_cont 1).pow 2) ((coord_cont 2).pow 2))
  let v : E := WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [v, PiLp.toLp_apply]
  let w : MaierSaupeSphere := ⟨v, by simpa [Metric.mem_sphere] using hv⟩
  have hw : w ∈ (Subtype.val : MaierSaupeSphere → E) ⁻¹' U := by
    norm_num [w, v, U, PiLp.toLp_apply]
  have hm : 0 < (volume : Measure E).toSphere ((Subtype.val : MaierSaupeSphere → E) ⁻¹' U) :=
    (hU.preimage continuous_subtypeVal).measure_pos _ ⟨w, hw⟩
  change 0 < maierSaupeTensorLaw U
  rw [maierSaupeTensorLaw, Measure.map_apply measurable_subtypeVal hU.measurableSet,
    maierSaupeSphereLaw, smul_apply, smul_eq_mul]
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne' hm.ne')

private theorem continuous_integrable_tensorLaw {g : E → ℝ} (hg : Continuous g) :
    Integrable g maierSaupeTensorLaw := by
  have hs : ∀ᵐ x ∂maierSaupeTensorLaw, x ∈ Metric.sphere (0 : E) 1 :=
    tensorLaw_ae_sphere.mono fun x hx => by simpa [Metric.mem_sphere] using hx
  have h := hg.continuousOn.integrableOn_compact (isCompact_sphere (0 : E) 1)
    (μ := maierSaupeTensorLaw)
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] using h

private theorem tensorLaw_moment_integrable (f : E → ℝ)
    (hf : Integrable f maierSaupeTensorLaw) (i j : Fin 3) :
    Integrable (fun x => f x * (x i * x j)) maierSaupeTensorLaw := by
  apply hf.mul_bdd (c := 1) (((coord_cont i).mul (coord_cont j)).aestronglyMeasurable)
  filter_upwards [tensorLaw_ae_sphere] with x hx
  change ‖x i * x j‖ ≤ 1
  rw [norm_mul]
  exact mul_le_one₀ ((PiLp.norm_apply_le x i).trans_eq hx) (norm_nonneg _)
    ((PiLp.norm_apply_le x j).trans_eq hx)

/-- For the actual sphere probability law, positive-coupling eigenframe
self-consistency excludes three pairwise distinct eigenvalues. -/
theorem maierSaupe_sphere_eigen_uniaxial (α : ℝ) (hα : 0 < α) (lam : Fin 3 → ℝ)
    (hself : ∀ k : Fin 3,
      ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂maierSaupeTensorLaw =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂maierSaupeTensorLaw) :
    lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2 := by
  exact maier_saupe_eigen_uniaxial_of_nondegenerate maierSaupeTensorLaw tensorLaw_ae_sphere
    α hα lam (fun i j h => tensorLaw_rotation i j (fun hij => h (congrArg lam hij))) hself
    tensorLaw_nondegenerate

private noncomputable def tensorPair (A B : Mat) : ℝ := ∑ i, ∑ j, A i j * B i j

private theorem tensorSquare_sub (A B : Mat) :
    maierSaupeTensorSquare (A - B) =
      maierSaupeTensorSquare A - 2 * tensorPair A B + maierSaupeTensorSquare B := by
  simp only [maierSaupeTensorSquare, tensorPair, Matrix.sub_apply, Fin.sum_univ_three]
  ring

private theorem tensorSquare_nonneg (A : Mat) : 0 ≤ maierSaupeTensorSquare A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem tensorPair_self (A : Mat) : tensorPair A A = maierSaupeTensorSquare A := by
  simp only [tensorPair, maierSaupeTensorSquare, pow_two]

private theorem tensor_weighted_sum_integrable (f : E → ℝ)
    (hf : Integrable f maierSaupeTensorLaw) (A : Mat) :
    Integrable (fun x => ∑ i, ∑ j, A i j * (f x * (x i * x j))) maierSaupeTensorLaw :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (tensorLaw_moment_integrable f hf i j).const_mul (A i j)

private theorem tensor_weighted_sum_integral (f : E → ℝ)
    (hf : Integrable f maierSaupeTensorLaw) (A : Mat) :
    (∫ x, ∑ i, ∑ j, A i j * (f x * (x i * x j)) ∂maierSaupeTensorLaw) =
      tensorPair A (maierSaupeTensorMoment f) := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (tensorLaw_moment_integrable f hf i j).const_mul (A i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (tensorLaw_moment_integrable f hf i j).const_mul (A i j))]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_const_mul _ _

private theorem tensor_field_continuous (α : ℝ) (A : Mat) :
    Continuous (maierSaupeTensorField α A) := by
  have h (i j : Fin 3) : Continuous (fun x : E => A i j * (x i * x j)) :=
    continuous_const.mul ((coord_cont i).mul (coord_cont j))
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => h i j)

private theorem tensor_field_mul_integral (α : ℝ) (A : Mat) (f : E → ℝ)
    (hf : Integrable f maierSaupeTensorLaw) :
    Integrable (fun x => f x * maierSaupeTensorField α A x) maierSaupeTensorLaw ∧
      (∫ x, f x * maierSaupeTensorField α A x ∂maierSaupeTensorLaw) =
        α * tensorPair A (maierSaupeTensorMoment f) := by
  have he : (fun x => f x * maierSaupeTensorField α A x) =
      fun x => α * ∑ i, ∑ j, A i j * (f x * (x i * x j)) := by
    funext x
    simp only [maierSaupeTensorField, Fin.sum_univ_three]
    ring
  rw [he]
  exact ⟨(tensor_weighted_sum_integrable f hf A).const_mul α,
    (integral_const_mul _ _).trans (congrArg (α * ·) (tensor_weighted_sum_integral f hf A))⟩

private theorem tensorZ_pos (α : ℝ) (A : Mat) : 0 < maierSaupeTensorZ α A := by
  unfold maierSaupeTensorZ
  have hi := continuous_integrable_tensorLaw ((tensor_field_continuous α A).rexp)
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).2
  rw [show Function.support (fun x => Real.exp (maierSaupeTensorField α A x)) = univ by
    exact eq_univ_iff_forall.mpr fun x => (Real.exp_pos _).ne', measure_univ]
  exact zero_lt_one

private theorem tensor_gibbs_log (α : ℝ) (A : Mat) (x : E) :
    Real.log (maierSaupeTensorGibbs α A x) =
      maierSaupeTensorField α A x - Real.log (maierSaupeTensorZ α A) := by
  rw [maierSaupeTensorGibbs, Real.log_div (Real.exp_pos _).ne' (tensorZ_pos α A).ne', Real.log_exp]

private theorem tensor_gibbs_density (α : ℝ) (A : Mat) :
    IsMaierSaupeTensorDensity (maierSaupeTensorGibbs α A) := by
  have hq : Continuous (maierSaupeTensorGibbs α A) :=
    ((tensor_field_continuous α A).rexp).div_const _
  refine ⟨ae_of_all _ fun x => div_nonneg (Real.exp_pos _).le (tensorZ_pos α A).le,
    continuous_integrable_tensorLaw hq, ?_, ?_⟩
  · simp_rw [maierSaupeTensorGibbs]
    rw [integral_div, ← maierSaupeTensorZ, div_self (tensorZ_pos α A).ne']
  · simp_rw [tensor_gibbs_log]
    exact continuous_integrable_tensorLaw (hq.mul ((tensor_field_continuous α A).sub continuous_const))

open private gibbs_pointwise_gap from Coelestis.SoftMatter.MaierSaupeTransitionParent

private theorem tensor_entropy_gap (α : ℝ) (A : Mat) (f : E → ℝ)
    (hf : IsMaierSaupeTensorDensity f) :
    let ℓ := α * tensorPair A (maierSaupeTensorMoment f) - Real.log (maierSaupeTensorZ α A)
    ℓ ≤ (∫ z, f z * Real.log (f z) ∂maierSaupeTensorLaw) ∧
      ((∫ z, f z * Real.log (f z) ∂maierSaupeTensorLaw) = ℓ ↔
        f =ᵐ[maierSaupeTensorLaw] maierSaupeTensorGibbs α A) := by
  let μ := maierSaupeTensorLaw
  let q := maierSaupeTensorGibbs α A
  let l := Real.log (maierSaupeTensorZ α A)
  let P := maierSaupeTensorField α A
  let d (z : E) := f z * Real.log (f z) - (f z * P z - l * f z) - (f z - q z)
  obtain ⟨ha, hi, hmass, he⟩ := hf
  obtain ⟨_, hqi, hqm, _⟩ := tensor_gibbs_density α A
  obtain ⟨h1, hFieldInt⟩ := tensor_field_mul_integral α A f hi
  have h2 := hi.const_mul l
  have h3 : Integrable d μ := (he.sub (h1.sub h2)).sub (hi.sub hqi)
  have hPt : ∀ᵐ z ∂μ, 0 ≤ d z ∧ (d z = 0 ↔ f z = q z) := by
    filter_upwards [ha] with z hz
    have h := gibbs_pointwise_gap (f z) (q z) (P z) 1 l hz
      (div_pos (Real.exp_pos _) (tensorZ_pos α A)) (by simpa using tensor_gibbs_log α A z)
    simpa only [one_mul] using h
  have hIntegral : (∫ z, d z ∂μ) = (∫ z, f z * Real.log (f z) ∂μ) -
      (α * tensorPair A (maierSaupeTensorMoment f) - l) := by
    have hSub₁ : (∫ z, f z * Real.log (f z) - (f z * P z - l * f z) ∂μ) =
        (∫ z, f z * Real.log (f z) ∂μ) - ∫ z, f z * P z - l * f z ∂μ :=
      integral_sub he (h1.sub h2)
    have hSub₂ : (∫ z, f z * P z - l * f z ∂μ) =
        (∫ z, f z * P z ∂μ) - ∫ z, l * f z ∂μ := integral_sub h1 h2
    have hSub₃ : (∫ z, f z - q z ∂μ) = (∫ z, f z ∂μ) - ∫ z, q z ∂μ :=
      integral_sub hi hqi
    calc
      (∫ z, d z ∂μ) = (∫ z, f z * Real.log (f z) - (f z * P z - l * f z) ∂μ) -
          (∫ z, f z - q z ∂μ) := integral_sub (he.sub (h1.sub h2)) (hi.sub hqi)
      _ = _ := by
        rw [hSub₁, hSub₂, hSub₃, show (∫ z, f z * P z ∂μ) = _ from hFieldInt,
          integral_const_mul, hmass, hqm, mul_one, sub_self, sub_zero]
  have hNN : 0 ≤ᵐ[μ] d := hPt.mono (fun _ h => h.1)
  have hNonneg := integral_nonneg_of_ae hNN
  dsimp only
  rw [hIntegral] at hNonneg
  refine ⟨sub_nonneg.mp hNonneg, ?_⟩
  rw [← sub_eq_zero, ← hIntegral, integral_eq_zero_iff_of_nonneg_ae hNN h3]
  constructor
  · intro hd
    filter_upwards [hd, hPt] with z hz hp
    exact hp.2.mp hz
  · intro h
    filter_upwards [h, hPt] with z hz hp
    exact hp.2.mpr hz


/-- The full squared-dot-product pair energy is the Frobenius square
of the second-moment matrix. -/
theorem maierSaupe_tensor_interaction_eq (f : E → ℝ) (hf : Integrable f maierSaupeTensorLaw) :
    maierSaupeTensorInteraction f = maierSaupeTensorSquare (maierSaupeTensorMoment f) := by
  let M := maierSaupeTensorMoment f
  have hInner (x : E) :
      (∫ y, f x * f y * ⟪x, y⟫_ℝ ^ 2 ∂maierSaupeTensorLaw) =
        ∑ i, ∑ j, M i j * (f x * (x i * x j)) := by
    let A : Mat := fun i j => f x * (x i * x j)
    calc
      _ = ∫ y, ∑ i, ∑ j, A i j * (f y * (y i * y j)) ∂maierSaupeTensorLaw := by
        apply integral_congr_ae
        refine ae_of_all _ fun y => ?_
        simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, A]
        ring
      _ = tensorPair A M := tensor_weighted_sum_integral f hf A
      _ = _ := by
        simp only [tensorPair, A, Fin.sum_univ_three]
        ring
  unfold maierSaupeTensorInteraction
  simp_rw [hInner]
  exact (tensor_weighted_sum_integral f hf M).trans (tensorPair_self M)

private theorem tensor_energy_bound (α : ℝ) (f : E → ℝ) (hf : IsMaierSaupeTensorDensity f) :
    let M := maierSaupeTensorMoment f
    maierSaupeTensorPotential α M ≤ maierSaupeTensorEnergy α f ∧
      (maierSaupeTensorEnergy α f = maierSaupeTensorPotential α M ↔
        f =ᵐ[maierSaupeTensorLaw] maierSaupeTensorGibbs α M) := by
  let M := maierSaupeTensorMoment f
  have h := tensor_entropy_gap α M f hf
  dsimp only at h ⊢
  have hDiff : maierSaupeTensorEnergy α f - maierSaupeTensorPotential α M =
      (∫ z, f z * Real.log (f z) ∂maierSaupeTensorLaw) -
        (α * tensorPair M M - Real.log (maierSaupeTensorZ α M)) := by
    rw [maierSaupeTensorEnergy, maierSaupe_tensor_interaction_eq f hf.2.1,
      maierSaupeTensorPotential, tensorPair_self]
    ring
  rw [← sub_nonneg, ← sub_eq_zero, hDiff, sub_eq_zero, sub_nonneg]
  exact h

private theorem tensor_gibbs_energy (α : ℝ) (A : Mat) :
    let q := maierSaupeTensorGibbs α A
    maierSaupeTensorEnergy α q =
      maierSaupeTensorPotential α A - α / 2 * maierSaupeTensorSquare (A - maierSaupeTensorMoment q) := by
  let q := maierSaupeTensorGibbs α A
  let M := maierSaupeTensorMoment q
  have hq := tensor_gibbs_density α A
  have he := (tensor_entropy_gap α A q hq).2.mpr Filter.EventuallyEq.rfl
  change maierSaupeTensorEnergy α q =
    maierSaupeTensorPotential α A - α / 2 * maierSaupeTensorSquare (A - M)
  rw [maierSaupeTensorEnergy, he, maierSaupe_tensor_interaction_eq q hq.2.1,
    maierSaupeTensorPotential, tensorSquare_sub]
  change α * tensorPair A M - _ - α / 2 * maierSaupeTensorSquare M = _
  ring

/-- A global minimizer of the full orientational pair energy is a
self-consistent tensor Gibbs density, whose tensor globally minimizes
the dual potential. Conversely these two criteria imply global minimality. -/
theorem maierSaupe_tensor_minimizer_iff (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorDensity f) :
    IsMaierSaupeTensorMinimizer α f ↔
      (∀ A : Mat, maierSaupeTensorPotential α (maierSaupeTensorMoment f) ≤
        maierSaupeTensorPotential α A) ∧
      f =ᵐ[maierSaupeTensorLaw] maierSaupeTensorGibbs α (maierSaupeTensorMoment f) := by
  let M := maierSaupeTensorMoment f
  have hBound := tensor_energy_bound α f hf
  have hG (A : Mat) :
      maierSaupeTensorEnergy α (maierSaupeTensorGibbs α A) ≤ maierSaupeTensorPotential α A := by
    rw [tensor_gibbs_energy]
    exact sub_le_self _ (mul_nonneg (by positivity) (tensorSquare_nonneg _))
  constructor
  · intro hMin
    have hEq : maierSaupeTensorEnergy α f = maierSaupeTensorPotential α M :=
      ((hMin.2 _ (tensor_gibbs_density α M)).trans (hG M)).antisymm hBound.1
    exact ⟨fun A => hEq.symm.le.trans ((hMin.2 _ (tensor_gibbs_density α A)).trans (hG A)),
      hBound.2.mp hEq⟩
  · rintro ⟨hMin, hGibbs⟩
    refine ⟨hf, fun g hg => ?_⟩
    exact (hBound.2.mpr hGibbs).le.trans ((hMin _).trans (tensor_energy_bound α g hg).1)

/-- Every global minimizer of the full squared-dot-product interaction
has an orthogonal eigenframe with at least two equal tensor eigenvalues. -/
theorem maierSaupe_tensor_global_minimizer_uniaxial (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorMinimizer α f) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (lam : Fin 3 → ℝ),
      (∀ x : E, ∀ i : Fin 3,
        L ((maierSaupeTensorMoment f).toEuclideanLin x) i = lam i * L x i) ∧
      (lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2) := by
  let A := maierSaupeTensorMoment f
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [A, maierSaupeTensorMoment, star_trivial]
    congr 1
    funext x
    ring
  let T := A.toEuclideanLin
  have hSym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hDim : Module.finrank ℝ E = 3 := by simp
  let B := hSym.eigenvectorBasis hDim
  let L : E ≃ₗᵢ[ℝ] E := B.repr
  let lam := hSym.eigenvalues hDim
  have hDiag (x : E) (i : Fin 3) : L (T x) i = lam i * L x i :=
    hSym.eigenvectorBasis_apply_self_apply hDim x i
  have hRepr (x : E) (i : Fin 3) : L x i = ⟪B i, x⟫_ℝ := B.repr_apply_apply x i
  have hQuad (x : E) : ⟪x, T x⟫_ℝ = ∑ i, ∑ j, A i j * (x i * x j) := by
    simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
      Real.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hQuadraticMoment (v : E) :
      (∫ x, f x * ⟪v, x⟫_ℝ ^ 2 ∂maierSaupeTensorLaw) = ⟪v, T v⟫_ℝ := by
    let C : Mat := fun i j => v i * v j
    calc
      _ = ∫ x, ∑ i, ∑ j, C i j * (f x * (x i * x j)) ∂maierSaupeTensorLaw := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [C, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
        ring
      _ = tensorPair C A := tensor_weighted_sum_integral f hf.1.2.1 C
      _ = _ := by
        rw [hQuad]
        simp only [tensorPair, C, Fin.sum_univ_three]
        ring
  have hMoment (i : Fin 3) :
      (∫ x, f x * (L x i) ^ 2 ∂maierSaupeTensorLaw) = lam i := by
    simp_rw [hRepr]
    rw [hQuadraticMoment, show T (B i) = lam i • B i from hSym.apply_eigenvectorBasis hDim i]
    simp [real_inner_smul_right, B.norm_eq_one i]
  have hField (x : E) : maierSaupeTensorField α A x = α * ∑ i, lam i * (L x i) ^ 2 := by
    unfold maierSaupeTensorField
    rw [← hQuad, ← L.inner_map_map x (T x)]
    congr 1
    simp only [PiLp.inner_apply, Real.inner_apply, hDiag]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let W := maierSaupeEigenWeight α lam
  let Z := maierSaupeTensorZ α A
  have hWeight (x : E) : Real.exp (maierSaupeTensorField α A x) = W (L x) := by
    rw [hField]
    rfl
  have hPres : MeasurePreserving L maierSaupeTensorLaw maierSaupeTensorLaw :=
    ⟨L.continuous.measurable, tensorLaw_map_isometry L⟩
  have hZ : Z = ∫ x, W x ∂maierSaupeTensorLaw := by
    change (∫ x, Real.exp (maierSaupeTensorField α A x) ∂maierSaupeTensorLaw) = _
    simp_rw [hWeight]
    exact hPres.integral_comp L.toHomeomorph.measurableEmbedding W
  have hG : f =ᵐ[maierSaupeTensorLaw] maierSaupeTensorGibbs α A :=
    ((maierSaupe_tensor_minimizer_iff α hα f hf.1).mp hf).2
  have hSelf (i : Fin 3) :
      (∫ x, x i ^ 2 * W x ∂maierSaupeTensorLaw) = lam i * ∫ x, W x ∂maierSaupeTensorLaw := by
    have hVal : (∫ x, f x * (L x i) ^ 2 ∂maierSaupeTensorLaw) =
        (∫ x, x i ^ 2 * W x ∂maierSaupeTensorLaw) / Z := by
      calc
        _ = ∫ x, ((L x i) ^ 2 * W (L x)) / Z ∂maierSaupeTensorLaw := by
          apply integral_congr_ae
          filter_upwards [hG] with x hx
          rw [hx, maierSaupeTensorGibbs, hWeight]
          change W (L x) / Z * (L x i) ^ 2 = _
          ring
        _ = _ := by
          rw [integral_div]
          exact congrArg (· / Z)
            (hPres.integral_comp L.toHomeomorph.measurableEmbedding (fun x => x i ^ 2 * W x))
    have h := (div_eq_iff (tensorZ_pos α A).ne').mp (hVal.symm.trans (hMoment i))
    exact h.trans (congrArg (lam i * ·) hZ)
  exact ⟨L, lam, hDiag, maierSaupe_sphere_eigen_uniaxial α hα lam hSelf⟩

private theorem tensorPotential_continuous (α : ℝ) : Continuous (maierSaupeTensorPotential α) := by
  letI : FirstCountableTopology Mat :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  letI : LocallyCompactSpace Mat :=
    inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))
  have hEntry (i j : Fin 3) : Continuous (fun A : Mat => A i j) := continuous_apply_apply i j
  have hWeight : Continuous (fun p : Mat × E => Real.exp (maierSaupeTensorField α p.1 p.2)) := by
    unfold maierSaupeTensorField
    exact (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hEntry i j).comp continuous_fst).mul
        (((coord_cont i).comp continuous_snd).mul ((coord_cont j).comp continuous_snd)))).rexp
  have hs : ∀ᵐ x ∂maierSaupeTensorLaw, x ∈ Metric.sphere (0 : E) 1 :=
    tensorLaw_ae_sphere.mono fun x hx => by simpa [Metric.mem_sphere] using hx
  have hZ : Continuous (maierSaupeTensorZ α) := by
    unfold maierSaupeTensorZ
    have h := continuous_parametric_integral_of_continuous (μ := maierSaupeTensorLaw)
      (f := fun A x => Real.exp (maierSaupeTensorField α A x)) hWeight (isCompact_sphere (0 : E) 1)
    simpa only [Measure.restrict_eq_self_of_ae_mem hs] using h
  have hSquare : Continuous maierSaupeTensorSquare :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hEntry i j).pow 2
  exact (continuous_const.mul hSquare).sub (hZ.log fun A => (tensorZ_pos α A).ne')

private theorem tensorPotential_coercive_estimate (α : ℝ) (hα : 0 < α) (A : Mat) :
    α / 4 * maierSaupeTensorSquare A - 9 * α ≤ maierSaupeTensorPotential α A := by
  have hUpper : ∀ᵐ x ∂maierSaupeTensorLaw,
      maierSaupeTensorField α A x ≤ α * (maierSaupeTensorSquare A / 4 + 9) := by
    filter_upwards [tensorLaw_ae_sphere] with x hx
    have hTerm (i j : Fin 3) : A i j * (x i * x j) ≤ (A i j) ^ 2 / 4 + 1 := by
      have hi := (PiLp.norm_apply_le x i).trans_eq hx
      have hj := (PiLp.norm_apply_le x j).trans_eq hx
      have hProd : |x i * x j| ≤ 1 := by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_one₀ hi (norm_nonneg _) hj
      calc
        A i j * (x i * x j) ≤ |A i j * (x i * x j)| := le_abs_self _
        _ ≤ |A i j| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hProd (abs_nonneg (A i j))
        _ ≤ _ := by nlinarith only [sq_nonneg (|A i j| - 2), sq_abs (A i j)]
    unfold maierSaupeTensorField
    apply mul_le_mul_of_nonneg_left _ hα.le
    have hRow (i : Fin 3) : (∑ j, A i j * (x i * x j)) ≤ ∑ j, ((A i j) ^ 2 / 4 + 1) :=
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hTerm i j
    calc
      (∑ i, ∑ j, A i j * (x i * x j)) ≤ ∑ i, ∑ j, ((A i j) ^ 2 / 4 + 1) :=
        Finset.sum_le_sum (s := Finset.univ) fun i _ => hRow i
      _ = _ := by
        simp only [maierSaupeTensorSquare, Fin.sum_univ_three]
        ring
  have hWeight := continuous_integrable_tensorLaw ((tensor_field_continuous α A).rexp)
  have hZ : maierSaupeTensorZ α A ≤ Real.exp (α * (maierSaupeTensorSquare A / 4 + 9)) := by
    have h := integral_mono_ae hWeight (integrable_const _)
      (hUpper.mono (fun _ h => Real.exp_le_exp.mpr h))
    simpa only [maierSaupeTensorZ, integral_const, probReal_univ, one_smul] using h
  have hLog := (Real.log_le_iff_le_exp (tensorZ_pos α A)).2 hZ
  unfold maierSaupeTensorPotential
  linarith only [hLog]

private theorem tensorPotential_exists_minimizer (α : ℝ) (hα : 0 < α) :
    ∃ A : Mat, ∀ B : Mat, maierSaupeTensorPotential α A ≤ maierSaupeTensorPotential α B := by
  let D : Set Mat := (Icc (-7 : ℝ) 7).matrix
  have h0 : (0 : Mat) ∈ D := fun _ _ => by
    change (0 : ℝ) ∈ Icc (-7 : ℝ) 7
    norm_num [Set.mem_Icc]
  have hComp : IsCompact D := isCompact_Icc.matrix
  obtain ⟨A, _, hA⟩ := hComp.exists_isMinOn ⟨0, h0⟩ (tensorPotential_continuous α).continuousOn
  have hzero : maierSaupeTensorPotential α 0 = 0 := by
    simp [maierSaupeTensorPotential, maierSaupeTensorSquare, maierSaupeTensorZ, maierSaupeTensorField]
  refine ⟨A, fun B => ?_⟩
  by_cases hB : B ∈ D
  · exact hA hB
  · have hOut : ∃ i j : Fin 3, 7 < |B i j| := by
      by_contra! h
      exact hB fun i j => abs_le.mp (h i j)
    obtain ⟨i, j, hij⟩ := hOut
    have hSingle : (B i j) ^ 2 ≤ maierSaupeTensorSquare B :=
      (Finset.single_le_sum (f := fun k : Fin 3 => (B i k) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i : Fin 3 => ∑ j, (B i j) ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have hBig : 49 ≤ maierSaupeTensorSquare B := by
      calc
        (49 : ℝ) = (7 : ℝ) ^ 2 := by norm_num
        _ ≤ (B i j) ^ 2 := (sq_le_sq.mpr (by simpa using hij.le))
        _ ≤ _ := hSingle
    have hL := tensorPotential_coercive_estimate α hα B
    have hPos : 0 ≤ maierSaupeTensorPotential α B := by
      have hScaled := mul_le_mul_of_nonneg_left hBig (show 0 ≤ α / 4 by positivity)
      linarith only [hα, hL, hScaled]
    exact ((hA h0).trans hzero.le).trans hPos

/-- The full tensor spherical free energy attains its global minimum
at every positive coupling. -/
theorem maierSaupe_tensor_exists_minimizer (α : ℝ) (hα : 0 < α) :
    ∃ f : E → ℝ, IsMaierSaupeTensorMinimizer α f := by
  obtain ⟨A, hA⟩ := tensorPotential_exists_minimizer α hα
  let q := maierSaupeTensorGibbs α A
  have hq := tensor_gibbs_density α A
  have hE : maierSaupeTensorEnergy α q ≤ maierSaupeTensorPotential α A := by
    rw [tensor_gibbs_energy]
    exact sub_le_self _ (mul_nonneg (by positivity) (tensorSquare_nonneg _))
  exact ⟨q, hq, fun f hf => hE.trans ((hA _).trans (tensor_energy_bound α f hf).1)⟩

end Coelestis.SoftMatter
