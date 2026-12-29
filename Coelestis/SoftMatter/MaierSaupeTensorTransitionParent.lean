import Coelestis.SoftMatter.MaierSaupeTensorParent

/-!
# PS-14 · First-order transition of the full spherical Maier–Saupe model

For a full equilibrium, the second-moment tensor is axial. In its director
the full squared-dot-product energy equals the scalar orientational energy
up to the normalization constant. The Frobenius residual gives the
global comparison against arbitrary finite-entropy orientation densities.
The uniform law of the polar cosine transfers the fixed-axis phase
diagram to the full tensor model at positive coupling.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter Matrix
open scoped ENNReal InnerProductSpace BigOperators

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

open private tensorPair tensorSquare_sub tensorSquare_nonneg tensorPair_self tensorLaw_ae_sphere
  tensor_weighted_sum_integrable tensor_weighted_sum_integral
  from Coelestis.SoftMatter.MaierSaupeTensorParent

private noncomputable def tensorAxis (n : MaierSaupeSphere) : E → ℝ :=
  fun x => ⟪(n : E), x⟫_ℝ

private noncomputable def tensorOuter (v : E) : Mat := fun i j => v i * v j

private theorem tensorPair_comm (A B : Mat) : tensorPair A B = tensorPair B A := by
  simp only [tensorPair, mul_comm (A _ _)]

private theorem tensorPair_add_right (A B C : Mat) :
    tensorPair A (B + C) = tensorPair A B + tensorPair A C := by
  simp only [tensorPair, Matrix.add_apply, Fin.sum_univ_three]
  ring

private theorem tensorPair_smul_right (A B : Mat) (r : ℝ) :
    tensorPair A (r • B) = r * tensorPair A B := by
  simp only [tensorPair, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem tensorPair_one_right (A : Mat) : tensorPair A 1 = A.trace := by
  norm_num [tensorPair, Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_three]

private theorem tensorMoment_trace (f : E → ℝ) (hf : IsMaierSaupeTensorDensity f) :
    (maierSaupeTensorMoment f).trace = 1 := by
  rw [← tensorPair_one_right, tensorPair_comm, ← tensor_weighted_sum_integral f hf.2.1 1]
  calc
    _ = ∫ x, f x ∂maierSaupeTensorLaw := by
      apply integral_congr_ae
      filter_upwards [tensorLaw_ae_sphere] with x hx
      have hnorm := EuclideanSpace.real_norm_sq_eq x
      rw [hx, one_pow, Fin.sum_univ_three] at hnorm
      simp only [Matrix.one_apply, Fin.sum_univ_three]
      norm_num
      linear_combination -f x * hnorm
    _ = 1 := hf.2.2.1

private theorem axis_pair_integral (f : E → ℝ)
    (hf : IsMaierSaupeTensorDensity f) (n : MaierSaupeSphere) :
    tensorPair (maierSaupeTensorMoment f) (tensorOuter n) =
      ∫ x, f x * (tensorAxis n x) ^ 2 ∂maierSaupeTensorLaw := by
  rw [tensorPair_comm, ← tensor_weighted_sum_integral f hf.2.1 (tensorOuter n)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [tensorOuter, tensorAxis, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  ring

private theorem tensorAxis_order (f : E → ℝ) (hf : IsMaierSaupeTensorDensity f)
    (n : MaierSaupeSphere) :
    maierSaupeOrientationMoment maierSaupeTensorLaw (tensorAxis n) f =
      (3 * tensorPair (maierSaupeTensorMoment f) (tensorOuter n) - 1) / 2 := by
  have hp : Integrable (fun x => f x * (tensorAxis n x) ^ 2) maierSaupeTensorLaw := by
    have h := tensor_weighted_sum_integrable f hf.2.1 (tensorOuter n)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [tensorOuter, tensorAxis, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
    ring
  rw [axis_pair_integral f hf n, maierSaupeOrientationMoment]
  have hPoint (x : E) : f x * maierSaupePolarOrder (tensorAxis n x) =
      (3 * (f x * (tensorAxis n x) ^ 2) - f x) / 2 := by
    unfold maierSaupePolarOrder
    ring
  simp_rw [hPoint]
  rw [integral_div, integral_sub (hp.const_mul 3) hf.2.1, integral_const_mul, hf.2.2.1]

private theorem tensorOuter_trace (n : MaierSaupeSphere) : (tensorOuter n).trace = 1 := by
  have hn : ‖(n : E)‖ = 1 := by simpa [Metric.mem_sphere] using n.property
  have h := EuclideanSpace.real_norm_sq_eq (n : E)
  rw [hn, one_pow] at h
  simpa [Matrix.trace, Matrix.diag, tensorOuter, pow_two] using h.symm

private theorem tensorOuter_square (n : MaierSaupeSphere) : maierSaupeTensorSquare (tensorOuter n) = 1 := by
  have hn : ‖(n : E)‖ = 1 := by simpa [Metric.mem_sphere] using n.property
  have hs := EuclideanSpace.real_norm_sq_eq (n : E)
  rw [hn, one_pow, Fin.sum_univ_three] at hs
  simp only [maierSaupeTensorSquare, tensorOuter, Fin.sum_univ_three]
  linear_combination -((n : E) 0 ^ 2 + (n : E) 1 ^ 2 + (n : E) 2 ^ 2 + 1) * hs

private theorem axial_square_decomposition (f : E → ℝ) (hf : IsMaierSaupeTensorDensity f)
    (n : MaierSaupeSphere) :
    let A := maierSaupeTensorMoment f
    let S := maierSaupeOrientationMoment maierSaupeTensorLaw (tensorAxis n) f
    let B := ((1 - S) / 3) • (1 : Mat) + S • tensorOuter n
    maierSaupeTensorSquare A = 1 / 3 + (2 / 3) * S ^ 2 + maierSaupeTensorSquare (A - B) := by
  let A := maierSaupeTensorMoment f
  let S := maierSaupeOrientationMoment maierSaupeTensorLaw (tensorAxis n) f
  let a := (1 - S) / 3
  let N := tensorOuter n
  let B := a • (1 : Mat) + S • N
  have hAN : tensorPair A N = (1 + 2 * S) / 3 := by
    have h := tensorAxis_order f hf n
    change S = (3 * tensorPair A N - 1) / 2 at h
    linarith
  have hA : A.trace = 1 := tensorMoment_trace f hf
  have hN : N.trace = 1 := tensorOuter_trace n
  have hNN : tensorPair N N = 1 := (tensorPair_self N).trans (tensorOuter_square n)
  have hOne : tensorPair (1 : Mat) 1 = 3 := by
    rw [tensorPair_one_right]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have hPair (C : Mat) : tensorPair C B = a * C.trace + S * tensorPair C N := by
    rw [show B = a • (1 : Mat) + S • N from rfl, tensorPair_add_right,
      tensorPair_smul_right, tensorPair_smul_right, tensorPair_one_right]
  have hBN : tensorPair B N = a + S := by
    rw [tensorPair_comm B N, hPair, hN, hNN, mul_one, mul_one]
  have hBT : B.trace = 3 * a + S := by
    rw [← tensorPair_one_right, tensorPair_comm B 1, hPair, tensorPair_comm 1 N, tensorPair_one_right, hN]
    have h := hOne
    rw [tensorPair_one_right] at h
    rw [h]
    ring
  change maierSaupeTensorSquare A = 1 / 3 + (2 / 3) * S ^ 2 + maierSaupeTensorSquare (A - B)
  rw [tensorSquare_sub, ← tensorPair_self B, hPair A, hPair B, hA, hAN, hBN, hBT]
  dsimp only [a]
  ring

private theorem axial_moment_repr (A : Mat) (L : E ≃ₗᵢ[ℝ] E) (lam : Fin 3 → ℝ)
    (hDiag : ∀ x : E, ∀ i : Fin 3, L (A.toEuclideanLin x) i = lam i * L x i)
    (hPair : lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2) :
    ∃ (n : MaierSaupeSphere) (a d : ℝ), A = a • (1 : Mat) + d • tensorOuter n := by
  have hShape : ∃ (k : Fin 3) (a d : ℝ),
      ∀ i, lam i = a + d * (if i = k then 1 else 0) := by
    rcases hPair with h | h | h
    · refine ⟨2, lam 0, lam 2 - lam 0, ?_⟩
      intro i
      fin_cases i <;> norm_num <;> linarith
    · refine ⟨1, lam 0, lam 1 - lam 0, ?_⟩
      intro i
      fin_cases i <;> norm_num <;> linarith
    · refine ⟨0, lam 1, lam 0 - lam 1, ?_⟩
      intro i
      fin_cases i <;> norm_num <;> linarith
  obtain ⟨k, a, d, hl⟩ := hShape
  let e : E := EuclideanSpace.single k 1
  let v := L.symm e
  have hv : ‖v‖ = 1 := by simp [v, e, PiLp.norm_single]
  let n : MaierSaupeSphere := ⟨v, by simpa [Metric.mem_sphere] using hv⟩
  let B := a • (1 : Mat) + d • tensorOuter n
  have hLv : L v = e := L.apply_symm_apply e
  have hCos (x : E) : ⟪v, x⟫_ℝ = L x k := by
    rw [← L.inner_map_map v x, hLv]
    simp [e, EuclideanSpace.inner_single_left]
  have hB (x : E) : B.toEuclideanLin x = a • x + (d * ⟪v, x⟫_ℝ) • v := by
    ext i
    simp only [B, n, tensorOuter, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.one_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply,
      Real.inner_apply]
    fin_cases i <;> norm_num <;> ring
  refine ⟨n, a, d, Matrix.toEuclideanLin.injective ?_⟩
  ext x i
  have h : L (A.toEuclideanLin x) = L (B.toEuclideanLin x) := by
    ext j
    rw [hDiag x j, hl j, hB x, map_add, map_smul, map_smul, hLv, hCos]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.single, PiLp.single_apply]
    split_ifs with hj
    · subst j
      ring
    · ring
  exact congrArg (fun z : E => z i) (L.injective h)

private theorem tensorEnergy_axis_identity (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorDensity f) (n : MaierSaupeSphere) :
    let A := maierSaupeTensorMoment f
    let S := maierSaupeOrientationMoment maierSaupeTensorLaw (tensorAxis n) f
    let B := ((1 - S) / 3) • (1 : Mat) + S • tensorOuter n
    maierSaupeTensorEnergy α f = maierSaupeOrientationEnergy maierSaupeTensorLaw
      (tensorAxis n) (3 / (4 * α)) f - α / 6 - α / 2 * maierSaupeTensorSquare (A - B) := by
  dsimp only
  rw [maierSaupeTensorEnergy, maierSaupe_tensor_interaction_eq f hf.2.1, axial_square_decomposition f hf n,
    maierSaupeOrientationEnergy]
  field_simp [hα.ne']
  <;> ring

private theorem axis_density (f : E → ℝ) (hf : IsMaierSaupeTensorDensity f) (n : MaierSaupeSphere) :
    IsMaierSaupeOrientationDensity maierSaupeTensorLaw (tensorAxis n) f := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, hf.2.2.2⟩
  have hDiff := ((tensor_weighted_sum_integrable f hf.2.1 (tensorOuter n)).const_mul 3).sub hf.2.1
  have hEq : (fun x => f x * maierSaupePolarOrder (tensorAxis n x)) =
      fun x => (3 * (∑ i, ∑ j, tensorOuter n i j * (f x * (x i * x j))) - f x) / 2 := by
    funext x
    simp only [maierSaupePolarOrder, tensorAxis, tensorOuter, Fin.sum_univ_three,
      PiLp.inner_apply, Real.inner_apply]
    ring
  rw [hEq]
  exact hDiff.div_const 2

/-- In the director picked by any full equilibrium, its free energy
reduces exactly to the fixed-axis scalar problem with inverse coupling
`3/(4α)`. Every scalar equilibrium for that director also minimizes
the full tensor free energy. -/
theorem maierSaupe_tensor_minimizer_fixed_axis (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorMinimizer α f) :
    ∃ n : MaierSaupeSphere,
      let c := fun x : E => ⟪(n : E), x⟫_ℝ
      let b := 3 / (4 * α)
      IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw c b f ∧
        maierSaupeTensorEnergy α f = maierSaupeOrientationEnergy maierSaupeTensorLaw c b f - α / 6 ∧
        ∀ g, IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw c b g →
          IsMaierSaupeTensorMinimizer α g := by
  obtain ⟨L, lam, hDiag, hPair⟩ := maierSaupe_tensor_global_minimizer_uniaxial α hα f hf
  obtain ⟨n, a, d, hShape⟩ := axial_moment_repr _ L lam hDiag hPair
  let N := tensorOuter n
  let A := maierSaupeTensorMoment f
  let m := maierSaupeOrientationMoment maierSaupeTensorLaw (tensorAxis n) f
  change A = a • (1 : Mat) + d • N at hShape
  have hTrace := tensorMoment_trace f hf.1
  change A.trace = 1 at hTrace
  rw [hShape, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    tensorOuter_trace n] at hTrace
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three, N] at hTrace
  have hPairAN : tensorPair A N = a + d := by
    rw [hShape, tensorPair_comm, tensorPair_add_right, tensorPair_smul_right, tensorPair_smul_right,
      tensorPair_one_right, tensorPair_self, tensorOuter_trace n, tensorOuter_square n]
    ring
  have hm : m = d := by
    change maierSaupeOrientationMoment maierSaupeTensorLaw (tensorAxis n) f = d
    rw [tensorAxis_order f hf.1 n, hPairAN]
    linarith only [hTrace]
  have ha : a = (1 - m) / 3 := by linarith only [hTrace, hm]
  have hMatch : A = ((1 - m) / 3) • (1 : Mat) + m • N := by rw [← ha, hm, ← hShape]
  let b := 3 / (4 * α)
  let Eo := maierSaupeOrientationEnergy maierSaupeTensorLaw (tensorAxis n) b
  let Et := maierSaupeTensorEnergy α
  have hEq : Et f = Eo f - α / 6 := by
    have h := tensorEnergy_axis_identity α hα f hf.1 n
    change Et f = Eo f - α / 6 - α / 2 *
      maierSaupeTensorSquare (A - (((1 - m) / 3) • (1 : Mat) + m • N)) at h
    simpa [← hMatch, maierSaupeTensorSquare] using h
  have hLe (g : E → ℝ) (hg : IsMaierSaupeTensorDensity g) : Et g ≤ Eo g - α / 6 := by
    change maierSaupeTensorEnergy α g ≤
      maierSaupeOrientationEnergy maierSaupeTensorLaw (tensorAxis n) b g - α / 6
    rw [tensorEnergy_axis_identity α hα g hg n]
    exact sub_le_self _ (mul_nonneg (by positivity) (tensorSquare_nonneg _))
  have adm (g : E → ℝ) (hg : IsMaierSaupeOrientationDensity maierSaupeTensorLaw (tensorAxis n) g) :
      IsMaierSaupeTensorDensity g := ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2⟩
  have hMin (g : E → ℝ) (hg : IsMaierSaupeOrientationDensity maierSaupeTensorLaw (tensorAxis n) g) :
      Eo f ≤ Eo g := by
    have h := (hf.2 g (adm g hg)).trans (hLe g (adm g hg))
    linarith only [hEq, h]
  refine ⟨n, ⟨axis_density f hf.1 n, hMin⟩, hEq, ?_⟩
  intro g hg
  refine ⟨adm g hg.1, fun u hu => ?_⟩
  have h := hg.2 f (axis_density f hf.1 n)
  have hG := hLe g (adm g hg.1)
  have hU := hf.2 u hu
  change Eo g ≤ Eo f at h
  change Et f ≤ Et u at hU
  change Et g ≤ Et u
  linarith only [h, hG, hU, hEq]

private theorem tensorAxis_measurable (n : MaierSaupeSphere) : Measurable (tensorAxis n) :=
  (continuous_const.inner continuous_id).measurable

private theorem tensorAxis_law (n : MaierSaupeSphere) :
    maierSaupeTensorLaw.map (tensorAxis n) = maierSaupeAngularMeasure := by
  rw [maierSaupeTensorLaw, Measure.map_map (tensorAxis_measurable n) measurable_subtypeVal]
  exact maierSaupe_sphere_cosine_uniform n

open private orientation_minimizer_of_scalar orientation_energy_bound orientation_gibbs_zero
  from Coelestis.SoftMatter.MaierSaupeTransitionParent

private theorem scalar_minimum_transfer (b : ℝ) (hb : 0 < b) (n n₀ : MaierSaupeSphere)
    (f : E → ℝ) (hf : IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw (tensorAxis n) b f) :
    let μ := maierSaupeTensorLaw
    ∃ g, IsMaierSaupeOrientationMinimizer μ (tensorAxis n₀) b g ∧
      maierSaupeOrientationMoment μ (tensorAxis n₀) g = maierSaupeOrientationMoment μ (tensorAxis n) f ∧
      maierSaupeOrientationEnergy μ (tensorAxis n₀) b g = maierSaupeOrientationEnergy μ (tensorAxis n) b f := by
  let μ := maierSaupeTensorLaw
  let m := maierSaupeOrientationMoment μ (tensorAxis n) f
  let x := m / (2 * b)
  let g := fun z => maierSaupeGibbsDensity x (tensorAxis n₀ z)
  obtain ⟨hMin, hG⟩ := (maierSaupe_orientation_minimizer_iff μ (tensorAxis n)
    (tensorAxis_measurable n) (tensorAxis_law n) b hb f hf.1).mp hf
  have hLift := orientation_minimizer_of_scalar μ (tensorAxis n₀)
    (tensorAxis_measurable n₀) (tensorAxis_law n₀) b hb x hMin
  change IsMaierSaupeOrientationMinimizer μ (tensorAxis n₀) b g ∧
    maierSaupeOrientationMoment μ (tensorAxis n₀) g = 2 * b * x at hLift
  have hm : maierSaupeOrientationMoment μ (tensorAxis n₀) g = m := by
    rw [hLift.2]
    dsimp only [x]
    field_simp [hb.ne']
  have he := (orientation_energy_bound μ (tensorAxis n) (tensorAxis_measurable n)
    (tensorAxis_law n) b hb f hf.1).2.mpr hG
  have hg := (orientation_energy_bound μ (tensorAxis n₀) (tensorAxis_measurable n₀)
    (tensorAxis_law n₀) b hb g hLift.1.1).2
  dsimp only at hg
  rw [hm] at hg
  change
    (maierSaupeOrientationEnergy μ (tensorAxis n₀) b g = b * x ^ 2 - Real.log (maierSaupeAngularZ x)
      ↔ g =ᵐ[μ] fun z => maierSaupeGibbsDensity x (tensorAxis n₀ z)) at hg
  exact ⟨g, hLift.1, hm, (hg.mpr Filter.EventuallyEq.rfl).trans he.symm⟩

private theorem lift_axis_minimum_to_tensor (α : ℝ) (hα : 0 < α) (n₀ : MaierSaupeSphere)
    (g : E → ℝ) (hg : IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw (tensorAxis n₀)
      (3 / (4 * α)) g) : IsMaierSaupeTensorMinimizer α g := by
  let μ := maierSaupeTensorLaw
  let b := 3 / (4 * α)
  obtain ⟨f, hf⟩ := maierSaupe_tensor_exists_minimizer α hα
  obtain ⟨n, hn, hEq, _⟩ := maierSaupe_tensor_minimizer_fixed_axis α hα f hf
  obtain ⟨w, hw, _, he⟩ := scalar_minimum_transfer b (by dsimp [b]; positivity) n n₀ f hn
  have hG : IsMaierSaupeTensorDensity g := ⟨hg.1.1, hg.1.2.1, hg.1.2.2.1, hg.1.2.2.2.2⟩
  have hLe : maierSaupeTensorEnergy α g ≤
      maierSaupeOrientationEnergy μ (tensorAxis n₀) b g - α / 6 := by
    rw [tensorEnergy_axis_identity α hα g hG n₀]
    exact sub_le_self _ (mul_nonneg (by positivity) (tensorSquare_nonneg _))
  have hComp := (hg.2 w hw.1).trans he.le
  refine ⟨hG, fun u hu => ?_⟩
  exact ((hLe.trans (sub_le_sub_right hComp _)).trans_eq hEq.symm).trans (hf.2 u hu)

/-- The full spherical Maier–Saupe tensor model has a first-order
transition, with the same coexistence and order gap as its fixed-axis
scalar model under the inverse-coupling conversion `α = 3/(4b)`. -/
theorem maierSaupe_tensor_first_order_transition :
    ∃ b₀ δ : ℝ, 1 / 10 < b₀ ∧ 0 < δ ∧
      IsMaierSaupeTensorMinimizer (3 / (4 * b₀)) (fun _ => 1) ∧
      (∃ (f : E → ℝ) (n : MaierSaupeSphere),
        IsMaierSaupeTensorMinimizer (3 / (4 * b₀)) f ∧
        maierSaupeOrientationMoment maierSaupeTensorLaw (fun x : E => ⟪(n : E), x⟫_ℝ) f = δ) ∧
      (∀ b > b₀, IsMaierSaupeTensorMinimizer (3 / (4 * b)) (fun _ => 1) ∧
        ∀ f, IsMaierSaupeTensorMinimizer (3 / (4 * b)) f → f =ᵐ[maierSaupeTensorLaw] fun _ => 1) ∧
      (∀ b : ℝ, 0 < b → b < b₀ → ∀ f, IsMaierSaupeTensorMinimizer (3 / (4 * b)) f →
        ∃ n : MaierSaupeSphere, δ ≤
          maierSaupeOrientationMoment maierSaupeTensorLaw (fun x : E => ⟪(n : E), x⟫_ℝ) f) := by
  let n₀ : MaierSaupeSphere := ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  let μ := maierSaupeTensorLaw
  obtain ⟨b₀, y, δ, hb₀, _, hδ, _, hm0, hIso, hOrd, hMoment, _, hWeak, hStrong⟩ :=
    maierSaupe_orientation_first_order_transition μ (tensorAxis n₀)
      (tensorAxis_measurable n₀) (tensorAxis_law n₀)
  have hConversion (b : ℝ) (hb : 0 < b) : 3 / (4 * (3 / (4 * b))) = b := by
    field_simp [hb.ne']
  have hLift (b : ℝ) (hb : 0 < b) (f : E → ℝ)
      (hf : IsMaierSaupeOrientationMinimizer μ (tensorAxis n₀) b f) :
      IsMaierSaupeTensorMinimizer (3 / (4 * b)) f := by
    apply lift_axis_minimum_to_tensor _ (by positivity) n₀
    simpa only [hConversion b hb] using hf
  have hAxis (b : ℝ) (hb : 0 < b) (f : E → ℝ) (hf : IsMaierSaupeTensorMinimizer (3 / (4 * b)) f) :
      ∃ n : MaierSaupeSphere, IsMaierSaupeOrientationMinimizer μ (tensorAxis n) b f := by
    obtain ⟨n, hn, _, _⟩ := maierSaupe_tensor_minimizer_fixed_axis _ (by positivity) f hf
    have hn' : IsMaierSaupeOrientationMinimizer μ (tensorAxis n) (3 / (4 * (3 / (4 * b)))) f := hn
    exact ⟨n, by simpa only [hConversion b hb] using hn'⟩
  have hb₀p : 0 < b₀ := by linarith
  refine ⟨b₀, δ, hb₀, hδ, hLift b₀ hb₀p _ hIso, ⟨_, n₀, hLift b₀ hb₀p _ hOrd, hMoment⟩, ?_, ?_⟩
  · intro b hb
    have hbpos := hb₀p.trans hb
    obtain ⟨hI, hUnique⟩ := hWeak b hb
    refine ⟨hLift b hbpos _ hI, ?_⟩
    intro f hf
    obtain ⟨n, hn⟩ := hAxis b hbpos f hf
    obtain ⟨g, hg, hMoment, _⟩ := scalar_minimum_transfer b hbpos n n₀ f hn
    have hEq := hUnique g hg
    have hm : maierSaupeOrientationMoment μ (tensorAxis n₀) g = 0 := by
      have h : (∫ x, g x * maierSaupePolarOrder (tensorAxis n₀ x) ∂μ) =
          ∫ x, (1 : ℝ) * maierSaupePolarOrder (tensorAxis n₀ x) ∂μ :=
        integral_congr_ae (hEq.mul Filter.EventuallyEq.rfl)
      exact h.trans hm0
    have hgf := ((maierSaupe_orientation_minimizer_iff μ (tensorAxis n)
      (tensorAxis_measurable n) (tensorAxis_law n) b hbpos f hn.1).mp hn).2
    change f =ᵐ[μ] fun z => maierSaupeGibbsDensity
      (maierSaupeOrientationMoment μ (tensorAxis n) f / (2 * b)) (tensorAxis n z) at hgf
    rw [← hMoment, hm, zero_div] at hgf
    exact hgf.trans (ae_of_all _ fun z => congrFun (orientation_gibbs_zero (tensorAxis n)) z)
  · intro b hb hbb f hf
    obtain ⟨n, hn⟩ := hAxis b hb f hf
    obtain ⟨g, hg, hM, _⟩ := scalar_minimum_transfer b hb n n₀ f hn
    exact ⟨n, (hStrong b hb hbb g hg).trans hM.le⟩

end Coelestis.SoftMatter
