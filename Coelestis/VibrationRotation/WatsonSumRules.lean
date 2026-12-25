import Coelestis.VibrationRotation.WatsonClassicalHamiltonian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Watson's sum rules and the Darling–Dennison weight (VR-13)

**Theory.** Watson (1968) evaluates the pseudopotential of the vibration-rotation Hamiltonian with
sum rules that follow from the completeness of the Eckart normal modes (Meal & Polo 1956), and
with the logarithmic derivatives of `det μ`, where `μ = I'⁻¹ = I''⁻¹ I_e I''⁻¹`. This file derives
those ingredients from the geometry.

**Setting.** As in `VibrationRotation.WatsonClassicalHamiltonian`: point masses `m_α` at the
reference positions `a_α` (centre of mass at the origin), mode vectors `c_α k`, with explicit
hypotheses `hCOM`, `hTrans`, `hOrtho`, `hEckart`, completeness `hSpan` (translations, rotations
and modes span every displacement field), `hIe : det I_e ≠ 0`, and `hM : Σ m ≠ 0` where the
total mass enters. No sum rule is assumed; all are proved from `hSpan` and the Eckart data.

**Derived.**
* `modeSum_parseval`: `Σ_k ⟨c_k, x⟩⟨c_k, y⟩ = ⟨x, y⟩ − M⁻¹ (Σ m x)·(Σ m y) − ρ(x)·I_e⁻¹ρ(y)`.
* `inertiaFirstOrder_mode_eq`: `uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`, `W_uv(α) = (u × a_α) × v`.
* `rotMoment_cross_eq`, `coriolisZeta_dot_eq`: the rotational moment of `u × x` and
  `u·ζ_kl = ⟨c_l, u × c_k⟩`.
* `inertiaFirstOrder_sum_rule`, `coriolisZeta_sum_rule`,
  `coriolisZeta_inertiaFirstOrder_sum_rule`: Watson's quadratic sum rules
  `Σ_k a^{(k)} ⊗ a^{(k)}`, `Σ_l ζ_kl ⊗ ζ_k'l`, `Σ_l ζ_kl ⊗ a^{(l)}` in closed form through `I_e⁻¹`.
* `hasDerivAt_det_line` (Jacobi's formula for `3 × 3` matrices on a line),
  `watsonHalfInertia_line`, `hasDerivAt_log_det_watsonHalfInertia`
  (`∂_k ln det I'' = ½ tr(I''⁻¹ a^{(k)})`), `log_det_reciprocalInertia`
  (`ln det μ = ln det I_e − 2 ln det I''`) and `hasDerivAt_log_darlingDennisonWeight`
  (`∂_k ln (det μ)^{1/4} = −¼ tr(I''⁻¹ a^{(k)})`).

**Not covered here.** The final substitution `U = −(ħ²/8) Σ_a μ_aa` is proved in
`VibrationRotation.WatsonPseudopotential` (with the geometric lemmas in
`VibrationRotation.WatsonPseudopotentialAlgebra`).

Catalogue id: VR-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Mass-weighted inner product of two displacement fields. -/
noncomputable def massDot (m : ι → ℝ) (x y : ι → Fin 3 → ℝ) : ℝ := ∑ α, m α * (x α ⬝ᵥ y α)

/-- Rotational moment `ρ(x) = Σ_α m_α a_α × x_α` of a displacement field. -/
noncomputable def rotMoment (m : ι → ℝ) (a x : ι → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ α, m α • (a α ⨯₃ x α)

private lemma sr_sum_cross_rotation (m : ι → ℝ) (r : ι → Fin 3 → ℝ) (ω : Fin 3 → ℝ) :
    ∑ α, m α • (r α ⨯₃ (ω ⨯₃ r α)) = inertiaTensor m r *ᵥ ω := by
  rw [inertiaTensor, sum_mulVec]
  refine Finset.sum_congr rfl fun α _ => ?_
  ext i
  fin_cases i <;>
  simp [cross_apply, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;>
  ring

/-- The facts of a decomposition `x = t + θ × a + Σ z_k c_k`. -/
private lemma decomp_facts [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (x : ι → Fin 3 → ℝ) (t θ : Fin 3 → ℝ) (z : κ → ℝ)
    (hx : ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α) :
    ∑ α, m α • x α = (∑ α, m α) • t ∧ rotMoment m a x = inertiaTensor m a *ᵥ θ ∧
      ∀ l, ∑ α, m α * (c α l ⬝ᵥ x α) = z l := by
  have hRotSum : ∑ α, m α • (θ ⨯₃ a α) = 0 := by
    rw [← map_zero (crossProduct θ), ← hCOM, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_smul]
  have hVibSum : ∀ f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), (∀ k, ∑ α, m α • f (c α k) = 0) →
      ∑ α, m α • f (bodyVelocity c z α) = 0 := by
    intro f hf
    simp only [bodyVelocity, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [smul_comm (m _) (z k), ← Finset.smul_sum, hf k, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hx, smul_add, Finset.sum_add_distrib, hRotSum, ← Finset.sum_smul]
    have h := hVibSum LinearMap.id (fun k => by simpa using hTrans k)
    simp only [LinearMap.id_apply] at h
    rw [h]
    simp
  · have hEckZ : ∑ α, m α • (a α ⨯₃ bodyVelocity c z α) = 0 := by
      simp only [bodyVelocity, map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [smul_comm (m _) (z k), ← Finset.smul_sum, hEckart k, smul_zero]
    have hTr : ∑ α, m α • (a α ⨯₃ t) = 0 := by
      have : ∑ α, m α • (a α ⨯₃ t) = (∑ α, m α • a α) ⨯₃ t := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [this, hCOM, map_zero, LinearMap.zero_apply]
    simp only [rotMoment, hx, map_add, smul_add, Finset.sum_add_distrib, hTr, hEckZ, zero_add,
      add_zero, sr_sum_cross_rotation]
  · intro l
    have h1 : ∑ α, m α * (c α l ⬝ᵥ t) = 0 := by
      have : ∑ α, m α * (c α l ⬝ᵥ t) = (∑ α, m α • c α l) ⬝ᵥ t := by
        simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [this, hTrans l, zero_dotProduct]
    have h2 : ∑ α, m α * (c α l ⬝ᵥ (θ ⨯₃ a α)) = 0 := by
      have : ∑ α, m α * (c α l ⬝ᵥ (θ ⨯₃ a α)) = θ ⬝ᵥ ∑ α, m α • (a α ⨯₃ c α l) := by
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun α _ => by rw [triple_product_permutation]
      rw [this, hEckart l, dotProduct_zero]
    have h3 : ∑ α, m α * (c α l ⬝ᵥ bodyVelocity c z α) = z l := by
      simp only [bodyVelocity, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ α, m α * (z k * (c α l ⬝ᵥ c α k)) = z k * (if l = k then 1 else 0) := by
        intro k
        rw [← hOrtho l k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [hx, dotProduct_add, mul_add, Finset.sum_add_distrib, h1, h2, h3, zero_add]

/-- **Completeness relation (Parseval form).** For a complete set of Eckart normal modes,
`Σ_k ⟨c_k, x⟩ ⟨c_k, y⟩ = ⟨x, y⟩ − M⁻¹ (Σ m x)·(Σ m y) − ρ(x)·I_e⁻¹ ρ(y)` for all displacement
fields `x`, `y`, where `⟨·,·⟩` is the mass-weighted inner product, `M = Σ m` and
`ρ(x) = Σ m a × x`. -/
theorem modeSum_parseval [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (x y : ι → Fin 3 → ℝ) :
    ∑ k, massDot m (fun α => c α k) x * massDot m (fun α => c α k) y =
      massDot m x y - (∑ α, m α)⁻¹ * ((∑ α, m α • x α) ⬝ᵥ (∑ α, m α • y α)) -
        rotMoment m a x ⬝ᵥ ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a y) := by
  obtain ⟨t, θ, z, hx⟩ := hSpan x
  obtain ⟨t', θ', z', hy⟩ := hSpan y
  obtain ⟨hxT, hxR, hxV⟩ := decomp_facts m a c hCOM hTrans hOrtho hEckart x t θ z hx
  obtain ⟨hyT, hyR, hyV⟩ := decomp_facts m a c hCOM hTrans hOrtho hEckart y t' θ' z' hy
  have hU : IsUnit (inertiaTensor m a).det := isUnit_iff_ne_zero.mpr hIe
  -- expand ⟨x, y⟩ using the decomposition of y
  have hXY : massDot m x y = (∑ α, m α • x α) ⬝ᵥ t' + θ' ⬝ᵥ rotMoment m a x +
      ∑ k, z' k * massDot m (fun α => c α k) x := by
    simp only [massDot, hy, dotProduct_add, mul_add, Finset.sum_add_distrib, rotMoment,
      bodyVelocity, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum, sum_dotProduct,
      smul_dotProduct]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun α _ => by rw [triple_product_permutation]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => by
        rw [dotProduct_comm]; ring
  have hCx : ∀ k, massDot m (fun α => c α k) x = z k := hxV
  have hCy : ∀ k, massDot m (fun α => c α k) y = z' k := hyV
  simp only [hCx, hCy]
  rw [hXY, hxT, hyT, hxR, hyR, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  simp only [hCx, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm θ']
  field_simp
  ring_nf
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The field `W_uv(α) = (u × a_α) × v`; `uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`. -/
def rotRotField (a : ι → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ι → Fin 3 → ℝ :=
  fun α => (u ⨯₃ a α) ⨯₃ v

private lemma firstOrder_point (a c u v : Fin 3 → ℝ) :
    u ⬝ᵥ (((2 * (a ⬝ᵥ c)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecMulVec a c - vecMulVec c a) *ᵥ v) =
      2 * (c ⬝ᵥ ((u ⨯₃ a) ⨯₃ v)) - (u ⨯₃ v) ⬝ᵥ (a ⨯₃ c) := by
  simp [cross_apply, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
  ring

private lemma cross_cross_point (a d ω : Fin 3 → ℝ) :
    a ⨯₃ (ω ⨯₃ d) = (1 / 2 : ℝ) • (((2 * (a ⬝ᵥ d)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      vecMulVec a d - vecMulVec d a) *ᵥ ω) + (1 / 2 : ℝ) • (ω ⨯₃ (a ⨯₃ d)) := by
  ext i
  fin_cases i <;>
  simp [cross_apply, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.one_apply] <;> ring

omit [Fintype κ] in
/-- **Inertia derivatives as mode projections.** Under the Eckart condition,
`uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`. -/
theorem inertiaFirstOrder_mode_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (k : κ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v) =
      2 * massDot m (fun α => c α k) (rotRotField a u v) := by
  simp only [inertiaFirstOrder, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    smul_eq_mul, firstOrder_point, mul_sub, Finset.sum_sub_distrib]
  have h0 : ∑ α, m α * ((u ⨯₃ v) ⬝ᵥ (a α ⨯₃ c α k)) = 0 := by
    have : ∑ α, m α * ((u ⨯₃ v) ⬝ᵥ (a α ⨯₃ c α k)) =
        (u ⨯₃ v) ⬝ᵥ ∑ α, m α • (a α ⨯₃ c α k) := by
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [this, hEckart k, dotProduct_zero]
  rw [h0, sub_zero, massDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by simp only [rotRotField]; ring

/-- `ρ(u × x) = ½ A(x) u` for a field with `Σ m a × x = 0`. -/
theorem rotMoment_cross_eq (m : ι → ℝ) (a x : ι → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (hEck : ∑ α, m α • (a α ⨯₃ x α) = 0) :
    rotMoment m a (fun α => u ⨯₃ x α) = (1 / 2 : ℝ) • (inertiaFirstOrder m a x *ᵥ u) := by
  unfold rotMoment
  rw [Finset.sum_congr rfl fun α _ => by rw [cross_cross_point (a α) (x α) u]]
  simp only [smul_add, Finset.sum_add_distrib]
  have h2 : ∑ α, m α • ((1 / 2 : ℝ) • (u ⨯₃ (a α ⨯₃ x α))) =
      (1 / 2 : ℝ) • (u ⨯₃ ∑ α, m α • (a α ⨯₃ x α)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_comm]
  rw [h2, hEck, map_zero, smul_zero, add_zero, inertiaFirstOrder, sum_mulVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_mulVec, smul_comm]

omit [Fintype κ] in
/-- `u · ζ_kl = ⟨c_l, u × c_k⟩`. -/
theorem coriolisZeta_dot_eq (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (k l : κ) (u : Fin 3 → ℝ) :
    u ⬝ᵥ coriolisZeta m c k l = massDot m (fun α => c α l) (fun α => u ⨯₃ c α k) := by
  simp only [coriolisZeta, massDot, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => by
    rw [triple_product_permutation, triple_product_permutation]

/-- **Watson's inertia-derivative sum rule.** For a complete set of Eckart normal modes,
`Σ_k (uᵀ a^{(k)} v)(u'ᵀ a^{(k)} v') = 4 [⟨W_uv, W_u'v'⟩ − ρ(W_uv)·I_e⁻¹ ρ(W_u'v')]`. -/
theorem inertiaFirstOrder_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (u v u' v' : Fin 3 → ℝ) :
    ∑ k, (u ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v)) *
        (u' ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v')) =
      4 * (massDot m (rotRotField a u v) (rotRotField a u' v') -
        rotMoment m a (rotRotField a u v) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a (rotRotField a u' v'))) := by
  have hW : ∀ u v : Fin 3 → ℝ, ∑ α, m α • rotRotField a u v α = 0 := by
    intro u v
    have : ∑ α, m α • rotRotField a u v α = (u ⨯₃ ∑ α, m α • a α) ⨯₃ v := by
      simp only [rotRotField, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [this, hCOM]; simp
  simp only [inertiaFirstOrder_mode_eq m a c hEckart]
  have hP := modeSum_parseval m a c hCOM hTrans hOrtho hEckart hSpan hIe hM
    (rotRotField a u v) (rotRotField a u' v')
  rw [hW, hW, zero_dotProduct, mul_zero, sub_zero] at hP
  rw [← hP, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Meal–Polo Coriolis sum rule.** For a complete set of Eckart normal modes,
`Σ_l (u·ζ_kl)(u'·ζ_k'l) = ⟨u × c_k, u' × c_k'⟩ − ¼ (a^{(k)} u)·I_e⁻¹ (a^{(k')} u')`. -/
theorem coriolisZeta_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k k' : κ) (u u' : Fin 3 → ℝ) :
    ∑ l, (u ⬝ᵥ coriolisZeta m c k l) * (u' ⬝ᵥ coriolisZeta m c k' l) =
      massDot m (fun α => u ⨯₃ c α k) (fun α => u' ⨯₃ c α k') -
        (1 / 4 : ℝ) * ((inertiaFirstOrder m a (fun α => c α k) *ᵥ u) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ (inertiaFirstOrder m a (fun α => c α k') *ᵥ u'))) := by
  have hT : ∀ (j : κ) (w : Fin 3 → ℝ), ∑ α, m α • (w ⨯₃ c α j) = 0 := by
    intro j w
    rw [← map_zero (crossProduct w), ← hTrans j, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_smul]
  simp only [coriolisZeta_dot_eq]
  have hP := modeSum_parseval m a c hCOM hTrans hOrtho hEckart hSpan hIe hM
    (fun α => u ⨯₃ c α k) (fun α => u' ⨯₃ c α k')
  rw [hT, hT, zero_dotProduct, mul_zero, sub_zero,
    rotMoment_cross_eq m a _ u (hEckart k), rotMoment_cross_eq m a _ u' (hEckart k'),
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hP
  rw [hP]
  ring

/-- **Mixed Coriolis–inertia sum rule.** For a complete set of Eckart normal modes,
`Σ_l (u·ζ_kl)(u'ᵀ a^{(l)} v') = 2 [⟨u × c_k, W_u'v'⟩ − ½ (a^{(k)} u)·I_e⁻¹ ρ(W_u'v')]`. -/
theorem coriolisZeta_inertiaFirstOrder_sum_rule [DecidableEq κ] (m : ι → ℝ)
    (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k : κ) (u u' v' : Fin 3 → ℝ) :
    ∑ l, (u ⬝ᵥ coriolisZeta m c k l) *
        (u' ⬝ᵥ (inertiaFirstOrder m a (fun α => c α l) *ᵥ v')) =
      2 * (massDot m (fun α => u ⨯₃ c α k) (rotRotField a u' v') -
        (1 / 2 : ℝ) * ((inertiaFirstOrder m a (fun α => c α k) *ᵥ u) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a (rotRotField a u' v')))) := by
  have hT : ∑ α, m α • (u ⨯₃ c α k) = 0 := by
    rw [← map_zero (crossProduct u), ← hTrans k, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_smul]
  have hW : ∑ α, m α • rotRotField a u' v' α = 0 := by
    have : ∑ α, m α • rotRotField a u' v' α = (u' ⨯₃ ∑ α, m α • a α) ⨯₃ v' := by
      simp only [rotRotField, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [this, hCOM]; simp
  simp only [coriolisZeta_dot_eq, inertiaFirstOrder_mode_eq m a c hEckart]
  have hP := modeSum_parseval m a c hCOM hTrans hOrtho hEckart hSpan hIe hM
    (fun α => u ⨯₃ c α k) (rotRotField a u' v')
  rw [hT, hW, zero_dotProduct, mul_zero, sub_zero,
    rotMoment_cross_eq m a _ u (hEckart k), smul_dotProduct, smul_eq_mul] at hP
  rw [← hP, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### Logarithmic derivative of `det I''` -/

private lemma det_line_poly (N B : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (N + t • B).det = N.det + t * (adjugate N * B).trace +
      t ^ 2 * (((N + B).det + (N - B).det) / 2 - N.det) + t ^ 3 * B.det := by
  simp only [det_fin_three, adjugate_fin_three, trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

/-- Jacobi's formula for `3 × 3` matrices along a line. -/
theorem hasDerivAt_det_line (N B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => (N + t • B).det) (adjugate N * B).trace 0 := by
  have hEq : (fun t : ℝ => (N + t • B).det) = fun t => N.det + t * (adjugate N * B).trace +
      t ^ 2 * (((N + B).det + (N - B).det) / 2 - N.det) + t ^ 3 * B.det :=
    funext (det_line_poly N B)
  rw [hEq]
  have h1 : HasDerivAt (fun t : ℝ => t * (adjugate N * B).trace) (adjugate N * B).trace 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (adjugate N * B).trace
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (((N + B).det + (N - B).det) / 2 - N.det)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (((N + B).det + (N - B).det) / 2 - N.det)
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3 * B.det) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).mul_const B.det
  have hAll := (((hasDerivAt_const (0 : ℝ) N.det).add h1).add h2).add h3
  convert hAll using 1
  ring

omit [Fintype ι] in
private lemma bodyVelocity_line (c : ι → κ → Fin 3 → ℝ) [DecidableEq κ] (Q : κ → ℝ) (k : κ)
    (t : ℝ) : bodyVelocity c (Q + t • Pi.single k 1) = fun α => bodyVelocity c Q α + t • c α k := by
  funext α
  simp only [bodyVelocity, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma inertiaFirstOrder_add_smul (m : ι → ℝ) (a d e : ι → Fin 3 → ℝ) (t : ℝ) :
    inertiaFirstOrder m a (fun α => d α + t • e α) =
      inertiaFirstOrder m a d + t • inertiaFirstOrder m a e := by
  ext i j
  simp only [inertiaFirstOrder, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, vecMulVec, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

/-- `I''(Q + t e_k) = I''(Q) + t · ½ a^{(k)}`. -/
theorem watsonHalfInertia_line [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (k : κ) (t : ℝ) :
    watsonHalfInertia m a c (Q + t • Pi.single k 1) =
      watsonHalfInertia m a c Q + t • ((1 / 2 : ℝ) • inertiaFirstOrder m a (fun α => c α k)) := by
  rw [watsonHalfInertia, bodyVelocity_line, inertiaFirstOrder_add_smul, watsonHalfInertia,
    smul_add, smul_comm t]
  abel

/-- **Logarithmic derivative of `det I''`.** `∂_k ln det I'' = ½ tr(I''⁻¹ a^{(k)})` wherever
`det I'' ≠ 0`. -/
theorem hasDerivAt_log_det_watsonHalfInertia [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (k : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (watsonHalfInertia m a c (Q + t • Pi.single k 1)).det)
      ((1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *
        inertiaFirstOrder m a (fun α => c α k)).trace) 0 := by
  simp only [watsonHalfInertia_line]
  have hD := (hasDerivAt_det_line (watsonHalfInertia m a c Q)
    ((1 / 2 : ℝ) • inertiaFirstOrder m a (fun α => c α k))).log (by simpa using hN)
  convert hD using 1
  rw [inv_def, Ring.inverse_eq_inv', smul_mul, trace_smul, Matrix.mul_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, zero_smul, add_zero]
  field_simp

/-- `ln det μ = ln det I_e − 2 ln det I''` for `μ = I'⁻¹` (from Watson's factorisation). -/
theorem log_det_reciprocalInertia [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    Real.log ((effectiveInertia m a c Q)⁻¹).det =
      Real.log (inertiaTensor m a).det - 2 * Real.log (watsonHalfInertia m a c Q).det := by
  have hDet := effectiveInertia_det m a c hCOM hTrans hOrtho hEckart hSpan hIe Q
  have hI' : (effectiveInertia m a c Q).det = (watsonHalfInertia m a c Q).det ^ 2 /
      (inertiaTensor m a).det := by
    rw [eq_div_iff hIe, hDet]
  rw [det_nonsing_inv, Ring.inverse_eq_inv', hI', inv_div,
    Real.log_div hIe (pow_ne_zero 2 hN), Real.log_pow]
  push_cast
  ring

/-- **Darling–Dennison weight.** For `s = (det μ)^{1/4}`, `∂_k ln s = −¼ tr(I''⁻¹ a^{(k)})`. -/
theorem hasDerivAt_log_darlingDennisonWeight [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) (k : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ((effectiveInertia m a c (Q + t • Pi.single k 1))⁻¹).det / 4)
      (-(1 / 4 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *
        inertiaFirstOrder m a (fun α => c α k)).trace) 0 := by
  have hCont : ContinuousAt (fun t : ℝ => (watsonHalfInertia m a c (Q + t • Pi.single k 1)).det)
      0 := by
    simp only [watsonHalfInertia_line]
    exact (hasDerivAt_det_line _ _).continuousAt
  have hNe : ∀ᶠ t in nhds (0 : ℝ), (watsonHalfInertia m a c (Q + t • Pi.single k 1)).det ≠ 0 :=
    hCont.eventually_ne (by simpa using hN)
  have hL := ((hasDerivAt_log_det_watsonHalfInertia m a c Q k hN).const_mul (-2 : ℝ)).const_add
    (Real.log (inertiaTensor m a).det) |>.div_const 4
  refine (hL.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [hNe] with t ht
  rw [log_det_reciprocalInertia m a c hCOM hTrans hOrtho hEckart hSpan hIe _ ht]
  ring

end Coelestis.VibrationRotation
