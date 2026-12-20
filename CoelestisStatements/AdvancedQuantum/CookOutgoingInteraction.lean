import Mathlib
import CoelestisStatements.AdvancedQuantum.LippmannSchwinger

/-!
# QA-15 · A concrete outgoing interaction on the line

Use cycles per unit length as in CookFreePacketSmoothing. For the free
operator −∂²/(2π)² and energy k² the outgoing kernel of (k² − H₀)⁻¹
is −iπ exp(2πik|x−y|)/k. Integrating it against an L¹ potential and
a bounded continuous state gives a continuous bounded function. The
operator bound π‖V‖₁/k permits the existing Born theorem to be used on
an entire momentum interval above a positive threshold.
-/

set_option autoImplicit false
open MeasureTheory Real
open scoped BoundedContinuousFunction
namespace Coelestis.AdvancedQuantum

noncomputable def cookOutgoing (k x y : ℝ) : ℂ :=
  (-Complex.I * (π : ℂ) / k) *
    Complex.exp (((2 * π * k * |x-y| : ℝ) : ℂ) * Complex.I)

noncomputable def cookInteraction (V : ℝ → ℝ) (k : ℝ) (u : ℝ →ᵇ ℂ) (x : ℝ) : ℂ :=
  ∫ y, cookOutgoing k x y * (V y : ℂ) * u y

theorem cook_outgoing_norm {k : ℝ} (hk : 0 < k) (x y : ℝ) :
    ‖cookOutgoing k x y‖ = π / k := by
  have amplitude : ‖(-Complex.I * (π : ℂ) / k)‖ = π / k := by
    simp [abs_of_pos Real.pi_pos, abs_of_pos hk]
  change ‖(-Complex.I * (π : ℂ) / k) *
    Complex.exp (((2 * π * k * |x - y| : ℝ) : ℂ) * Complex.I)‖ = _
  simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using amplitude

theorem cook_interaction_integrand {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) (u : ℝ →ᵇ ℂ) (x : ℝ) :
    Integrable (fun y => cookOutgoing k x y * (V y : ℂ) * u y) ∧
    ∀ y, ‖cookOutgoing k x y * (V y : ℂ) * u y‖ ≤ π / k * |V y| * ‖u‖ := by
  let f (y : ℝ) := cookOutgoing k x y * (V y : ℂ) * u y
  have bound (y : ℝ) : ‖f y‖ ≤ π / k * |V y| * ‖u‖ := calc
    _ = π / k * |V y| * ‖u y‖ := by
      simp only [f, norm_mul, cook_outgoing_norm hk, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by gcongr; exact u.norm_coe_le_norm y
  have measurable : AEStronglyMeasurable f volume := by
    apply AEStronglyMeasurable.mul _ u.continuous.aestronglyMeasurable
    apply AEStronglyMeasurable.mul _ (hv.ofReal (𝕜 := ℂ)).aestronglyMeasurable
    apply Continuous.aestronglyMeasurable
    unfold cookOutgoing
    fun_prop
  let g (y : ℝ) := ((π / k) * ‖u‖) * |V y|
  have hG : Integrable g := hv.abs.const_mul _
  refine ⟨hG.mono' measurable ?_, bound⟩
  exact Filter.Eventually.of_forall fun y => by
    calc
      ‖f y‖ ≤ π / k * |V y| * ‖u‖ := bound y
      _ = g y := by unfold g; ring

theorem cook_interaction_continuous {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) (u : ℝ →ᵇ ℂ) : Continuous (cookInteraction V k u) := by
  let f (x y : ℝ) := cookOutgoing k x y * (V y : ℂ) * u y
  have measurable (x : ℝ) := (cook_interaction_integrand hv hk u x).1.aestronglyMeasurable
  have pointwise : ∀ᵐ y : ℝ, Continuous (fun x => f x y) :=
    Filter.Eventually.of_forall fun y => by unfold f cookOutgoing; fun_prop
  have integrable : Integrable (fun y => (π/k) * |V y| * ‖u‖) :=
    (hv.abs.const_mul (π/k)).mul_const ‖u‖
  have bounded (x : ℝ) : ∀ᵐ y : ℝ, ‖f x y‖ ≤ (π/k) * |V y| * ‖u‖ :=
    Filter.Eventually.of_forall (cook_interaction_integrand hv hk u x).2
  exact continuous_of_dominated measurable bounded integrable pointwise

theorem cook_interaction_bound {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) (u : ℝ →ᵇ ℂ) (x : ℝ) :
    ‖cookInteraction V k u x‖ ≤ π / k * (∫ y, |V y|) * ‖u‖ := by
  let bound := fun y => π / k * |V y| * ‖u‖
  have hBound : Integrable bound := (hv.abs.const_mul (π/k)).mul_const ‖u‖
  calc
    _ ≤ ∫ y, ‖cookOutgoing k x y * (V y : ℂ) * u y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, bound y := integral_mono (cook_interaction_integrand hv hk u x).1.norm hBound
      (cook_interaction_integrand hv hk u x).2
    _ = _ := by rw [show bound = _ from rfl, integral_mul_const, integral_const_mul]

theorem cook_interaction_operator {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) :
    ∃ T : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ),
      (∀ u x, T u x = cookInteraction V k u x) ∧ ‖T‖ ≤ π / k * (∫ y, |V y|) := by
  let q := π / k * (∫ y, |V y|)
  have qNonneg : 0 ≤ q :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))
  let applyBounded (u : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (cookInteraction V k u)
      (cook_interaction_continuous hv hk u) (q * ‖u‖) (cook_interaction_bound hv hk u)
  have additivity (u v : ℝ →ᵇ ℂ) (x : ℝ) :
      cookInteraction V k (u + v) x = cookInteraction V k u x + cookInteraction V k v x := by
    unfold cookInteraction
    rw [← integral_add (cook_interaction_integrand hv hk u x).1
      (cook_interaction_integrand hv hk v x).1]
    exact congrArg (fun f : ℝ → ℂ => ∫ y, f y) (funext fun y => mul_add _ _ _)
  have homogeneity (z : ℂ) (u : ℝ →ᵇ ℂ) (x : ℝ) :
      cookInteraction V k (z • u) x = z * cookInteraction V k u x := by
    unfold cookInteraction
    rw [← integral_const_mul]
    congr 1
    funext y
    change _ * _ * (z * u y) = _
    ac_rfl
  let linear : (ℝ →ᵇ ℂ) →ₗ[ℂ] (ℝ →ᵇ ℂ) :=
    { toFun := applyBounded
      map_add' := fun u v => BoundedContinuousFunction.ext (additivity u v)
      map_smul' := fun z u => BoundedContinuousFunction.ext (homogeneity z u) }
  have bound (u : ℝ →ᵇ ℂ) : ‖linear u‖ ≤ q * ‖u‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg qNonneg (norm_nonneg u))).mpr
      (cook_interaction_bound hv hk u)
  let T := linear.mkContinuous q bound
  exact ⟨T, fun _ _ => rfl, T.opNorm_le_bound qNonneg bound⟩

theorem cook_outgoing_solution {V : ℝ → ℝ} (hv : Integrable V)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k)
    (hweak : π * (∫ y, |V y|) < a) (φ : ℝ →ᵇ ℂ) :
    ∃! u : ℝ →ᵇ ℂ, ∀ x, u x = φ x + cookInteraction V k u x := by
  let hk := ha.trans_le hak
  obtain ⟨T, hT, hnorm⟩ := cook_interaction_operator hv hk
  have contraction : ‖T * (1 : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ))‖ < 1 := by
    rw [mul_one]
    exact hnorm.trans_lt (by rw [div_mul_eq_mul_div, div_lt_one hk]; linarith)
  obtain ⟨u, hu, unique⟩ := lippmannSchwinger_existsUnique T 1 contraction φ
  have equivalent (v : ℝ →ᵇ ℂ) : (∀ x, v x = φ x + cookInteraction V k v x) ↔
      v = φ + T v := by
    constructor
    · intro h
      exact BoundedContinuousFunction.ext fun x => (h x).trans (congrArg (φ x + ·) (hT v x).symm)
    · intro h x
      exact (congrArg (fun v : ℝ →ᵇ ℂ => v x) h).trans (congrArg (φ x + ·) (hT v x))
  exact ⟨u, (equivalent u).mpr hu, fun v hv => unique v ((equivalent v).mp hv)⟩

theorem cook_outgoing_amplitude {V : ℝ → ℝ} (hv : Integrable V)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k)
    (hweak : π * (∫ y, |V y|) < a) (φ u : ℝ →ᵇ ℂ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) (hu : ∀ x, u x = φ x + cookInteraction V k u x) :
    ‖u‖ ≤ a / (a - π * (∫ y, |V y|)) := by
  let M := ∫ y, |V y|
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have kPositive := ha.trans_le hak
  have supBound : ‖u‖ ≤ 1 + (π * M / a) * ‖u‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    rw [hu x]
    apply (norm_add_le _ _).trans
    refine add_le_add (hφ x) ((cook_interaction_bound hv kPositive u x).trans ?_)
    rw [div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) ha hak)
      (norm_nonneg u)
  have hden : 0 < a - π * M := sub_pos.mpr hweak
  have hmul : (π * M / a) * ‖u‖ * a = π * M * ‖u‖ := by
    field_simp [ha.ne']
  apply (le_div_iff₀ hden).mpr
  have multiplied := mul_le_mul_of_nonneg_right supBound ha.le
  rw [add_mul, one_mul, hmul] at multiplied
  linarith

end Coelestis.AdvancedQuantum
