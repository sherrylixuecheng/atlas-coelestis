import Coelestis.Elasticity.KelvinDistributionalNavier
import Coelestis.Elasticity.KelvinPuncturedStressBalance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-21 · The weak gradient and Lamé stress of the Kelvin displacement

The existing Kelvin point-force displacement, expressed on Physlib's
three-dimensional Euclidean space, has weak first derivatives represented by
its classical Fréchet gradient. Consequently the actual Euclidean Lamé stress,
pulled back by the Cartesian basis isometry, is the regular representative of
the stress formed from the weak derivatives. Its distributional divergence is
the same −Fδ₀ as in the Navier displacement equation.

The weak first derivatives are obtained by replacing r with √(r²+ε²)
and integrating by parts for the smooth regularizations. Uniform estimates
by r⁻¹ for the displacement and r⁻² for its derivatives justify passing to
the limit against Schwartz tests in dimension three.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Physlib.Distribution
open scoped Space

local notation "X₃" => Space 3
local notation "D₃" => Physlib.Distribution ℝ (Space 3) ℝ

/-- The existing displacement component evaluated in the coordinates of Physlib's space. -/
noncomputable def kelvinSpaceDisplacement (μ ν : ℝ) (F : Fin 3 → ℝ)
    (i : Fin 3) (x : X₃) : ℝ :=
  kelvinDisplacement μ ν F x.val i

/-- The classical Fréchet partial in a Cartesian basis direction of Physlib's space. -/
noncomputable def kelvinSpaceDisplacementPartial (μ ν : ℝ) (F : Fin 3 → ℝ)
    (i j : Fin 3) (x : X₃) : ℝ :=
  fderiv ℝ (kelvinSpaceDisplacement μ ν F i) x (Space.basis j)

open MeasureTheory Filter
open scoped SchwartzMap Topology RealInnerProductSpace

local notation "T₃" => 𝓢(Space 3, ℝ)

private noncomputable def regularInv (s : ℝ) (x : X₃) : ℝ :=
  (Real.sqrt (‖x‖ ^ 2 + s ^ 2))⁻¹

private noncomputable def prefactor (μ ν : ℝ) : ℝ :=
  (16 * Real.pi * μ * (1 - ν))⁻¹

private noncomputable def forceProjection (F : Fin 3 → ℝ) (x : X₃) : ℝ :=
  ∑ j, x j * F j

private noncomputable def forceSum (F : Fin 3 → ℝ) : ℝ := ∑ j, |F j|

private noncomputable def regularU (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i : Fin 3)
    (x : X₃) : ℝ :=
  let w := regularInv s x
  prefactor μ ν * ((3 - 4 * ν) * F i * w + x i * forceProjection F x * w ^ 3)

private noncomputable def regularD (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i j : Fin 3)
    (x : X₃) : ℝ :=
  let w := regularInv s x
  prefactor μ ν *
    (((-(3 - 4 * ν) * F i * x j) + delta i j * forceProjection F x + x i * F j) * w ^ 3
      - 3 * x i * forceProjection F x * x j * w ^ 5)

private lemma regularU_at_zero (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    regularU μ ν F 0 i = kelvinSpaceDisplacement μ ν F i := by
  funext x
  have h : regularInv 0 x = kelvinInvRadius x.val := by
    rw [regularInv, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_sq (norm_nonneg x), kelvinInvRadius, Space.norm_eq]
  simp only [regularU, kelvinSpaceDisplacement, kelvinDisplacement, h, prefactor,
    forceProjection, div_eq_mul_inv]
  ring

private lemma regularInv_nonneg (s : ℝ) (x : X₃) : 0 ≤ regularInv s x := by
  unfold regularInv
  positivity

private lemma radius_mul_regularInv_le (s : ℝ) (x : X₃) : ‖x‖ * regularInv s x ≤ 1 := by
  have hr : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + s ^ 2) := by
    calc
      ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg s))
  unfold regularInv
  by_cases h : Real.sqrt (‖x‖ ^ 2 + s ^ 2) = 0
  · simp [h]
  · rw [← div_eq_mul_inv]
    exact (div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h))).2 hr

private lemma regularInv_le_inv_norm (s : ℝ) (x : X₃) (hx : x ≠ 0) :
    regularInv s x ≤ ‖x‖⁻¹ := by
  have h := radius_mul_regularInv_le s x
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hx), mul_comm]
  exact h


private lemma regularInv_le_inv_parameter (s : ℝ) (hs : 0 < s) (x : X₃) :
    regularInv s x ≤ s⁻¹ := by
  unfold regularInv
  have h : s ≤ Real.sqrt (‖x‖ ^ 2 + s ^ 2) := by
    calc
      s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact inv_anti₀ hs h

private lemma scaled_coordinates (s : ℝ) (x : X₃) (j : Fin 3) :
    |x j * regularInv s x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (regularInv_nonneg s x)]
  exact (mul_le_mul_of_nonneg_right (Space.abs_eval_le_norm x j)
    (regularInv_nonneg s x)).trans (radius_mul_regularInv_le s x)

private lemma scaled_projection (F : Fin 3 → ℝ) (s : ℝ) (x : X₃) :
    |forceProjection F x * regularInv s x| ≤ forceSum F := by
  rw [forceProjection, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [show x j * F j * regularInv s x = (x j * regularInv s x) * F j by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (scaled_coordinates s x j)

private noncomputable def uBound (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :=
  |prefactor μ ν| * (|(3 - 4 * ν) * F i| + forceSum F)

private noncomputable def dBound (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :=
  |prefactor μ ν| * (|(3 - 4 * ν) * F i| + forceSum F + |F j| + 3 * forceSum F)

private lemma uBound_nonneg (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    0 ≤ uBound μ ν F i := by unfold uBound forceSum; positivity

private lemma dBound_nonneg (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :
    0 ≤ dBound μ ν F i j := by unfold dBound forceSum; positivity

private lemma regularU_bound (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) (x : X₃) :
    |regularU μ ν F s i x| ≤ uBound μ ν F i * regularInv s x := by
  let w := regularInv s x
  let S := forceProjection F x * w
  let a := (3 - 4 * ν) * F i
  have h := (mul_le_mul (scaled_coordinates s x i) (scaled_projection F s x)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hterm : |x i * w * S| ≤ forceSum F := by
    rw [abs_mul]
    simpa only [S, w, one_mul] using h
  have hsum : |a + x i * w * S| ≤ |a| + forceSum F :=
    (abs_add_le _ _).trans (add_le_add le_rfl hterm)
  rw [show regularU μ ν F s i x = (prefactor μ ν * (a + x i * w * S)) * w by
    unfold regularU; dsimp [a, w, S]; ring, abs_mul, abs_mul, abs_of_nonneg (regularInv_nonneg s x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
    (regularInv_nonneg s x)

private lemma regularD_bound (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i j : Fin 3) (x : X₃) :
    |regularD μ ν F s i j x| ≤ dBound μ ν F i j * regularInv s x ^ 2 := by
  let w := regularInv s x
  let p := x i * w
  let q := x j * w
  let S := forceProjection F x * w
  let a := (3 - 4 * ν) * F i
  have hp : |p| ≤ 1 := scaled_coordinates s x i
  have hq : |q| ≤ 1 := scaled_coordinates s x j
  have hS : |S| ≤ forceSum F := scaled_projection F s x
  have hδ : |delta i j| ≤ 1 := by by_cases hij : i = j <;> simp [delta, hij]
  have h1 : |-a * q| ≤ |a| := by
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) hq
  have h2 : |delta i j * S| ≤ forceSum F := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ).trans hS
  have h3 : |p * F j| ≤ |F j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hp
  have h4 : |3 * p * S * q| ≤ 3 * forceSum F := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    calc
      _ ≤ 3 * |p| * |S| := mul_le_of_le_one_right (by positivity) hq
      _ = 3 * (|p| * |S|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hp).trans hS) (by norm_num)
  have hsum : |-a * q + delta i j * S + p * F j - 3 * p * S * q| ≤
      |a| + forceSum F + |F j| + 3 * forceSum F := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3))
      (by rwa [abs_neg]))
  rw [show regularD μ ν F s i j x =
      (prefactor μ ν * (-a * q + delta i j * S + p * F j - 3 * p * S * q)) * w ^ 2 by
        unfold regularD; dsimp [a, p, q, S, w]; ring,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) (sq_nonneg w)

private lemma regularInv_hasFDerivAt (s : ℝ) (x : X₃) (hpos : 0 < ‖x‖ ^ 2 + s ^ 2) :
    HasFDerivAt (regularInv s) ((-(regularInv s x) ^ 3) • innerSL ℝ x) x := by
  have hr := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (s ^ 2)).sqrt hpos.ne'
  have hs := (hasDerivAt_inv (Real.sqrt_pos.2 hpos).ne').comp_hasFDerivAt x hr
  apply hs.congr_fderiv
  ext z
  simp only [regularInv, smul_apply, smul_eq_mul, inv_pow]
  have hroot : Real.sqrt (‖x‖ ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp [hroot]
  ring

private lemma coordinate_eq_clm (i : Fin 3) :
    (fun x : X₃ => x i) = (Space.coordCLM i : X₃ → ℝ) := by
  funext x
  rw [Space.coordCLM_apply, Space.coord_apply]

private lemma forceProjection_isCLM (F : Fin 3 → ℝ) :
    forceProjection F = ⇑(∑ j, F j • Space.coordCLM j : X₃ →L[ℝ] ℝ) := by
  funext x
  simp only [forceProjection, sum_apply, smul_apply, smul_eq_mul, Space.coordCLM_apply, Space.coord_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma regularU_differentiableAt (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i : Fin 3)
    (x : X₃) (hpos : 0 < ‖x‖ ^ 2 + s ^ 2) : DifferentiableAt ℝ (regularU μ ν F s i) x := by
  have hw := (regularInv_hasFDerivAt s x hpos).differentiableAt
  have hc : DifferentiableAt ℝ (fun y : X₃ => y i) x := by
    rw [coordinate_eq_clm i]
    exact (Space.coordCLM i).differentiableAt
  have hd : DifferentiableAt ℝ (forceProjection F) x := by
    rw [forceProjection_isCLM]
    exact ContinuousLinearMap.differentiableAt _
  exact ((hw.const_mul _).add ((hc.mul hd).mul (hw.pow 3))).const_mul _

private lemma regularD_eq_fderiv (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i j : Fin 3)
    (x : X₃) (hpos : 0 < ‖x‖ ^ 2 + s ^ 2) :
    fderiv ℝ (regularU μ ν F s i) x (Space.basis j) = regularD μ ν F s i j x := by
  let c := Space.coordCLM (d := 3) i
  let L : X₃ →L[ℝ] ℝ := ∑ j, F j • Space.coordCLM j
  have hc : HasFDerivAt (fun y : X₃ => y i) c x := by
    rw [coordinate_eq_clm i]
    exact c.hasFDerivAt
  have hd : HasFDerivAt (forceProjection F) L x := by
    rw [forceProjection_isCLM]
    exact L.hasFDerivAt
  have hw := regularInv_hasFDerivAt s x hpos
  have h := ((hw.const_mul ((3 - 4 * ν) * F i)).add
    ((hc.mul hd).mul (hw.pow 3))).const_mul (prefactor μ ν)
  have hi : c (Space.basis j) = delta i j := by
    simp only [c, Space.coordCLM_apply, Space.coord_apply, Space.basis_apply, delta, eq_comm]
  have hj : L (Space.basis j) = F j := by
    simp only [L, sum_apply, smul_apply, smul_eq_mul, Space.coordCLM_apply, Space.coord_apply,
      Space.basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hh : fderiv ℝ (regularU μ ν F s i) x = _ := h.fderiv
  rw [hh]
  simp only [regularD, add_apply, smul_apply, smul_eq_mul, hi, hj, innerSL_apply_apply,
    Pi.mul_apply, Space.inner_basis, show 3 - 1 = 2 by decide]
  ring

private lemma regular_borel (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (i j : Fin 3) :
    Measurable (regularU μ ν F s i) ∧ Measurable (regularD μ ν F s i j) := by
  have hc (k : Fin 3) : Measurable (fun x : X₃ => x k) := by
    rw [coordinate_eq_clm k]
    exact (Space.coordCLM k).continuous.measurable
  have hL : Measurable (forceProjection F) := by
    rw [forceProjection_isCLM]
    exact ContinuousLinearMap.continuous _ |>.measurable
  have hw : Measurable (regularInv s) := by unfold regularInv; fun_prop
  constructor
  · unfold regularU
    fun_prop
  · unfold regularD
    fun_prop

private lemma space_nonzero_ae : ∀ᵐ x : X₃ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

private lemma regularU_distBounded (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) (i : Fin 3) :
    Space.IsDistBounded (regularU μ ν F s i) := by
  refine (Space.IsDistBounded.const (d := 3) (uBound μ ν F i * s⁻¹)).mono
    (regular_borel μ ν F s i 0).1.aestronglyMeasurable ?_
  intro x
  have hn : 0 ≤ uBound μ ν F i * s⁻¹ := mul_nonneg (uBound_nonneg μ ν F i) (inv_nonneg.mpr hs.le)
  simp only [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (regularU_bound μ ν F s i x).trans
    (mul_le_mul_of_nonneg_left (regularInv_le_inv_parameter s hs x) (uBound_nonneg μ ν F i))

private lemma regularD_distBounded (μ ν : ℝ) (F : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) (i j : Fin 3) :
    Space.IsDistBounded (regularD μ ν F s i j) := by
  refine (Space.IsDistBounded.const (d := 3) (dBound μ ν F i j * (s⁻¹) ^ 2)).mono
    (regular_borel μ ν F s i j).2.aestronglyMeasurable ?_
  intro x
  have hn : 0 ≤ dBound μ ν F i j * (s⁻¹) ^ 2 := mul_nonneg (dBound_nonneg μ ν F i j) (sq_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (regularD_bound μ ν F s i j x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (regularInv_nonneg s x)
      (regularInv_le_inv_parameter s hs x) 2) (dBound_nonneg μ ν F i j))

private lemma regularInv_zero (x : X₃) : regularInv 0 x = ‖x‖⁻¹ := by
  simp only [regularInv, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg x)]

private lemma kelvinU_distBounded (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    Space.IsDistBounded (kelvinSpaceDisplacement μ ν F i) := by
  rw [← regularU_at_zero]
  refine ((Space.IsDistBounded.inv (d := 3)).const_mul_fun (uBound μ ν F i)).mono
    (regular_borel μ ν F 0 i 0).1.aestronglyMeasurable ?_
  intro x
  have hn : 0 ≤ uBound μ ν F i * ‖x‖⁻¹ := mul_nonneg (uBound_nonneg μ ν F i)
    (inv_nonneg.mpr (norm_nonneg x))
  simp only [Real.norm_eq_abs, abs_of_nonneg hn]
  simpa only [regularInv_zero] using regularU_bound μ ν F 0 i x

private lemma fderivU_eq_regularD_at_zero (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3)
    (x : X₃) (hx : x ≠ 0) :
    kelvinSpaceDisplacementPartial μ ν F i j x = regularD μ ν F 0 i j x := by
  rw [kelvinSpaceDisplacementPartial, ← regularU_at_zero]
  exact regularD_eq_fderiv μ ν F 0 i j x (by positivity [norm_pos_iff.mpr hx])

private lemma invNormSq_distBounded :
    Space.IsDistBounded (fun x : X₃ => (‖x‖⁻¹) ^ (2 : ℕ)) := by
  have h := Space.IsDistBounded.pow (d := 3) (-2) (by decide)
  have heq : (fun x : X₃ => ‖x‖ ^ (-2 : ℤ)) = fun x => (‖x‖⁻¹) ^ (2 : ℕ) := by
    funext x
    exact (zpow_neg ‖x‖ (2 : ℤ)).trans (inv_pow ‖x‖ 2).symm
  rwa [heq] at h

private lemma kelvinD_distBounded (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :
    Space.IsDistBounded (kelvinSpaceDisplacementPartial μ ν F i j) := by
  let b := |kelvinSpaceDisplacementPartial μ ν F i j 0|
  have hmeas : AEStronglyMeasurable (regularD μ ν F 0 i j) (volume : Measure X₃) :=
    (regular_borel μ ν F 0 i j).2.aestronglyMeasurable
  refine ((invNormSq_distBounded.const_mul_fun (dBound μ ν F i j)).fun_add
    (Space.IsDistBounded.const b)).mono (hmeas.congr ?_) ?_
  · filter_upwards [space_nonzero_ae] with x hx using (fderivU_eq_regularD_at_zero μ ν F i j x hx).symm
  · intro x
    have hb : 0 ≤ b := abs_nonneg _
    have hn : 0 ≤ dBound μ ν F i j * (‖x‖⁻¹) ^ 2 + b :=
      add_nonneg (mul_nonneg (dBound_nonneg μ ν F i j) (sq_nonneg _)) hb
    simp only [Real.norm_eq_abs, abs_of_nonneg hn]
    by_cases hx : x = 0
    · subst x
      simp [b]
    · rw [fderivU_eq_regularD_at_zero μ ν F i j x hx]
      exact ((regularD_bound μ ν F 0 i j x).trans_eq (by rw [regularInv_zero])).trans
        (le_add_of_nonneg_right hb)

private lemma regularInv_limit (x : X₃) (hx : x ≠ 0) :
    Tendsto (fun s => regularInv s x) (𝓝[>] 0) (𝓝 (regularInv 0 x)) := by
  have hc : Continuous (fun s : ℝ => Real.sqrt (‖x‖ ^ 2 + s ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have h : Tendsto (fun s : ℝ => Real.sqrt (‖x‖ ^ 2 + s ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (‖x‖ ^ 2 + (0 : ℝ) ^ 2))) :=
    (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact h.inv₀ (by simpa [Real.sqrt_sq, norm_nonneg] using norm_ne_zero_iff.mpr hx)

private lemma regularU_limit (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) (x : X₃) (hx : x ≠ 0) :
    Tendsto (fun s => regularU μ ν F s i x) (𝓝[>] 0) (𝓝 (kelvinSpaceDisplacement μ ν F i x)) := by
  rw [← regularU_at_zero]
  let g (w : ℝ) := prefactor μ ν * ((3 - 4 * ν) * F i * w + x i * forceProjection F x * w ^ 3)
  have hg : Continuous g := by unfold g; fun_prop
  exact hg.continuousAt.tendsto.comp (regularInv_limit x hx)

private lemma regularD_limit (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) (x : X₃) (hx : x ≠ 0) :
    Tendsto (fun s => regularD μ ν F s i j x) (𝓝[>] 0)
      (𝓝 (kelvinSpaceDisplacementPartial μ ν F i j x)) := by
  rw [fderivU_eq_regularD_at_zero μ ν F i j x hx]
  let g (w : ℝ) := prefactor μ ν *
    (((-(3 - 4 * ν) * F i * x j) + delta i j * forceProjection F x + x i * F j) * w ^ 3
      - 3 * x i * forceProjection F x * x j * w ^ 5)
  have hg : Continuous g := by unfold g; fun_prop
  exact hg.continuousAt.tendsto.comp (regularInv_limit x hx)

private lemma testPair_limit (η : T₃) (f : ℝ → X₃ → ℝ) (g b : X₃ → ℝ)
    (hb : Space.IsDistBounded b)
    (hf : ∀ s > 0, AEStronglyMeasurable (f s))
    (hdom : ∀ s > 0, ∀ x ≠ 0, |f s x| ≤ b x)
    (hlim : ∀ x ≠ 0, Tendsto (fun s => f s x) (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun s => ∫ x, η x * f s x) (𝓝[>] 0) (𝓝 (∫ x, η x * g x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖η x * b x‖)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact η.continuous.aestronglyMeasurable.mul (hf s hs)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [space_nonzero_ae] with x hx
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hdom s hs x hx).trans (le_abs_self _)) (abs_nonneg _)
  · exact (hb.integrable_space_mul η).norm
  · filter_upwards [space_nonzero_ae] with x hx
    exact tendsto_const_nhds.mul (hlim x hx)

/-- All weak Cartesian derivatives of the actual Kelvin displacement are represented
by their classical Fréchet derivative functions. -/
theorem kelvin_weak_first_derivative (μ ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) :
    ∃ hU : ∀ i, Space.IsDistBounded (kelvinSpaceDisplacement μ ν F i),
      ∃ hG : ∀ i j, Space.IsDistBounded (kelvinSpaceDisplacementPartial μ ν F i j),
        ∀ i j : Fin 3,
          Space.distDeriv j (Space.distOfFunction _ (hU i)) =
            Space.distOfFunction _ (hG i j) := by
  refine ⟨kelvinU_distBounded μ ν F, kelvinD_distBounded μ ν F, ?_⟩
  intro i j
  ext η
  let ζ := SchwartzMap.evalCLM ℝ X₃ ℝ (Space.basis j) (SchwartzMap.fderivCLM ℝ X₃ ℝ η)
  let A (s : ℝ) := ∫ x, ζ x * regularU μ ν F s i x
  let B (s : ℝ) := ∫ x, η x * regularD μ ν F s i j x
  have hA : Tendsto A (𝓝[>] 0) (𝓝 (∫ x, ζ x * kelvinSpaceDisplacement μ ν F i x)) :=
    testPair_limit ζ _ _ _ ((Space.IsDistBounded.inv (d := 3)).const_mul_fun (uBound μ ν F i))
      (fun s _ => (regular_borel μ ν F s i j).1.aestronglyMeasurable)
      (fun s _ x hx => (regularU_bound μ ν F s i x).trans
        (mul_le_mul_of_nonneg_left (regularInv_le_inv_norm s x hx) (uBound_nonneg μ ν F i)))
      (regularU_limit μ ν F i)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (∫ x, η x * kelvinSpaceDisplacementPartial μ ν F i j x)) :=
    testPair_limit η _ _ _ (invNormSq_distBounded.const_mul_fun (dBound μ ν F i j))
      (fun s _ => (regular_borel μ ν F s i j).2.aestronglyMeasurable)
      (fun s _ x hx => (regularD_bound μ ν F s i j x).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (regularInv_nonneg s x) (regularInv_le_inv_norm s x hx) 2)
          (dBound_nonneg μ ν F i j))) (regularD_limit μ ν F i j)
  have hpair : (fun s => -A s) =ᶠ[𝓝[>] 0] B := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hpos (x : X₃) : 0 < ‖x‖ ^ 2 + s ^ 2 := by positivity
    have hd : Space.deriv j (regularU μ ν F s i) = regularD μ ν F s i j := by
      funext x
      exact regularD_eq_fderiv μ ν F s i j x (hpos x)
    have hD : Space.IsDistBounded (Space.deriv j (regularU μ ν F s i)) := by
      rw [hd]
      exact regularD_distBounded μ ν F s hs i j
    have h := congrArg (fun u : D₃ => u η)
      (Space.distDeriv_distOfFunction j (regularU μ ν F s i)
        (regularU_distBounded μ ν F s hs i) hD (fun x => regularU_differentiableAt μ ν F s i x (hpos x)))
    change Space.distDeriv j (Space.distOfFunction _ _) η = Space.distOfFunction _ hD η at h
    rw [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply,
      Space.distOfFunction_apply, Space.distOfFunction_apply, hd] at h
    exact h
  have h := tendsto_nhds_unique (hA.neg.congr' hpair) hB
  rw [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply, Space.distOfFunction_apply,
    Space.distOfFunction_apply]
  exact h

private lemma space_partial_eq_euclidean (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) (x : X₃) :
    kelvinSpaceDisplacementPartial μ ν F i j x =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        kelvinDisplacement μ ν F (fun k => y k) i) (Space.basis.repr x)
          (EuclideanSpace.single j 1) := by
  let e := (Space.basis (d := 3)).repr.toContinuousLinearEquiv
  have hb : e (Space.basis j) = EuclideanSpace.single j 1 := by
    ext k
    simp only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv, Space.basis_repr_apply,
      Space.basis_apply, PiLp.single_apply, eq_comm]
  have hf : (fun y : EuclideanSpace ℝ (Fin 3) =>
      kelvinDisplacement μ ν F (fun k => y k) i) ∘ e = kelvinSpaceDisplacement μ ν F i := by
    funext y
    simp only [Function.comp_apply, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Space.basis_repr_apply, kelvinSpaceDisplacement]
  rw [kelvinSpaceDisplacementPartial, ← hf, e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  rw [show (e : X₃ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Space.basis j) =
      EuclideanSpace.single j 1 from hb]
  rfl

private lemma stress_pullback (μ lam ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) (x : X₃) :
    kelvinFrechetStress μ lam ν F (Space.basis.repr x) i j =
      (lam * delta i j) * (∑ k, kelvinSpaceDisplacementPartial μ ν F k k x) +
        μ * (kelvinSpaceDisplacementPartial μ ν F i j x +
          kelvinSpaceDisplacementPartial μ ν F j i x) := by
  simp only [kelvinFrechetStress, ← space_partial_eq_euclidean]

private lemma regular_add (f g : X₃ → ℝ) (hf : Space.IsDistBounded f) (hg : Space.IsDistBounded g) :
    Space.distOfFunction (fun x => f x + g x) (hf.fun_add hg) =
      Space.distOfFunction f hf + Space.distOfFunction g hg := by
  ext η
  simp only [Space.distOfFunction_apply, smul_eq_mul, add_apply, mul_add]
  exact integral_add (hf.integrable_space_mul η) (hg.integrable_space_mul η)

private lemma regular_sum (f : Fin 3 → X₃ → ℝ) (hf : ∀ i, Space.IsDistBounded (f i)) :
    Space.distOfFunction (fun x => ∑ k, f k x) (Space.IsDistBounded.sum_fun fun k _ => hf k) =
      ∑ k, Space.distOfFunction (f k) (hf k) := by
  ext η
  simp only [Space.distOfFunction_apply, smul_eq_mul, sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun k _ => (hf k).integrable_space_mul η

private lemma laplacian_sum_distDeriv (u : D₃) :
    Δᵈ u = ∑ j : Fin 3, Space.distDeriv j (Space.distDeriv j u) := by
  ext η
  simp only [Space.distLaplacian, LinearMap.comp_apply, Space.distDiv_apply_eq_sum_distDeriv, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply, Space.distGrad_apply,
    PiLp.neg_apply, neg_neg]

/-- The Euclidean Fréchet stress represents the weak Lamé stress after pullback,
and its divergence agrees with the Navier displacement point source. -/
theorem kelvin_weak_stress_identification (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) :
    ∃ hU : ∀ i, Space.IsDistBounded (kelvinSpaceDisplacement μ ν F i),
      ∃ hS : ∀ i j, Space.IsDistBounded
          (fun x : X₃ => kelvinFrechetStress μ lam ν F (Space.basis.repr x) i j),
        (∀ i j : Fin 3,
          Space.distOfFunction _ (hS i j) =
            (lam * delta i j) • (∑ k : Fin 3, Space.distDeriv k (Space.distOfFunction _ (hU k))) +
              μ • (Space.distDeriv j (Space.distOfFunction _ (hU i)) +
                Space.distDeriv i (Space.distOfFunction _ (hU j)))) ∧
        (∀ i : Fin 3, (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hS i j))) =
          (-F i) • diracDelta ℝ (0 : X₃)) := by
  obtain ⟨hU, hG, hWeak⟩ := kelvin_weak_first_derivative μ ν F hμ hν
  let U (k : Fin 3) := Space.distOfFunction _ (hU k)
  let G (k l : Fin 3) := kelvinSpaceDisplacementPartial μ ν F k l
  let σ (i j : Fin 3) (x : X₃) := kelvinFrechetStress μ lam ν F (Space.basis.repr x) i j
  have htrace : Space.IsDistBounded (fun x => ∑ k, G k k x) :=
    Space.IsDistBounded.sum_fun fun k _ => hG k k
  have hS (i j : Fin 3) : Space.IsDistBounded (σ i j) := by
    simp only [σ, stress_pullback]
    exact (htrace.const_mul_fun (lam * delta i j)).fun_add
      (((hG i j).fun_add (hG j i)).const_mul_fun μ)
  let divU := ∑ j : Fin 3, Space.distDeriv j (U j)
  have hStress (i j : Fin 3) : Space.distOfFunction _ (hS i j) =
      (lam * delta i j) • divU +
        μ • (Space.distDeriv j (U i) + Space.distDeriv i (U j)) := by
    have hFormula : Space.distOfFunction _ (hS i j) =
        Space.distOfFunction (fun x => (lam * delta i j) * (∑ k, G k k x) +
          μ * (G i j x + G j i x))
          ((htrace.const_mul_fun _).fun_add (((hG i j).fun_add (hG j i)).const_mul_fun μ)) := by
      ext η
      simp only [Space.distOfFunction_apply, σ, G, stress_pullback]
    rw [hFormula,
      regular_add _ _ (htrace.const_mul_fun _) (((hG i j).fun_add (hG j i)).const_mul_fun _),
      Space.distOfFunction_mul_fun _ htrace, Space.distOfFunction_mul_fun _ ((hG i j).fun_add (hG j i)),
      regular_sum _ (fun k => hG k k), regular_add _ _ (hG i j) (hG j i)]
    have hWeak' (k l : Fin 3) : Space.distDeriv l (U k) = Space.distOfFunction (G k l) (hG k l) :=
      hWeak k l
    simp_rw [divU, hWeak', G]
  refine ⟨hU, hS, hStress, ?_⟩
  intro i
  obtain ⟨hNavBound, hNav⟩ := kelvin_distributional_navier μ lam ν F hμ hν hLam
  have hNav' : μ • Δᵈ (U i) + (lam + μ) • Space.distDeriv i divU =
      (-F i) • diracDelta ℝ (0 : X₃) := hNav i
  have hdelta : (∑ j, (lam * delta i j) • Space.distDeriv j divU) =
      lam • Space.distDeriv i divU := by
    simp only [← smul_smul, ← Finset.smul_sum, delta, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hmixed : (∑ j, Space.distDeriv j (Space.distDeriv i (U j))) =
      Space.distDeriv i divU := by
    simp only [divU, map_sum]
    exact Finset.sum_congr rfl fun j _ => Space.distDeriv_commute i j (U j)
  change (∑ j, Space.distDeriv j (Space.distOfFunction (σ i j) (hS i j))) =
    (-F i) • diracDelta ℝ (0 : X₃)
  simp only [hStress, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    hdelta, ← laplacian_sum_distDeriv, hmixed]
  rw [← hNav', add_smul]
  rw [smul_add]
  exact add_left_comm _ _ _

end Coelestis.Elasticity
