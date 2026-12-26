import Coelestis.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# MR-16 · The astroid is the threshold of the metastable minimum

Theory: reduced Stoner–Wohlfarth energy `sin² θ/2 - h_x cos θ - h_y sin θ` with an oblique field
`h_x = a³ > 0`, `h_y = b³ > 0`. The metastable state lies in the quadrant `cos θ < 0 < sin θ`,
opposite to the easy-axis component of the field.

Results. (1) A critical point in that quadrant exists only if `a² + b² ≤ 1`. (2) A local minimum in
that quadrant exists if and only if `a² + b² < 1`. Along a ray `(h_x, h_y) = h (cos ψ, sin ψ)` the
quantity `a² + b² = h^{2/3} (cos^{2/3} ψ + sin^{2/3} ψ)` increases with `h`, so the astroid field is
the least field without a metastable minimum.

Proof idea. For (1), with `c = -cos θ`, `s = sin θ`, `r² = a² + b²`, the identity
`2a³ - 3a²(rc) + (rc)³ = (a - rc)²(2a + rc)` and its partner give `s c ≥ r³ s c`. For (2), the
torque is negative at the angle `(cos, sin) = (-a/r, b/r)` and positive at `π`, so the minimum of
the energy on the arc between them is interior; on the astroid the merged point is not a minimum.
Catalogue id: MR-16. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.MaterialsResponse

private theorem cube_amgm {a r c : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 0 ≤ c) :
    3 * a ^ 2 * (r * c) ≤ 2 * a ^ 3 + (r * c) ^ 3 := by
  have hrc : 0 ≤ r * c := mul_nonneg hr hc
  have h : 0 ≤ (a - r * c) ^ 2 * (2 * a + r * c) := by positivity
  nlinarith

/-- A critical point in the metastable quadrant forces the field inside or on the astroid. -/
theorem sw_metastable_critical_inside_astroid {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hCos : Real.cos θ < 0) (hSin : 0 < Real.sin θ)
    (hTorque : swTorque (a ^ 3) (b ^ 3) θ = 0) : a ^ 2 + b ^ 2 ≤ 1 := by
  have hUnit := Real.sin_sq_add_cos_sq θ
  unfold swTorque at hTorque
  have hr0 : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrSq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (a ^ 2 + b ^ 2) = r at *
  generalize Real.sin θ = s at *
  obtain ⟨c, hc⟩ : ∃ c, c = -Real.cos θ := ⟨_, rfl⟩
  have hcEq : Real.cos θ = -c := by linarith
  rw [hcEq] at hCos hTorque hUnit
  have hcPos : 0 < c := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (cube_amgm ha.le hr0.le hcPos.le) hSin.le
  have h₂ := mul_le_mul_of_nonneg_right (cube_amgm hb.le hr0.le hSin.le) hcPos.le
  have hBalance : a ^ 3 * s + b ^ 3 * c = s * c := by linarith
  have hUnit' : s ^ 2 + c ^ 2 = 1 := by linarith
  have hSum : 3 * (a ^ 2 + b ^ 2) * r * (s * c) ≤
      2 * (a ^ 3 * s + b ^ 3 * c) + r ^ 3 * (s ^ 2 + c ^ 2) * (s * c) := by
    calc 3 * (a ^ 2 + b ^ 2) * r * (s * c)
        = 3 * a ^ 2 * (r * c) * s + 3 * b ^ 2 * (r * s) * c := by ring
      _ ≤ (2 * a ^ 3 + (r * c) ^ 3) * s + (2 * b ^ 3 + (r * s) ^ 3) * c := add_le_add h₁ h₂
      _ = _ := by ring
  rw [← hrSq, hBalance, hUnit'] at hSum
  have hsc : 0 < s * c := mul_pos hSin hcPos
  have hCube : r ^ 3 * (s * c) ≤ 1 * (s * c) := by linarith
  have hr3 : r ^ 3 ≤ 1 := le_of_mul_le_mul_right hCube hsc
  have hr1 : r ≤ 1 := by
    by_contra h
    have h1 : 1 < r := not_le.mp h
    have h2 : 1 < r ^ 2 := by nlinarith
    nlinarith
  rw [← hrSq]
  nlinarith

private theorem exists_lt_right {f : ℝ → ℝ} {f' x y : ℝ} (hf : HasDerivAt f f' x) (hNeg : f' < 0)
    (hxy : x < y) : ∃ z ∈ Ioo x y, f z < f x := by
  have hSlope : ∀ᶠ z in 𝓝[≠] x, slope f x z < 0 := hf.tendsto_slope.eventually_lt_const hNeg
  have hRight : ∀ᶠ z in 𝓝[>] x, slope f x z < 0 :=
    hSlope.filter_mono (nhdsWithin_mono x fun z hz => ne_of_gt hz)
  obtain ⟨z, hz, hzMem⟩ := (hRight.and (Ioo_mem_nhdsGT hxy)).exists
  refine ⟨z, hzMem, ?_⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hzMem.1), zero_mul] at hz
  linarith

private theorem exists_lt_left {f : ℝ → ℝ} {f' x y : ℝ} (hf : HasDerivAt f f' y) (hPos : 0 < f')
    (hxy : x < y) : ∃ z ∈ Ioo x y, f z < f y := by
  have hSlope : ∀ᶠ z in 𝓝[≠] y, 0 < slope f y z := hf.tendsto_slope.eventually_const_lt hPos
  have hLeft : ∀ᶠ z in 𝓝[<] y, 0 < slope f y z :=
    hSlope.filter_mono (nhdsWithin_mono y fun z hz => ne_of_lt hz)
  obtain ⟨z, hz, hzMem⟩ := (hLeft.and (Ioo_mem_nhdsLT hxy)).exists
  refine ⟨z, hzMem, ?_⟩
  rw [slope_def_field] at hz
  by_contra h
  have hNum : 0 ≤ f z - f y := by linarith [not_lt.mp h]
  exact absurd hz (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hNum (by linarith [hzMem.2])))

/-- Strictly inside the astroid a metastable local minimum exists. -/
theorem sw_metastable_minimum_exists {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hInside : a ^ 2 + b ^ 2 < 1) :
    ∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧ IsLocalMin (swEnergy (a ^ 3) (b ^ 3)) θ := by
  have hr0 : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrSq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (a ^ 2 + b ^ 2) = r at *
  have hrNe : r ≠ 0 := hr0.ne'
  have hr1 : r < 1 := by nlinarith
  have har : a < r := lt_of_pow_lt_pow_left₀ 2 hr0.le (by nlinarith [pow_pos hb 2])
  have hRatio0 : 0 < a / r := div_pos ha hr0
  have hRatio1 : a / r < 1 := (div_lt_one hr0).mpr har
  have hφ0 : 0 < Real.arccos (a / r) := Real.arccos_pos.mpr hRatio1
  have hφ1 : Real.arccos (a / r) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hRatio0
  have hCosφ : Real.cos (Real.arccos (a / r)) = a / r :=
    Real.cos_arccos (by linarith) hRatio1.le
  have hSinφ : Real.sin (Real.arccos (a / r)) = b / r := by
    rw [Real.sin_arccos]
    have hEq : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by
      rw [div_pow, div_pow, hrSq]
      have hne : a ^ 2 + b ^ 2 ≠ 0 := by positivity
      field_simp <;> ring
    rw [hEq]
    exact Real.sqrt_sq (div_pos hb hr0).le
  generalize Real.arccos (a / r) = φ at *
  have hStart : swTorque (a ^ 3) (b ^ 3) (Real.pi - φ) < 0 := by
    unfold swTorque
    rw [Real.sin_pi_sub, Real.cos_pi_sub, hSinφ, hCosφ]
    have hEq : b / r * -(a / r) + a ^ 3 * (b / r) - b ^ 3 * -(a / r) =
        a * b * (r ^ 3 - 1) / r ^ 2 := by
      have h : a ^ 3 * (b / r) + b ^ 3 * (a / r) = a * b * (a ^ 2 + b ^ 2) / r := by ring
      calc b / r * -(a / r) + a ^ 3 * (b / r) - b ^ 3 * -(a / r)
          = -(a * b / r ^ 2) + (a ^ 3 * (b / r) + b ^ 3 * (a / r)) := by ring
        _ = -(a * b / r ^ 2) + a * b * r ^ 2 / r := by rw [h, ← hrSq]
        _ = _ := by field_simp <;> ring
    rw [hEq]
    have hCube : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos ha hb) (by linarith))
      (pow_pos hr0 2)
  have hEnd : 0 < swTorque (a ^ 3) (b ^ 3) Real.pi := by
    unfold swTorque
    rw [Real.sin_pi, Real.cos_pi]
    have : 0 < b ^ 3 := pow_pos hb 3
    linarith
  have hOrder : Real.pi - φ < Real.pi := by linarith
  have hCont : Continuous (swEnergy (a ^ 3) (b ^ 3)) :=
    continuous_iff_continuousAt.mpr fun x => (swEnergy_hasDerivAt _ _ x).continuousAt
  obtain ⟨θ, hθ, hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hOrder.le) hCont.continuousOn
  have hNeStart : θ ≠ Real.pi - φ := by
    intro h
    obtain ⟨z, hz, hLt⟩ := exists_lt_right (swEnergy_hasDerivAt _ _ (Real.pi - φ)) hStart hOrder
    have hLe := isMinOn_iff.mp hMin z ⟨hz.1.le, hz.2.le⟩
    rw [h] at hLe
    linarith
  have hNeEnd : θ ≠ Real.pi := by
    intro h
    obtain ⟨z, hz, hLt⟩ := exists_lt_left (swEnergy_hasDerivAt _ _ Real.pi) hEnd hOrder
    have hLe := isMinOn_iff.mp hMin z ⟨hz.1.le, hz.2.le⟩
    rw [h] at hLe
    linarith
  have hLeft : Real.pi - φ < θ := lt_of_le_of_ne hθ.1 (Ne.symm hNeStart)
  have hRight : θ < Real.pi := lt_of_le_of_ne hθ.2 hNeEnd
  exact ⟨θ, Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos]),
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hRight,
    hMin.isLocalMin (Icc_mem_nhds hLeft hRight)⟩

/-- **Switching threshold.** At an oblique field a metastable local minimum exists exactly strictly
inside the astroid. -/
theorem sw_metastable_minimum_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧ IsLocalMin (swEnergy (a ^ 3) (b ^ 3)) θ) ↔
      a ^ 2 + b ^ 2 < 1 := by
  refine ⟨?_, sw_metastable_minimum_exists ha hb⟩
  rintro ⟨θ, hCos, hSin, hMin⟩
  have hTorque : swTorque (a ^ 3) (b ^ 3) θ = 0 :=
    hMin.hasDerivAt_eq_zero (swEnergy_hasDerivAt _ _ θ)
  have hLe := sw_metastable_critical_inside_astroid ha hb hCos hSin hTorque
  refine lt_of_le_of_ne hLe fun hEq => ?_
  have hUnit := Real.sin_sq_add_cos_sq θ
  have hTorque' := hTorque
  unfold swTorque at hTorque'
  have hKey : (a + Real.cos θ) ^ 2 * (2 * a - Real.cos θ) * Real.sin θ +
      (b - Real.sin θ) ^ 2 * (2 * b + Real.sin θ) * -Real.cos θ = 0 := by
    linear_combination 2 * hTorque' + 3 * (Real.sin θ * Real.cos θ) * hEq -
      (Real.sin θ * Real.cos θ) * hUnit
  have hFirst : 0 ≤ (a + Real.cos θ) ^ 2 * (2 * a - Real.cos θ) * Real.sin θ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hSin.le
  have hSecond : 0 ≤ (b - Real.sin θ) ^ 2 * (2 * b + Real.sin θ) * -Real.cos θ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have hFirstZero : (a + Real.cos θ) ^ 2 * (2 * a - Real.cos θ) * Real.sin θ = 0 := by linarith
  have hSecondZero : (b - Real.sin θ) ^ 2 * (2 * b + Real.sin θ) * -Real.cos θ = 0 := by linarith
  have ha' : a = -Real.cos θ := by
    have h₁ : 2 * a - Real.cos θ ≠ 0 := by linarith
    rcases mul_eq_zero.mp hFirstZero with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have h₀ := (pow_eq_zero_iff two_ne_zero).mp h
        linarith
      · exact absurd h h₁
    · exact absurd h hSin.ne'
  have hb' : b = Real.sin θ := by
    have h₁ : 2 * b + Real.sin θ ≠ 0 := by linarith
    rcases mul_eq_zero.mp hSecondZero with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have h₀ := (pow_eq_zero_iff two_ne_zero).mp h
        linarith
      · exact absurd h h₁
    · linarith
  have hCubeA : a ^ 3 = -Real.cos θ ^ 3 := by rw [ha']; ring
  have hCubeB : b ^ 3 = Real.sin θ ^ 3 := by rw [hb']
  rw [hCubeA, hCubeB] at hMin
  exact sw_astroid_not_isLocalMin θ (mul_ne_zero hSin.ne' hCos.ne) hMin

end Coelestis.MaterialsResponse
