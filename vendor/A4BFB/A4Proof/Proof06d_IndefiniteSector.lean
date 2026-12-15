import A4Proof.Core
import A4Proof.MainGoal
import A4Proof.Proof01_Foundation
import A4Proof.Proof06a_UReduction
import A4Proof.Proof06b_S4Base
import A4Proof.Proof06c_SphericalCotangent

/-!
# Nonnegativity in the indefinite sector

The canonical reduction, the zero-angle bound and angular monotonicity give `sectorGoal_U`.
-/

namespace A4Proof

/-! ## 1. Parameter and Objective Alignment (`Proof06a` ↔ `Proof06c`) -/

/-- Exact match between `P06c.K_val t δ` and `sigmaMin t δ + t` on `δ ∈ [0, π/6)`
and `t < 4 cos²(δ + π/6)`. -/
theorem K_val_eq_sigmaMin_add {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6)
    (ht_ub : t < 4 * (Real.cos (alphaOf δ)) ^ 2) :
    P06c.K_val t δ = sigmaMin t δ + t := by
  unfold P06c.K_val sigmaMin
  have htStar_eq : P06c.tStarC δ = tStar δ := rfl
  rw [htStar_eq]
  split_ifs with h
  · have hsin : Real.sin (P06c.betaC δ) ≠ 0 :=
      (sin_pi_div_six_sub_pos hδ0 hδ1).ne'
    rw [P06c.K_C_eq_sigmaC_add t δ hsin]
    rfl
  · have hden : 4 * (Real.cos (P06c.alphaC δ)) ^ 2 - t ≠ 0 := by
      change 4 * (Real.cos (alphaOf δ)) ^ 2 - t ≠ 0
      linarith
    rw [P06c.K_T2_eq_sigmaT2_add t δ hden]
    rfl

/-- Exact identification between the master-family energy `Fmin_val` at `D^{1/2} Z D^{1/2}`
and the `P06c` elliptope objective `ellJ` with weights `(3 n₂ n₃, 3 n₃ n₁, 3 n₁ n₂)`. -/
theorem Fmin_eq_ellJ {t δ n1 n2 n3 : ℝ}
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hn3 : 0 ≤ n3)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6)
    (ht_ub : t < 4 * (Real.cos (alphaOf δ)) ^ 2)
    (Z : P06c.EllPoint) :
    Fmin_val t δ (zI_raw n1 n2 n3)
      (P_rot δ
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2)
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1))
      (Q_rot δ
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2)
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1)) =
    1 + lambda3 t * zI_raw n1 n2 n3 +
      P06c.ellJ (3 * n2 * n3) (3 * n3 * n1) (3 * n1 * n2) t δ Z := by
  have hp : ∀ s r φ : ℝ,
      p_rot δ (s * r * Real.cos φ) (s * r * Real.sin φ) = s * r * Real.cos (φ + δ) := by
    intro s r φ; unfold p_rot; rw [Real.cos_add]; ring
  have hq : ∀ s r φ : ℝ,
      q_rot δ (s * r * Real.cos φ) (s * r * Real.sin φ) = s * r * Real.sin (φ + δ) := by
    intro s r φ; unfold q_rot; rw [Real.sin_add]; ring
  have hsq12 : (Real.sqrt (n1 * n2)) ^ 2 = n1 * n2 := Real.sq_sqrt (mul_nonneg hn1 hn2)
  have hsq23 : (Real.sqrt (n2 * n3)) ^ 2 = n2 * n3 := Real.sq_sqrt (mul_nonneg hn2 hn3)
  have hsq31 : (Real.sqrt (n3 * n1)) ^ 2 = n3 * n1 := Real.sq_sqrt (mul_nonneg hn3 hn1)
  have hP : P_rot δ
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2)
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1) =
      3 * n1 * n2 * Z.1.2.2 ^ 2 * Real.cos (Z.2.2.2 + δ) ^ 2 +
      3 * n2 * n3 * Z.1.1 ^ 2 * Real.cos (Z.2.1 + δ) ^ 2 +
      3 * n3 * n1 * Z.1.2.1 ^ 2 * Real.cos (Z.2.2.1 + δ) ^ 2 := by
    unfold P_rot; rw [hp, hp, hp]
    calc 3 * ((Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos (Z.2.2.2 + δ)) ^ 2 +
              (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos (Z.2.1 + δ)) ^ 2 +
              (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos (Z.2.2.1 + δ)) ^ 2)
        = 3 * ((Real.sqrt (n1 * n2)) ^ 2 * Z.1.2.2 ^ 2 * Real.cos (Z.2.2.2 + δ) ^ 2 +
               (Real.sqrt (n2 * n3)) ^ 2 * Z.1.1 ^ 2 * Real.cos (Z.2.1 + δ) ^ 2 +
               (Real.sqrt (n3 * n1)) ^ 2 * Z.1.2.1 ^ 2 * Real.cos (Z.2.2.1 + δ) ^ 2) := by ring
      _ = _ := by rw [hsq12, hsq23, hsq31]; ring
  have hQ : Q_rot δ
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2)
        (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1)
        (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1)
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1) =
      3 * n1 * n2 * Z.1.2.2 ^ 2 * Real.sin (Z.2.2.2 + δ) ^ 2 +
      3 * n2 * n3 * Z.1.1 ^ 2 * Real.sin (Z.2.1 + δ) ^ 2 +
      3 * n3 * n1 * Z.1.2.1 ^ 2 * Real.sin (Z.2.2.1 + δ) ^ 2 := by
    unfold Q_rot; rw [hq, hq, hq]
    calc 3 * ((Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin (Z.2.2.2 + δ)) ^ 2 +
              (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin (Z.2.1 + δ)) ^ 2 +
              (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin (Z.2.2.1 + δ)) ^ 2)
        = 3 * ((Real.sqrt (n1 * n2)) ^ 2 * Z.1.2.2 ^ 2 * Real.sin (Z.2.2.2 + δ) ^ 2 +
               (Real.sqrt (n2 * n3)) ^ 2 * Z.1.1 ^ 2 * Real.sin (Z.2.1 + δ) ^ 2 +
               (Real.sqrt (n3 * n1)) ^ 2 * Z.1.2.1 ^ 2 * Real.sin (Z.2.2.1 + δ) ^ 2) := by ring
      _ = _ := by rw [hsq12, hsq23, hsq31]; ring
  have hs1 : Real.sin (Z.2.1 + δ) ^ 2 = 1 - Real.cos (Z.2.1 + δ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Z.2.1 + δ)]
  have hs2 : Real.sin (Z.2.2.1 + δ) ^ 2 = 1 - Real.cos (Z.2.2.1 + δ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Z.2.2.1 + δ)]
  have hs3 : Real.sin (Z.2.2.2 + δ) ^ 2 = 1 - Real.cos (Z.2.2.2 + δ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Z.2.2.2 + δ)]
  have hK := K_val_eq_sigmaMin_add hδ0 hδ1 ht_ub
  unfold Fmin_val P06c.ellJ
  rw [hP, hQ, hs1, hs2, hs3, hK]
  ring

/-! ## 2. Polar Extraction into the Compact Elliptope `P06c.ellK` -/

private theorem exists_polar_Icc (x y : ℝ) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos φ ∧
      y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin φ := by
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_, ?_⟩
    · rw [hx0, ← hr0]; ring
    · rw [hy0, ← hr0]; ring
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    set c := x / r
    have hc_sq : c ^ 2 + (y / r) ^ 2 = 1 := by
      dsimp only [c]; field_simp [hr_ne]; linarith
    have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg (y / r)]
    have hc_le : c ≤ 1 := by nlinarith [sq_nonneg (y / r)]
    set θ := Real.arccos c
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
    have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
    have hcosθ : Real.cos θ = x / r := Real.cos_arccos hc_ge hc_le
    have hsinθ_sq : 1 - c ^ 2 = (y / r) ^ 2 := by linarith
    have hsinθ : Real.sin θ = |y / r| := by
      dsimp only [θ]
      rw [Real.sin_arccos, hsinθ_sq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 y with hy_nn | hy_neg
    · refine ⟨θ, ⟨hθ0, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [hcosθ]; field_simp [hr_ne]
      · rw [hsinθ, abs_of_nonneg (div_nonneg hy_nn hr_nn)]; field_simp [hr_ne]
    · refine ⟨2 * Real.pi - θ, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
      · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hcosθ]
        field_simp [hr_ne]; ring
      · rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, hsinθ,
            abs_of_neg (div_neg_of_neg_of_pos hy_neg hr_pos)]
        field_simp [hr_ne]; ring

private theorem det3_elliptope_eq {n1 n2 n3 : ℝ}
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hn3 : 0 ≤ n3) (Z : P06c.EllPoint) :
    det3 n1 n2 n3
      (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2)
      (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2)
      (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1)
      (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1)
      (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1)
      (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1) =
    n1 * n2 * n3 * P06c.ellDet Z := by
  have hsq12 : (Real.sqrt (n1 * n2)) ^ 2 = n1 * n2 := Real.sq_sqrt (mul_nonneg hn1 hn2)
  have hsq23 : (Real.sqrt (n2 * n3)) ^ 2 = n2 * n3 := Real.sq_sqrt (mul_nonneg hn2 hn3)
  have hsq31 : (Real.sqrt (n3 * n1)) ^ 2 = n3 * n1 := Real.sq_sqrt (mul_nonneg hn3 hn1)
  have hprod : Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1) = n1 * n2 * n3 := by
    have hnn1 : 0 ≤ n1 * n2 * n3 := mul_nonneg (mul_nonneg hn1 hn2) hn3
    have hnn2 : 0 ≤ Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1) := by positivity
    have hsq : (Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1)) ^ 2 =
        (n1 * n2 * n3) ^ 2 := by
      calc _ = (Real.sqrt (n1 * n2)) ^ 2 * (Real.sqrt (n2 * n3)) ^ 2 * (Real.sqrt (n3 * n1)) ^ 2 := by
            ring
        _ = (n1 * n2) * (n2 * n3) * (n3 * n1) := by rw [hsq12, hsq23, hsq31]
        _ = (n1 * n2 * n3) ^ 2 := by ring
    nlinarith
  have hcos_sum : Real.cos (Z.2.1 + Z.2.2.1 + Z.2.2.2) =
      (Real.cos Z.2.2.2 * Real.cos Z.2.1 - Real.sin Z.2.2.2 * Real.sin Z.2.1) * Real.cos Z.2.2.1 -
      (Real.cos Z.2.2.2 * Real.sin Z.2.1 + Real.sin Z.2.2.2 * Real.cos Z.2.1) * Real.sin Z.2.2.1 := by
    have h1 : Z.2.1 + Z.2.2.1 + Z.2.2.2 = (Z.2.2.2 + Z.2.1) + Z.2.2.1 := by ring
    rw [h1, Real.cos_add, Real.cos_add, Real.sin_add]; ring
  have hnorm : ∀ (a r φ : ℝ), 0 ≤ a →
      (Real.sqrt a * r * Real.cos φ) ^ 2 + (Real.sqrt a * r * Real.sin φ) ^ 2 = a * r ^ 2 := by
    intro a r φ ha
    calc _ = (Real.sqrt a) ^ 2 * r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = a * r ^ 2 := by rw [Real.sq_sqrt ha, Real.sin_sq_add_cos_sq, mul_one]
  unfold det3 P06c.ellDet
  rw [hcos_sum, hnorm _ _ _ (mul_nonneg hn2 hn3), hnorm _ _ _ (mul_nonneg hn3 hn1),
      hnorm _ _ _ (mul_nonneg hn1 hn2)]
  have hcross :
      ((Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2 * (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1) -
        Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2 * (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1)) *
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1) -
       (Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2 * (Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1) +
        Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2 * (Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1)) *
        (Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1)) =
      (Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1)) * (Z.1.1 * Z.1.2.1 * Z.1.2.2) *
        ((Real.cos Z.2.2.2 * Real.cos Z.2.1 - Real.sin Z.2.2.2 * Real.sin Z.2.1) * Real.cos Z.2.2.1 -
         (Real.cos Z.2.2.2 * Real.sin Z.2.1 + Real.sin Z.2.2.2 * Real.cos Z.2.1) * Real.sin Z.2.2.1) := by
    ring
  rw [hcross, hprod]
  ring

private theorem exists_ellK_of_isPSD3_pos {n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hn3 : 0 < n3)
    (hpsd : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) :
    ∃ Z ∈ P06c.ellK,
      u12 = Real.sqrt (n1 * n2) * Z.1.2.2 * Real.cos Z.2.2.2 ∧
      v12 = Real.sqrt (n1 * n2) * Z.1.2.2 * Real.sin Z.2.2.2 ∧
      u23 = Real.sqrt (n2 * n3) * Z.1.1 * Real.cos Z.2.1 ∧
      v23 = Real.sqrt (n2 * n3) * Z.1.1 * Real.sin Z.2.1 ∧
      u31 = Real.sqrt (n3 * n1) * Z.1.2.1 * Real.cos Z.2.2.1 ∧
      v31 = Real.sqrt (n3 * n1) * Z.1.2.1 * Real.sin Z.2.2.1 := by
  set s12 := Real.sqrt (n1 * n2)
  set s23 := Real.sqrt (n2 * n3)
  set s31 := Real.sqrt (n3 * n1)
  have hs12_pos : 0 < s12 := Real.sqrt_pos.mpr (mul_pos hn1 hn2)
  have hs23_pos : 0 < s23 := Real.sqrt_pos.mpr (mul_pos hn2 hn3)
  have hs31_pos : 0 < s31 := Real.sqrt_pos.mpr (mul_pos hn3 hn1)
  have hs12_sq : s12 ^ 2 = n1 * n2 := Real.sq_sqrt (mul_pos hn1 hn2).le
  have hs23_sq : s23 ^ 2 = n2 * n3 := Real.sq_sqrt (mul_pos hn2 hn3).le
  have hs31_sq : s31 ^ 2 = n3 * n1 := Real.sq_sqrt (mul_pos hn3 hn1).le
  obtain ⟨φ1, hφ1, hx1, hy1⟩ := exists_polar_Icc (u23 / s23) (v23 / s23)
  obtain ⟨φ2, hφ2, hx2, hy2⟩ := exists_polar_Icc (u31 / s31) (v31 / s31)
  obtain ⟨φ3, hφ3, hx3, hy3⟩ := exists_polar_Icc (u12 / s12) (v12 / s12)
  set r1 := Real.sqrt ((u23 / s23) ^ 2 + (v23 / s23) ^ 2)
  set r2 := Real.sqrt ((u31 / s31) ^ 2 + (v31 / s31) ^ 2)
  set r3 := Real.sqrt ((u12 / s12) ^ 2 + (v12 / s12) ^ 2)
  have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr2_nn : 0 ≤ r2 := Real.sqrt_nonneg _
  have hr3_nn : 0 ≤ r3 := Real.sqrt_nonneg _
  have hr1_le : r1 ≤ 1 := by
    have hsq : r1 ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by positivity)]
      have : (u23 / s23) ^ 2 + (v23 / s23) ^ 2 = (u23 ^ 2 + v23 ^ 2) / (n2 * n3) := by
        rw [div_pow, div_pow, ← add_div, hs23_sq]
      rw [this, div_le_one (mul_pos hn2 hn3)]
      exact hpsd.h23
    nlinarith
  have hr2_le : r2 ≤ 1 := by
    have hsq : r2 ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by positivity)]
      have : (u31 / s31) ^ 2 + (v31 / s31) ^ 2 = (u31 ^ 2 + v31 ^ 2) / (n3 * n1) := by
        rw [div_pow, div_pow, ← add_div, hs31_sq]
      rw [this, div_le_one (mul_pos hn3 hn1)]
      exact hpsd.h31
    nlinarith
  have hr3_le : r3 ≤ 1 := by
    have hsq : r3 ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by positivity)]
      have : (u12 / s12) ^ 2 + (v12 / s12) ^ 2 = (u12 ^ 2 + v12 ^ 2) / (n1 * n2) := by
        rw [div_pow, div_pow, ← add_div, hs12_sq]
      rw [this, div_le_one (mul_pos hn1 hn2)]
      exact hpsd.h12
    nlinarith
  have hu23 : u23 = s23 * r1 * Real.cos φ1 := by
    have := congrArg (fun a => s23 * a) hx1
    rw [mul_div_cancel₀ _ hs23_pos.ne'] at this
    linarith
  have hv23 : v23 = s23 * r1 * Real.sin φ1 := by
    have := congrArg (fun a => s23 * a) hy1
    rw [mul_div_cancel₀ _ hs23_pos.ne'] at this
    linarith
  have hu31 : u31 = s31 * r2 * Real.cos φ2 := by
    have := congrArg (fun a => s31 * a) hx2
    rw [mul_div_cancel₀ _ hs31_pos.ne'] at this
    linarith
  have hv31 : v31 = s31 * r2 * Real.sin φ2 := by
    have := congrArg (fun a => s31 * a) hy2
    rw [mul_div_cancel₀ _ hs31_pos.ne'] at this
    linarith
  have hu12 : u12 = s12 * r3 * Real.cos φ3 := by
    have := congrArg (fun a => s12 * a) hx3
    rw [mul_div_cancel₀ _ hs12_pos.ne'] at this
    linarith
  have hv12 : v12 = s12 * r3 * Real.sin φ3 := by
    have := congrArg (fun a => s12 * a) hy3
    rw [mul_div_cancel₀ _ hs12_pos.ne'] at this
    linarith
  let Z : P06c.EllPoint := ((r1, r2, r3), (φ1, φ2, φ3))
  have hdetZ : 0 ≤ P06c.ellDet Z := by
    have hdet_eq := det3_elliptope_eq hn1.le hn2.le hn3.le Z
    have hdet_nn : 0 ≤ det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 := hpsd.hdet
    rw [hu12, hv12, hu23, hv23, hu31, hv31] at hdet_nn
    have hprod_pos : 0 < n1 * n2 * n3 := mul_pos (mul_pos hn1 hn2) hn3
    nlinarith
  refine ⟨Z, ⟨⟨⟨⟨hr1_nn, hr1_le⟩, ⟨⟨hr2_nn, hr2_le⟩, ⟨hr3_nn, hr3_le⟩⟩⟩,
    ⟨hφ1, ⟨hφ2, hφ3⟩⟩⟩, hdetZ⟩, hu12, hv12, hu23, hv23, hu31, hv31⟩

/-! ## 3. Full Rank-≤3 Master-Family Nonnegativity (`P06-L7`) and `sectorGoal_U` -/

/-- Full rank-≤3 master-family nonnegativity (`P06-L7`): for every `δ ∈ [0, π/6)`,
`t ∈ (1, 4 cos²(δ + π/6))`, and every `3 × 3` Hermitian PSD matrix of unit trace
(covering rank 1, 2, and 3), `Fmin_val t δ z_I P_δ Q_δ ≥ 0`. -/
theorem P06_master_Fmin_nonneg {t δ n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaOf δ)) ^ 2)
    (hpsd : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    0 ≤ Fmin_val t δ (zI_raw n1 n2 n3)
      (P_rot δ u12 v12 u23 v23 u31 v31) (Q_rot δ u12 v12 u23 v23 u31 v31) := by
  rcases eq_or_lt_of_le hpsd.hn1 with h1 | hn1
  · exact P06_L3_degenerate_Fmin hδ0 hδ1 ht1 ht_ub hpsd htr (Or.inl h1.symm)
  rcases eq_or_lt_of_le hpsd.hn2 with h2 | hn2
  · exact P06_L3_degenerate_Fmin hδ0 hδ1 ht1 ht_ub hpsd htr (Or.inr (Or.inl h2.symm))
  rcases eq_or_lt_of_le hpsd.hn3 with h3 | hn3
  · exact P06_L3_degenerate_Fmin hδ0 hδ1 ht1 ht_ub hpsd htr (Or.inr (Or.inr h3.symm))
  obtain ⟨Z, hZ, hu12, hv12, hu23, hv23, hu31, hv31⟩ :=
    exists_ellK_of_isPSD3_pos hn1 hn2 hn3 hpsd
  have hw1 : 0 < 3 * n2 * n3 := by positivity
  have hw2 : 0 < 3 * n3 * n1 := by positivity
  have hw3 : 0 < 3 * n1 * n2 := by positivity
  have ht_ubC : t < 4 * (Real.cos (P06c.alphaC δ)) ^ 2 := ht_ub
  obtain ⟨Z0, hZ0, hJ_le⟩ :=
    P06c.elliptope_min_mono_delta hw1 hw2 hw3 hδ0 hδ1 ht1 ht_ubC Z hZ
  have ht3 : t < 3 := lt_of_lt_of_le ht_ub (four_cos_sq_alpha_le_three hδ0 hδ1)
  have ht_ub0 : t < 4 * (Real.cos (alphaOf 0)) ^ 2 := by
    have h0 : 4 * (Real.cos (alphaOf 0)) ^ 2 = 3 := by
      unfold alphaOf
      rw [zero_add, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hF_delta := Fmin_eq_ellJ hpsd.hn1 hpsd.hn2 hpsd.hn3 hδ0 hδ1 ht_ub Z
  have hF_zero := Fmin_eq_ellJ hpsd.hn1 hpsd.hn2 hpsd.hn3 le_rfl (by positivity) ht_ub0 Z0
  have hpsd0 := elliptope_scale_isPSD3 hpsd.hn1 hpsd.hn2 hpsd.hn3
    hZ0.1.1.1.1 hZ0.1.1.1.2 hZ0.1.1.2.1.1 hZ0.1.1.2.1.2 hZ0.1.1.2.2.1 hZ0.1.1.2.2.2 hZ0.2
  have hbase := P06_L3_S4_base ht1 ht3 hpsd0 htr
  rw [hu12, hv12, hu23, hv23, hu31, hv31]
  linarith

/-- Nonnegativity of the quartic potential for every canonical coupling in sector `U`. -/
theorem potential_nonneg_of_isCanonicalU {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ)
    (u v w : Doublet) : 0 ≤ potential l u v w := by
  rcases eq_or_lt_of_le (gramTrace_nonneg u v w) with hN0 | hNpos
  · have htr0 : re u u + re v v + re w w = 0 := hN0.symm
    have hn1 : re u u = 0 := by linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]
    have hn2 : re v v = 0 := by linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]
    have hn3 : re w w = 0 := by linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]
    have h12 := cauchy_schwarz_doublet u v
    have h23 := cauchy_schwarz_doublet v w
    have h31 := cauchy_schwarz_doublet w u
    rw [hn1, hn2] at h12
    rw [hn2, hn3] at h23
    rw [hn3, hn1] at h31
    have hu12 : re u v = 0 := by nlinarith [sq_nonneg (re u v), sq_nonneg (im u v)]
    have hv12 : im u v = 0 := by nlinarith [sq_nonneg (re u v), sq_nonneg (im u v)]
    have hu23 : re v w = 0 := by nlinarith [sq_nonneg (re v w), sq_nonneg (im v w)]
    have hv23 : im v w = 0 := by nlinarith [sq_nonneg (re v w), sq_nonneg (im v w)]
    have hu31 : re w u = 0 := by nlinarith [sq_nonneg (re w u), sq_nonneg (im w u)]
    have hv31 : im w u = 0 := by nlinarith [sq_nonneg (re w u), sq_nonneg (im w u)]
    have hzero : potential l u v w = 0 := by
      unfold potential edge
      rw [hn1, hn2, hn3, hu12, hv12, hu23, hv23, hu31, hv31]
      ring
    linarith
  · have hlow_bound := P06_L2_potential_lower_norm hc u v w hNpos
    dsimp only at hlow_bound
    have hinv : 0 ≤ (gramTrace u v w)⁻¹ := le_of_lt (inv_pos.mpr hNpos)
    have hpsd_raw := (doublet_isPSD3 u v w).scale hinv
    have hpsd : IsPSD3 (re u u / gramTrace u v w) (re v v / gramTrace u v w)
        (re w w / gramTrace u v w) (re u v / gramTrace u v w) (im u v / gramTrace u v w)
        (re v w / gramTrace u v w) (im v w / gramTrace u v w) (re w u / gramTrace u v w)
        (im w u / gramTrace u v w) := by
      simpa only [div_eq_inv_mul] using hpsd_raw
    have htr : re u u / gramTrace u v w + re v v / gramTrace u v w +
        re w w / gramTrace u v w = 1 := by
      have hne : gramTrace u v w ≠ 0 := ne_of_gt hNpos
      unfold gramTrace at hne ⊢
      field_simp [hne]
    have ht1 : 1 < -low l := (P06_L2_lambda3 hc).1
    have ht_ub : -low l < 4 * (Real.cos (alphaOf δ)) ^ 2 := (P06_L2_sigmaMin_and_bound hc).1
    have hF := P06_master_Fmin_nonneg hc.delta_nonneg hc.delta_lt ht1 ht_ub hpsd htr
    have hdiv : 0 ≤ 3 * potential l u v w / (gramTrace u v w) ^ 2 := le_trans hF hlow_bound
    have hN2 : 0 < (gramTrace u v w) ^ 2 := sq_pos_of_pos hNpos
    have h3pot : 0 ≤ 3 * potential l u v w := by
      have hmul := mul_nonneg hdiv (le_of_lt hN2)
      have hcancel : 3 * potential l u v w / (gramTrace u v w) ^ 2 * (gramTrace u v w) ^ 2 =
          3 * potential l u v w := div_mul_cancel₀ _ (ne_of_gt hN2)
      linarith
    linarith

/-- The nonnegativity criterion is sufficient in sector U. -/
theorem sectorGoal_U : SectorGoal U := by
  intro l hC hU
  obtain ⟨l', δ, hc, himp⟩ := P06_L1_canonical_reduction hC hU
  exact himp (potential_nonneg_of_isCanonicalU hc)

#print axioms A4Proof.K_val_eq_sigmaMin_add
#print axioms A4Proof.Fmin_eq_ellJ
#print axioms A4Proof.P06_master_Fmin_nonneg
#print axioms A4Proof.potential_nonneg_of_isCanonicalU
#print axioms A4Proof.sectorGoal_U

end A4Proof
