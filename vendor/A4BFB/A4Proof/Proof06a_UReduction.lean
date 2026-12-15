import A4Proof.Core
import A4Proof.MainGoal
import A4Proof.Proof01_Foundation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Canonical couplings and the two-parameter lower bound

Symmetry and rescaling reduce the indefinite sector to a family parametrized by the mixing angle and the magnitude of the lower eigenvalue.
-/

namespace A4Proof

/-! ## 1. Orbital coordinates and master-family parameter functions -/

/-- Unnormalized traceless diagonal invariant `z_I * N² = ∑ n_i² - ∑_cyc n_i n_j`. -/
def zI_raw (n1 n2 n3 : ℝ) : ℝ :=
  n1 ^ 2 + n2 ^ 2 + n3 ^ 2 - (n1 * n2 + n2 * n3 + n3 * n1)

/-- Unnormalized real off-diagonal invariant `x_I * N² = 3 ∑_cyc u_ij²`. -/
def xI_raw (u12 u23 u31 : ℝ) : ℝ :=
  3 * (u12 ^ 2 + u23 ^ 2 + u31 ^ 2)

/-- Unnormalized imaginary off-diagonal invariant `y_I * N² = 3 ∑_cyc v_ij²`. -/
def yI_raw (v12 v23 v31 : ℝ) : ℝ :=
  3 * (v12 ^ 2 + v23 ^ 2 + v31 ^ 2)

/-- Rotated real component `Re(e^{iδ} (u + i v)) = u cos δ - v sin δ`. -/
noncomputable def p_rot (δ u v : ℝ) : ℝ :=
  u * Real.cos δ - v * Real.sin δ

/-- Rotated imaginary component `Im(e^{iδ} (u + i v)) = u sin δ + v cos δ`. -/
noncomputable def q_rot (δ u v : ℝ) : ℝ :=
  u * Real.sin δ + v * Real.cos δ

/-- Rotated `P_δ` coordinate `3 ∑_cyc p_ij²`. -/
noncomputable def P_rot (δ u12 v12 u23 v23 u31 v31 : ℝ) : ℝ :=
  3 * ((p_rot δ u12 v12) ^ 2 + (p_rot δ u23 v23) ^ 2 + (p_rot δ u31 v31) ^ 2)

/-- Rotated `Q_δ` coordinate `3 ∑_cyc q_ij²`. -/
noncomputable def Q_rot (δ u12 v12 u23 v23 u31 v31 : ℝ) : ℝ :=
  3 * ((q_rot δ u12 v12) ^ 2 + (q_rot δ u23 v23) ^ 2 + (q_rot δ u31 v31) ^ 2)

theorem zI_raw_nonneg (n1 n2 n3 : ℝ) : 0 ≤ zI_raw n1 n2 n3 := by
  have hid : zI_raw n1 n2 n3 = ((n1 - n2) ^ 2 + (n2 - n3) ^ 2 + (n3 - n1) ^ 2) / 2 := by
    unfold zI_raw; ring
  rw [hid]; positivity

theorem P_rot_nonneg (δ u12 v12 u23 v23 u31 v31 : ℝ) :
    0 ≤ P_rot δ u12 v12 u23 v23 u31 v31 := by
  unfold P_rot; positivity

theorem Q_rot_nonneg (δ u12 v12 u23 v23 u31 v31 : ℝ) :
    0 ≤ Q_rot δ u12 v12 u23 v23 u31 v31 := by
  unfold Q_rot; positivity

theorem p_rot_sq_add_q_rot_sq (δ u v : ℝ) :
    (p_rot δ u v) ^ 2 + (q_rot δ u v) ^ 2 = u ^ 2 + v ^ 2 := by
  unfold p_rot q_rot
  have hcs := Real.sin_sq_add_cos_sq δ
  nlinarith [sq_nonneg u, sq_nonneg v]

theorem P_rot_add_Q_rot (δ u12 v12 u23 v23 u31 v31 : ℝ) :
    P_rot δ u12 v12 u23 v23 u31 v31 + Q_rot δ u12 v12 u23 v23 u31 v31 =
      xI_raw u12 u23 u31 + yI_raw v12 v23 v31 := by
  unfold P_rot Q_rot xI_raw yI_raw
  have h1 := p_rot_sq_add_q_rot_sq δ u12 v12
  have h2 := p_rot_sq_add_q_rot_sq δ u23 v23
  have h3 := p_rot_sq_add_q_rot_sq δ u31 v31
  linarith

theorem P_rot_zero (u12 v12 u23 v23 u31 v31 : ℝ) :
    P_rot 0 u12 v12 u23 v23 u31 v31 = xI_raw u12 u23 u31 := by
  unfold P_rot p_rot xI_raw
  simp

theorem Q_rot_zero (u12 v12 u23 v23 u31 v31 : ℝ) :
    Q_rot 0 u12 v12 u23 v23 u31 v31 = yI_raw v12 v23 v31 := by
  unfold Q_rot q_rot yI_raw
  simp

/-- Shifted angle `α(δ) = δ + π/6 ∈ [π/6, π/3)`. -/
noncomputable def alphaOf (δ : ℝ) : ℝ := δ + Real.pi / 6

/-- Piecewise `C¹` lower bound `λ₃(t)` on `Λ₃` for `t ∈ (1, 3)`. -/
noncomputable def lambda3 (t : ℝ) : ℝ :=
  if t ≤ 2 then 3 * t - 4 else t / (3 - t)

/-- Regime-switching threshold `t_*(δ) = 2 cos(δ + π/6) / cos(π/6 - δ)`. -/
noncomputable def tStar (δ : ℝ) : ℝ :=
  2 * Real.cos (alphaOf δ) / Real.cos (Real.pi / 6 - δ)

/-- Regime I lower bound `σ_C(t, δ)` from Eq. (43c). -/
noncomputable def sigmaC (t δ : ℝ) : ℝ :=
  (t * (Real.cos (Real.pi / 6 - δ)) ^ 2 - 1) / (Real.sin (Real.pi / 6 - δ)) ^ 2

/-- Regime II/III lower bound `σ_{t₂}(t, δ)` from Eq. (46). -/
noncomputable def sigmaT2 (t δ : ℝ) : ℝ :=
  4 * t * (Real.sin (alphaOf δ)) ^ 2 / (4 * (Real.cos (alphaOf δ)) ^ 2 - t)

/-- Piecewise `C¹` lower bound `σ_min(t, δ)` on `σ = high l`. -/
noncomputable def sigmaMin (t δ : ℝ) : ℝ :=
  if t ≤ tStar δ then sigmaC t δ else sigmaT2 t δ

/-- Master-family lower bound `F_min(t, δ; z_I, P_δ, Q_δ)`. -/
noncomputable def Fmin_val (t δ zI P Q : ℝ) : ℝ :=
  1 + lambda3 t * zI + sigmaMin t δ * P - t * Q

/-! ### Basic trigonometric helpers on `δ ∈ [0, π/6)` -/

theorem sin_pi_div_six_sub_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6) :
    0 < Real.sin (Real.pi / 6 - δ) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

theorem cos_pi_div_six_sub_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6) :
    0 < Real.cos (Real.pi / 6 - δ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem sin_alpha_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6) :
    0 < Real.sin (alphaOf δ) := by
  unfold alphaOf
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem cos_alpha_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6) :
    0 < Real.cos (alphaOf δ) := by
  unfold alphaOf
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem four_cos_sq_alpha_le_three {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6) :
    4 * (Real.cos (alphaOf δ)) ^ 2 ≤ 3 := by
  have h1 : Real.cos (alphaOf δ) ≤ Real.cos (Real.pi / 6) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by unfold alphaOf; linarith [Real.pi_pos]) (by unfold alphaOf; linarith)
  have hpos : 0 ≤ Real.cos (alphaOf δ) := le_of_lt (cos_alpha_pos hδ0 hδ1)
  rw [Real.cos_pi_div_six] at h1
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem tStar_zero : tStar 0 = 2 := by
  unfold tStar alphaOf
  simp only [zero_add, sub_zero, Real.cos_pi_div_six]
  have hne : Real.sqrt 3 / 2 ≠ 0 := by positivity
  field_simp

theorem sigmaMin_zero (t : ℝ) : sigmaMin t 0 = lambda3 t := by
  unfold sigmaMin lambda3
  rw [tStar_zero]
  split_ifs
  · unfold sigmaC
    simp only [sub_zero, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
  · unfold sigmaT2 alphaOf
    simp only [zero_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, hsq]; norm_num
    rw [h1]
    ring

theorem sigmaMin_add_t_pos {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht2 : t < 4 * (Real.cos (alphaOf δ)) ^ 2) :
    0 < sigmaMin t δ + t := by
  unfold sigmaMin
  split_ifs
  · unfold sigmaC
    have hs : 0 < Real.sin (Real.pi / 6 - δ) := sin_pi_div_six_sub_pos hδ0 hδ1
    have hs2 : 0 < (Real.sin (Real.pi / 6 - δ)) ^ 2 := sq_pos_of_pos hs
    have hcs := Real.sin_sq_add_cos_sq (Real.pi / 6 - δ)
    have hid : (t * (Real.cos (Real.pi / 6 - δ)) ^ 2 - 1) / (Real.sin (Real.pi / 6 - δ)) ^ 2 + t =
        (t - 1) / (Real.sin (Real.pi / 6 - δ)) ^ 2 := by
      rw [div_add' _ _ _ (ne_of_gt hs2)]
      congr 1
      nlinarith
    rw [hid]
    exact div_pos (by linarith) hs2
  · unfold sigmaT2
    have hden : 0 < 4 * (Real.cos (alphaOf δ)) ^ 2 - t := by linarith
    have hcs := Real.sin_sq_add_cos_sq (alphaOf δ)
    have ht3 : t < 3 := lt_of_lt_of_le ht2 (four_cos_sq_alpha_le_three hδ0 hδ1)
    have hid : 4 * t * (Real.sin (alphaOf δ)) ^ 2 / (4 * (Real.cos (alphaOf δ)) ^ 2 - t) + t =
        t * (4 - t) / (4 * (Real.cos (alphaOf δ)) ^ 2 - t) := by
      field_simp
      nlinarith
    rw [hid]
    exact div_pos (by nlinarith) hden

/-! ## 2. Positive scaling invariance (`Λ₀ = 1` normalization) -/

/-- Positive scalar multiplication of couplings `c • Λ`. -/
def scaleCouplings (c : ℝ) (l : Couplings) : Couplings :=
  ⟨c * l.l0, c * l.l1, c * l.l2, c * l.l3, c * l.l4⟩

theorem radius_scale {c : ℝ} (hc : 0 < c) (l : Couplings) :
    radius (scaleCouplings c l) = c * radius l := by
  unfold radius scaleCouplings
  have h1 : (c * l.l1 - c * l.l2) ^ 2 + (c * l.l4) ^ 2 =
      c ^ 2 * ((l.l1 - l.l2) ^ 2 + l.l4 ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]

theorem discriminant_scale (c : ℝ) (l : Couplings) :
    discriminant (scaleCouplings c l) = c ^ 2 * discriminant l := by
  unfold discriminant scaleCouplings; ring

theorem Tplus_scale (c : ℝ) (l : Couplings) :
    Tplus (scaleCouplings c l) = c * Tplus l := by
  unfold Tplus scaleCouplings; ring

theorem Tminus_scale (c : ℝ) (l : Couplings) :
    Tminus (scaleCouplings c l) = c * Tminus l := by
  unfold Tminus scaleCouplings; ring

theorem low_scale {c : ℝ} (hc : 0 < c) (l : Couplings) :
    low (scaleCouplings c l) = c * low l := by
  unfold low; rw [radius_scale hc]; unfold scaleCouplings; ring

theorem high_scale {c : ℝ} (hc : 0 < c) (l : Couplings) :
    high (scaleCouplings c l) = c * high l := by
  unfold high; rw [radius_scale hc]; unfold scaleCouplings; ring

theorem potential_scale (c : ℝ) (l : Couplings) (u v w : Doublet) :
    potential (scaleCouplings c l) u v w = c * potential l u v w := by
  unfold potential edge scaleCouplings; ring

theorem C_scale {c : ℝ} (hc : 0 < c) {l : Couplings} (hC : C l) :
    C (scaleCouplings c l) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cond43a scaleCouplings; have := hC.h43a; unfold cond43a at this; nlinarith
  · unfold cond43b scaleCouplings; have := hC.h43b; unfold cond43b at this; nlinarith
  · unfold cond43c scaleCouplings
    rw [abs_mul, abs_of_pos hc]
    have := hC.h43c; unfold cond43c at this
    have hmul : 0 ≤ c * (l.l0 + (l.l1 + 3 * l.l2 - Real.sqrt 3 * |l.l4|) / 4) :=
      mul_nonneg (le_of_lt hc) this
    linarith
  · unfold cond43d
    rw [radius_scale hc]
    unfold scaleCouplings
    have := hC.h43d; unfold cond43d at this
    nlinarith
  · unfold cond43e scaleCouplings; have := hC.h43e; unfold cond43e at this; nlinarith
  · intro hact
    unfold scaleCouplings at hact
    rw [abs_mul, abs_of_pos hc] at hact
    have hact' : |l.l4| < 2 * Real.sqrt 3 * l.l2 := by
      have : c * |l.l4| < c * (2 * Real.sqrt 3 * l.l2) := by linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hc)
    have h44 := hC.h44 hact'
    have hl2 : l.l2 ≠ 0 := ne_of_gt (cond44_den_pos l hact')
    rw [discriminant_scale]
    unfold scaleCouplings
    have hid : c * l.l0 + c ^ 2 * discriminant l / (16 * (c * l.l2)) =
        c * (l.l0 + discriminant l / (16 * l.l2)) := by field_simp
    rw [hid]
    exact mul_nonneg (le_of_lt hc) h44
  · intro hact
    rw [Tminus_scale] at hact
    unfold scaleCouplings at hact
    have hfac : 3 * (c * l.l2 - c * l.l1) - Real.sqrt 3 * (c * l.l4) =
        c * (3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4) := by ring
    rw [hfac, abs_mul, abs_of_pos hc] at hact
    have hact' : |3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4| < 3 * Tminus l :=
      lt_of_mul_lt_mul_left (by linarith) (le_of_lt hc)
    have h45 := hC.h45 hact'
    have hTm : Tminus l ≠ 0 := ne_of_gt (cond45_den_pos l hact')
    rw [discriminant_scale, Tminus_scale]
    unfold scaleCouplings
    have hid : c * l.l0 + c ^ 2 * discriminant l / (4 * (c * Tminus l)) =
        c * (l.l0 + discriminant l / (4 * Tminus l)) := by field_simp
    rw [hid]
    exact mul_nonneg (le_of_lt hc) h45
  · intro hact
    rw [Tplus_scale] at hact
    unfold scaleCouplings at hact
    have hfac : 3 * (c * l.l2 - c * l.l1) + Real.sqrt 3 * (c * l.l4) =
        c * (3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4) := by ring
    rw [hfac, abs_mul, abs_of_pos hc] at hact
    have hact' : |3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4| < 3 * Tplus l :=
      lt_of_mul_lt_mul_left (by linarith) (le_of_lt hc)
    have h46 := hC.h46 hact'
    have hTp : Tplus l ≠ 0 := ne_of_gt (cond46_den_pos l hact')
    rw [discriminant_scale, Tplus_scale]
    unfold scaleCouplings
    have hid : c * l.l0 + c ^ 2 * discriminant l / (4 * (c * Tplus l)) =
        c * (l.l0 + discriminant l / (4 * Tplus l)) := by field_simp
    rw [hid]
    exact mul_nonneg (le_of_lt hc) h46
  · intro hact
    unfold scaleCouplings at hact
    have hact' : max 0 (2 * l.l0) < l.l3 := by
      rw [max_lt_iff] at hact ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    have h47 := hC.h47 hact'
    have hden : l.l0 + l.l3 ≠ 0 := ne_of_gt (cond47_den_pos l hC.h43e hact')
    rw [radius_scale hc]
    unfold scaleCouplings
    have hid : c * l.l1 + c * l.l2 + 6 * (c * l.l0) * (c * l.l3) / (c * l.l0 + c * l.l3) =
        c * (l.l1 + l.l2 + 6 * l.l0 * l.l3 / (l.l0 + l.l3)) := by field_simp
    rw [hid]
    have h1 : - (c * l.l1) - c * l.l2 - 2 * (c * l.l3) = c * (-l.l1 - l.l2 - 2 * l.l3) := by ring
    rw [h1, ← mul_max_of_nonneg _ _ (le_of_lt hc)]
    exact mul_le_mul_of_nonneg_left h47 (le_of_lt hc)

theorem U_scale {c : ℝ} (hc : 0 < c) {l : Couplings} (hU : U l) :
    U (scaleCouplings c l) := by
  rcases hU with ⟨h0, hlow, hhigh, hl3⟩
  rw [U, low_scale hc, high_scale hc]
  unfold scaleCouplings
  exact ⟨mul_pos hc h0, by nlinarith, mul_pos hc hhigh, by nlinarith⟩

/-! ## 3. Discrete `D₃` symmetry group on couplings and fields -/

/-- CP flip on couplings: `Λ₄ ↦ -Λ₄`. -/
def flipCouplings (l : Couplings) : Couplings :=
  ⟨l.l0, l.l1, l.l2, l.l3, -l.l4⟩

/-- Entrywise complex conjugation on a Higgs doublet. -/
def conjDoublet (u : Doublet) : Doublet :=
  ⟨u.a, -u.b, u.c, -u.d⟩

theorem potential_flip (l : Couplings) (u v w : Doublet) :
    potential (flipCouplings l) (conjDoublet u) (conjDoublet v) (conjDoublet w) =
      potential l u v w := by
  unfold potential edge flipCouplings conjDoublet re im; ring

theorem radius_flip (l : Couplings) : radius (flipCouplings l) = radius l := by
  unfold radius flipCouplings; congr 1; ring

theorem low_flip (l : Couplings) : low (flipCouplings l) = low l := by
  unfold low; rw [radius_flip]; unfold flipCouplings; rfl

theorem high_flip (l : Couplings) : high (flipCouplings l) = high l := by
  unfold high; rw [radius_flip]; unfold flipCouplings; rfl

theorem C_flip {l : Couplings} (hC : C l) : C (flipCouplings l) := by
  have hdisc : discriminant (flipCouplings l) = discriminant l := by
    unfold discriminant flipCouplings; ring
  have hTp : Tplus (flipCouplings l) = Tminus l := by
    unfold Tplus Tminus flipCouplings; ring
  have hTm : Tminus (flipCouplings l) = Tplus l := by
    unfold Tplus Tminus flipCouplings; ring
  refine ⟨hC.h43a, hC.h43b, ?_, ?_, hC.h43e, ?_, ?_, ?_, ?_⟩
  · unfold cond43c flipCouplings; rw [abs_neg]; exact hC.h43c
  · unfold cond43d; rw [radius_flip]; exact hC.h43d
  · intro hact; rw [hdisc]; unfold flipCouplings at hact ⊢; rw [abs_neg] at hact
    exact hC.h44 hact
  · intro hact; rw [hTm] at hact ⊢; rw [hdisc]; unfold flipCouplings at hact ⊢
    have heq : 3 * (l.l2 - l.l1) - Real.sqrt 3 * -l.l4 =
        3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4 := by ring
    rw [heq] at hact; exact hC.h46 hact
  · intro hact; rw [hTp] at hact ⊢; rw [hdisc]; unfold flipCouplings at hact ⊢
    have heq : 3 * (l.l2 - l.l1) + Real.sqrt 3 * -l.l4 =
        3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4 := by ring
    rw [heq] at hact; exact hC.h45 hact
  · intro hact; rw [radius_flip]; exact hC.h47 hact

theorem U_flip {l : Couplings} (hU : U l) : U (flipCouplings l) := by
  rw [U, low_flip, high_flip]; exact hU

/-- `2π/3` phase rotation on couplings induced by `(χ₁, χ₂, χ₃) ↦ (χ₁, ω χ₂, ω² χ₃)`. -/
noncomputable def rotCouplings (l : Couplings) : Couplings :=
  ⟨l.l0,
   (l.l1 + 3 * l.l2 + Real.sqrt 3 * l.l4) / 4,
   (3 * l.l1 + l.l2 - Real.sqrt 3 * l.l4) / 4,
   l.l3,
   (Real.sqrt 3 * (l.l2 - l.l1) - l.l4) / 2⟩

/-- Multiply a doublet by a complex phase `c + i s`. -/
def phaseDoublet (c s : ℝ) (u : Doublet) : Doublet :=
  ⟨c * u.a - s * u.b, s * u.a + c * u.b, c * u.c - s * u.d, s * u.c + c * u.d⟩

/-- Field phase multipliers `ω = e^{2πi/3}` and `ω² = e^{-2πi/3}`. -/
noncomputable def rotField2 (v : Doublet) : Doublet :=
  phaseDoublet (-1 / 2) (Real.sqrt 3 / 2) v

noncomputable def rotField3 (w : Doublet) : Doublet :=
  phaseDoublet (-1 / 2) (-Real.sqrt 3 / 2) w

private theorem sq_sqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem edge_rot (l : Couplings) (r i : ℝ) :
    edge (rotCouplings l) ((-1 / 2) * r - Real.sqrt 3 / 2 * i)
      (Real.sqrt 3 / 2 * r + (-1 / 2) * i) = edge l r i := by
  have h3 := sq_sqrt3
  unfold edge rotCouplings
  ring_nf
  rw [h3]
  have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  rw [h3c]
  ring

theorem potential_rot (l : Couplings) (u v w : Doublet) :
    potential (rotCouplings l) u (rotField2 v) (rotField3 w) = potential l u v w := by
  have h3 := sq_sqrt3
  have hn2 : re (rotField2 v) (rotField2 v) = re v v := by
    unfold re rotField2 phaseDoublet; ring_nf; rw [h3]; ring
  have hn3 : re (rotField3 w) (rotField3 w) = re w w := by
    unfold re rotField3 phaseDoublet; ring_nf; rw [h3]; ring
  have hr12 : re u (rotField2 v) = (-1 / 2) * re u v - Real.sqrt 3 / 2 * im u v := by
    unfold re im rotField2 phaseDoublet; ring
  have hi12 : im u (rotField2 v) = Real.sqrt 3 / 2 * re u v + (-1 / 2) * im u v := by
    unfold re im rotField2 phaseDoublet; ring
  have hr23 : re (rotField2 v) (rotField3 w) = (-1 / 2) * re v w - Real.sqrt 3 / 2 * im v w := by
    unfold re im rotField2 rotField3 phaseDoublet; ring_nf; rw [h3]; ring
  have hi23 : im (rotField2 v) (rotField3 w) = Real.sqrt 3 / 2 * re v w + (-1 / 2) * im v w := by
    unfold re im rotField2 rotField3 phaseDoublet; ring_nf; rw [h3]; ring
  have hr31 : re (rotField3 w) u = (-1 / 2) * re w u - Real.sqrt 3 / 2 * im w u := by
    unfold re im rotField3 phaseDoublet; ring
  have hi31 : im (rotField3 w) u = Real.sqrt 3 / 2 * re w u + (-1 / 2) * im w u := by
    unfold re im rotField3 phaseDoublet; ring
  unfold potential
  rw [hn2, hn3, hr12, hi12, hr23, hi23, hr31, hi31, edge_rot, edge_rot, edge_rot]
  rfl

theorem radius_rot (l : Couplings) : radius (rotCouplings l) = radius l := by
  have h3 := sq_sqrt3
  unfold radius rotCouplings
  congr 1
  ring_nf
  rw [h3]
  ring

theorem discriminant_rot (l : Couplings) : discriminant (rotCouplings l) = discriminant l := by
  have h3 := sq_sqrt3
  unfold discriminant rotCouplings
  ring_nf
  rw [h3]
  ring

theorem low_rot (l : Couplings) : low (rotCouplings l) = low l := by
  unfold low; rw [radius_rot]; unfold rotCouplings; ring

theorem high_rot (l : Couplings) : high (rotCouplings l) = high l := by
  unfold high; rw [radius_rot]; unfold rotCouplings; ring

theorem C_rot {l : Couplings} (hC : C l) : C (rotCouplings l) := by
  have h3 := sq_sqrt3
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h43b_l : 0 ≤ l.l0 + l.l1 := hC.h43b
  have h43c_l : 0 ≤ l.l0 + (l.l1 + 3 * l.l2 - Real.sqrt 3 * |l.l4|) / 4 := hC.h43c
  have h43c_pos : 0 ≤ l.l0 + (l.l1 + 3 * l.l2 + Real.sqrt 3 * l.l4) / 4 := by
    have hle : -l.l4 ≤ |l.l4| := neg_le_abs l.l4
    nlinarith
  have h43c_neg : 0 ≤ l.l0 + (l.l1 + 3 * l.l2 - Real.sqrt 3 * l.l4) / 4 := by
    have hle : l.l4 ≤ |l.l4| := le_abs_self l.l4
    nlinarith
  have hTp_rot : Tplus (rotCouplings l) = 4 * l.l2 := by
    unfold Tplus rotCouplings; ring_nf; rw [h3]; ring
  have hTm_rot : Tminus (rotCouplings l) = Tplus l := by
    unfold Tminus Tplus rotCouplings; ring_nf; rw [h3]; ring
  refine ⟨hC.h43a, h43c_pos, ?_, ?_, hC.h43e, ?_, ?_, ?_, ?_⟩
  · unfold cond43c
    have h1 : ((rotCouplings l).l1 + 3 * (rotCouplings l).l2 + Real.sqrt 3 * (rotCouplings l).l4) / 4 =
        (l.l1 + 3 * l.l2 - Real.sqrt 3 * l.l4) / 4 := by
      unfold rotCouplings; ring_nf; rw [h3]; ring
    have h2 : ((rotCouplings l).l1 + 3 * (rotCouplings l).l2 - Real.sqrt 3 * (rotCouplings l).l4) / 4 =
        l.l1 := by
      unfold rotCouplings; ring_nf; rw [h3]; ring
    have hl0 : (rotCouplings l).l0 = l.l0 := rfl
    rcases le_total 0 (rotCouplings l).l4 with hge | hle
    · rw [abs_of_nonneg hge]; linarith
    · rw [abs_of_nonpos hle]; linarith
  · unfold cond43d; rw [radius_rot]; unfold rotCouplings
    have := hC.h43d; unfold cond43d at this; linarith
  · intro hact
    have h4l2 : 4 * (rotCouplings l).l2 = Tminus l := by unfold Tminus rotCouplings; ring
    have hX : 2 * Real.sqrt 3 * (rotCouplings l).l4 = 3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4 := by
      unfold rotCouplings; ring_nf; rw [h3]; ring
    have hact' : |3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4| < 3 * Tminus l := by
      rw [← hX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)]
      have hmul : 2 * Real.sqrt 3 * |(rotCouplings l).l4| <
          2 * Real.sqrt 3 * (2 * Real.sqrt 3 * (rotCouplings l).l2) :=
        mul_lt_mul_of_pos_left hact (by positivity)
      have h12 : 2 * Real.sqrt 3 * (2 * Real.sqrt 3 * (rotCouplings l).l2) = 3 * Tminus l := by
        rw [← h4l2]; ring_nf; rw [h3]; ring
      linarith
    have h45 := hC.h45 hact'
    rw [discriminant_rot]
    have hden : 16 * (rotCouplings l).l2 = 4 * Tminus l := by linarith
    rw [hden]; exact h45
  · intro hact
    rw [hTm_rot] at hact ⊢
    rw [discriminant_rot]
    have hX : 3 * ((rotCouplings l).l2 - (rotCouplings l).l1) - Real.sqrt 3 * (rotCouplings l).l4 =
        -(3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4) := by
      unfold rotCouplings; ring_nf; rw [h3]; ring
    rw [hX, abs_neg] at hact
    exact hC.h46 hact
  · intro hact
    rw [hTp_rot] at hact ⊢
    rw [discriminant_rot]
    have hX : 3 * ((rotCouplings l).l2 - (rotCouplings l).l1) + Real.sqrt 3 * (rotCouplings l).l4 =
        -(2 * Real.sqrt 3 * l.l4) := by
      unfold rotCouplings; ring_nf; rw [h3]; ring
    rw [hX, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)] at hact
    have hact' : |l.l4| < 2 * Real.sqrt 3 * l.l2 := by
      have h12 : 3 * (4 * l.l2) = 2 * Real.sqrt 3 * (2 * Real.sqrt 3 * l.l2) := by
        ring_nf; rw [h3]; ring
      rw [h12] at hact
      exact lt_of_mul_lt_mul_left hact (by positivity)
    have h44 := hC.h44 hact'
    have hden : 4 * (4 * l.l2) = 16 * l.l2 := by ring
    rw [hden]; exact h44
  · intro hact; rw [radius_rot]
    have hsum : (rotCouplings l).l1 + (rotCouplings l).l2 = l.l1 + l.l2 := by
      unfold rotCouplings; ring
    have h47 := hC.h47 hact
    have hneg : -(rotCouplings l).l1 - (rotCouplings l).l2 - 2 * (rotCouplings l).l3 =
        -l.l1 - l.l2 - 2 * l.l3 := by
      have hl3 : (rotCouplings l).l3 = l.l3 := rfl
      linarith
    have hpos : (rotCouplings l).l1 + (rotCouplings l).l2 +
        6 * (rotCouplings l).l0 * (rotCouplings l).l3 / ((rotCouplings l).l0 + (rotCouplings l).l3) =
        l.l1 + l.l2 + 6 * l.l0 * l.l3 / (l.l0 + l.l3) := by
      have hl0 : (rotCouplings l).l0 = l.l0 := rfl
      have hl3 : (rotCouplings l).l3 = l.l3 := rfl
      rw [hsum, hl0, hl3]
    rw [hneg, hpos]; exact h47

theorem U_rot {l : Couplings} (hU : U l) : U (rotCouplings l) := by
  rw [U, low_rot, high_rot]; exact hU

/-! ## 4. `P06-L1`: Canonical `D₃` + scale reduction to `δ ∈ [0, π/6)` -/

/-- Canonical reduced form of a coupling vector in the indefinite sector `U`. -/
structure IsCanonicalU (l : Couplings) (δ : ℝ) : Prop where
  l0_eq : l.l0 = 1
  hC : C l
  hU : U l
  delta_nonneg : 0 ≤ δ
  delta_lt : δ < Real.pi / 6
  l1_eq : l.l1 = high l * (Real.cos δ) ^ 2 + low l * (Real.sin δ) ^ 2
  l2_eq : l.l2 = high l * (Real.sin δ) ^ 2 + low l * (Real.cos δ) ^ 2
  l4_eq : l.l4 = -2 * (high l - low l) * Real.sin δ * Real.cos δ

private theorem exists_rot_half_diff {l : Couplings} (h0 : l.l0 = 1) (hC : C l) (hU : U l) :
    ∃ l' : Couplings, l'.l0 = 1 ∧ C l' ∧ U l' ∧ radius l' / 2 ≤ l'.l1 - l'.l2 ∧
      ((∀ u v w : Doublet, 0 ≤ potential l' u v w) →
        ∀ u v w : Doublet, 0 ≤ potential l u v w) := by
  have h3 := sq_sqrt3
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hR_pos : 0 < radius l := by
    have hlow : low l < -1 := by linarith [hU.2.1]
    have hhigh : 0 < high l := hU.2.2.1
    unfold low at hlow
    unfold high at hhigh
    linarith
  by_cases h1 : radius l / 2 ≤ l.l1 - l.l2
  · exact ⟨l, h0, hC, hU, h1, fun h => h⟩
  · have h1' : l.l1 - l.l2 < radius l / 2 := lt_of_not_ge h1
    have hsq := radius_sq l
    have hdiff_le : -(radius l) ≤ l.l1 - l.l2 := by nlinarith [sq_nonneg l.l4]
    have hmul : (radius l + (l.l1 - l.l2)) ^ 2 ≤ (Real.sqrt 3 * |l.l4|) ^ 2 := by
      rw [mul_pow, h3, sq_abs]
      have hfac : 3 * l.l4 ^ 2 - (radius l + (l.l1 - l.l2)) ^ 2 =
          2 * (radius l + (l.l1 - l.l2)) * (radius l - 2 * (l.l1 - l.l2)) := by
        nlinarith
      nlinarith
    have habs : radius l + (l.l1 - l.l2) ≤ Real.sqrt 3 * |l.l4| := by
      have hnn1 : 0 ≤ radius l + (l.l1 - l.l2) := by linarith
      have hnn2 : 0 ≤ Real.sqrt 3 * |l.l4| := by positivity
      nlinarith
    rcases le_total 0 l.l4 with hl4_ge | hl4_le
    · refine ⟨rotCouplings l, h0, C_rot hC, U_rot hU, ?_, ?_⟩
      · rw [radius_rot, abs_of_nonneg hl4_ge] at *
        have hd : (rotCouplings l).l1 - (rotCouplings l).l2 =
            (-(l.l1 - l.l2) + Real.sqrt 3 * l.l4) / 2 := by unfold rotCouplings; ring
        linarith
      · intro hp u v w
        rw [← potential_rot l u v w]
        exact hp u (rotField2 v) (rotField3 w)
    · refine ⟨rotCouplings (rotCouplings l), h0, C_rot (C_rot hC), U_rot (U_rot hU), ?_, ?_⟩
      · rw [radius_rot, radius_rot]
        rw [abs_of_nonpos hl4_le] at habs
        have hd : (rotCouplings (rotCouplings l)).l1 - (rotCouplings (rotCouplings l)).l2 =
            (-(l.l1 - l.l2) - Real.sqrt 3 * l.l4) / 2 := by
          unfold rotCouplings; ring_nf; rw [h3]; ring
        linarith
      · intro hp u v w
        rw [← potential_rot l u v w, ← potential_rot (rotCouplings l)]
        exact hp _ _ _

/-- `P06-L1`: Every `(C l ∧ U l)` reduces via positive scaling and `D₃` symmetry to a
canonical coupling `l'` with `δ ∈ [0, π/6)` preserving potential nonnegativity. -/
theorem P06_L1_canonical_reduction {l : Couplings} (hC : C l) (hU : U l) :
    ∃ (l' : Couplings) (δ : ℝ), IsCanonicalU l' δ ∧
      ((∀ u v w : Doublet, 0 ≤ potential l' u v w) →
        ∀ u v w : Doublet, 0 ≤ potential l u v w) := by
  have hl0_pos : 0 < l.l0 := hU.1
  let l1 := scaleCouplings l.l0⁻¹ l
  have hl1_0 : l1.l0 = 1 := by
    show l.l0⁻¹ * l.l0 = 1
    exact inv_mul_cancel₀ (ne_of_gt hl0_pos)
  have hC1 : C l1 := C_scale (inv_pos.mpr hl0_pos) hC
  have hU1 : U l1 := U_scale (inv_pos.mpr hl0_pos) hU
  obtain ⟨l2, hl2_0, hC2, hU2, hdiff2, hpot2⟩ := exists_rot_half_diff hl1_0 hC1 hU1
  have hex3 : ∃ l3 : Couplings, l3.l0 = 1 ∧ C l3 ∧ U l3 ∧
      radius l3 / 2 ≤ l3.l1 - l3.l2 ∧ l3.l4 ≤ 0 ∧
      ((∀ u v w : Doublet, 0 ≤ potential l3 u v w) →
        ∀ u v w : Doublet, 0 ≤ potential l2 u v w) := by
    by_cases hl4 : l2.l4 ≤ 0
    · exact ⟨l2, hl2_0, hC2, hU2, hdiff2, hl4, fun h => h⟩
    · refine ⟨flipCouplings l2, hl2_0, C_flip hC2, U_flip hU2, ?_, ?_, ?_⟩
      · rw [radius_flip]; exact hdiff2
      · show -l2.l4 ≤ 0; linarith
      · intro hp u v w
        rw [← potential_flip l2 u v w]
        exact hp (conjDoublet u) (conjDoublet v) (conjDoublet w)
  obtain ⟨l3, hl3_0, hC3, hU3, hdiff3, hl4_le, hpot3⟩ := hex3
  have hR_pos : 0 < radius l3 := by
    have hlow : low l3 < -1 := by linarith [hU3.2.1]
    have hhigh : 0 < high l3 := hU3.2.2.1
    unfold low at hlow
    unfold high at hhigh
    linarith
  have hR_ne : radius l3 ≠ 0 := ne_of_gt hR_pos
  let u' := (l3.l1 - l3.l2) / radius l3
  let v' := -l3.l4 / radius l3
  have huv_sq : u' ^ 2 + v' ^ 2 = 1 := by
    dsimp [u', v']
    have hsq := radius_sq l3
    field_simp
    nlinarith
  have hu'_lo : (1 / 2 : ℝ) ≤ u' := by
    dsimp [u']
    rw [le_div_iff₀ hR_pos]
    linarith
  have hu'_hi : u' ≤ 1 := by nlinarith [sq_nonneg v']
  have hv'_nn : 0 ≤ v' := div_nonneg (by linarith) (le_of_lt hR_pos)
  let δ := Real.arccos u' / 2
  have hδ0 : 0 ≤ δ := div_nonneg (Real.arccos_nonneg u') (by norm_num)
  have hδ_le : δ ≤ Real.pi / 6 := by
    have hpi3 : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    have hle := Real.arccos_le_arccos hu'_lo
    rw [hpi3] at hle
    dsimp [δ]; linarith
  have hcos2 : Real.cos (2 * δ) = u' := by
    have h2 : 2 * δ = Real.arccos u' := by dsimp [δ]; ring
    rw [h2, Real.cos_arccos (by linarith) hu'_hi]
  have hsin2 : Real.sin (2 * δ) = v' := by
    have h2 : 2 * δ = Real.arccos u' := by dsimp [δ]; ring
    rw [h2, Real.sin_arccos]
    have h1 : 1 - u' ^ 2 = v' ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hv'_nn]
  have hδ_lt : δ < Real.pi / 6 := by
    rcases lt_or_eq_of_le hδ_le with hlt | heq
    · exact hlt
    · exfalso
      have hu_eq : u' = 1 / 2 := by
        rw [← hcos2, heq]
        have : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
        rw [this, Real.cos_pi_div_three]
      have hv_eq : v' = Real.sqrt 3 / 2 := by
        rw [← hsin2, heq]
        have : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
        rw [this, Real.sin_pi_div_three]
      have hd_eq : l3.l1 - l3.l2 = radius l3 / 2 := by
        have := (div_eq_iff hR_ne).mp hu_eq; linarith
      have hl4_eq : -l3.l4 = Real.sqrt 3 / 2 * radius l3 := (div_eq_iff hR_ne).mp hv_eq
      have h43c := hC3.h43c
      unfold cond43c at h43c
      rw [hl3_0, abs_of_nonpos hl4_le, hl4_eq] at h43c
      have h3 := sq_sqrt3
      have hlow_eq : l3.l1 + 3 * l3.l2 - Real.sqrt 3 * (Real.sqrt 3 / 2 * radius l3) =
          4 * low l3 := by
        unfold low
        have h3m : Real.sqrt 3 * (Real.sqrt 3 / 2 * radius l3) = 3 / 2 * radius l3 := by
          have : Real.sqrt 3 * (Real.sqrt 3 / 2 * radius l3) = (Real.sqrt 3) ^ 2 / 2 * radius l3 := by ring
          rw [this, h3]
        linarith
      rw [hlow_eq] at h43c
      have hlow_lt : low l3 < -1 := by linarith [hU3.2.1]
      linarith
  have hR_eq : high l3 - low l3 = radius l3 := by unfold high low; ring
  have hsum_eq : high l3 + low l3 = l3.l1 + l3.l2 := by unfold high low; ring
  have hdiff_eq : l3.l1 - l3.l2 = radius l3 * Real.cos (2 * δ) := by
    rw [hcos2]; dsimp [u']; field_simp
  have hl4_eq' : l3.l4 = -radius l3 * Real.sin (2 * δ) := by
    rw [hsin2]; dsimp [v']; field_simp
  have hcs := Real.sin_sq_add_cos_sq δ
  have hcos2d := Real.cos_two_mul δ
  have hsin2d := Real.sin_two_mul δ
  rw [hcos2d] at hdiff_eq
  rw [hsin2d] at hl4_eq'
  have h1 : l3.l1 = high l3 * Real.cos δ ^ 2 + low l3 * Real.sin δ ^ 2 := by
    have hsin : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by linarith
    rw [hsin]
    nlinarith [hR_eq, hsum_eq, hdiff_eq]
  have h2 : l3.l2 = high l3 * Real.sin δ ^ 2 + low l3 * Real.cos δ ^ 2 := by
    have hsin : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by linarith
    rw [hsin]
    nlinarith [hR_eq, hsum_eq, hdiff_eq]
  refine ⟨l3, δ, ⟨hl3_0, hC3, hU3, hδ0, hδ_lt, h1, h2, ?_⟩, ?_⟩
  · nlinarith [hR_eq, hl4_eq']
  · intro hp u v w
    have h1 := hpot2 (hpot3 hp) u v w
    have hsc := potential_scale l.l0⁻¹ l u v w
    change 0 ≤ potential (scaleCouplings l.l0⁻¹ l) u v w at h1
    rw [hsc] at h1
    have hinv : 0 < l.l0⁻¹ := inv_pos.mpr hl0_pos
    nlinarith

/-! ## 5. `P06-L2`: Exact 2-parameter bounds and master-family lower bound -/

theorem P06_L2_lambda3 {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ) :
    1 < -low l ∧ -low l < 3 ∧ lambda3 (-low l) ≤ l.l3 := by
  set t := -low l
  set σ := high l
  have ht1 : 1 < t := by
    have hlow : low l < -1 := by rw [← hc.l0_eq]; exact hc.hU.2.1
    linarith
  have hσ : 0 < σ := hc.hU.2.2.1
  have h43d := hc.hC.h43d
  unfold cond43d at h43d
  rw [hc.l0_eq] at h43d
  have hlow_def : l.l1 + l.l2 - radius l = -2 * t := by
    change l.l1 + l.l2 - radius l = -2 * (-low l)
    unfold low; ring
  rw [hlow_def] at h43d
  have hl3_lin : 3 * t - 4 ≤ l.l3 := by linarith
  by_cases ht2 : t ≤ 2
  · refine ⟨ht1, by linarith, ?_⟩
    unfold lambda3; simp [ht2]; linarith
  · have ht2' : 2 < t := lt_of_not_ge ht2
    have hl3_gt2 : 2 < l.l3 := by linarith
    have hact : max 0 (2 * l.l0) < l.l3 := by
      rw [hc.l0_eq, max_lt_iff]; exact ⟨by linarith, by linarith⟩
    have h47 := hc.hC.h47 hact
    rw [hc.l0_eq] at h47
    have hR : radius l = σ + t := by
      change radius l = high l + -low l; unfold high low; ring
    have hsum : l.l1 + l.l2 = σ - t := by
      change l.l1 + l.l2 = high l - -low l; unfold high low; ring
    rw [hR, hsum] at h47
    have hbranch : σ + t ≤ (σ - t) + 6 * 1 * l.l3 / (1 + l.l3) := by
      rcases le_max_iff.mp h47 with h1 | h2
      · exfalso; linarith
      · exact h2
    have hden_pos : 0 < 1 + l.l3 := by linarith
    have h2t : 2 * t ≤ 6 * l.l3 / (1 + l.l3) := by linarith
    have hmul : 2 * t * (1 + l.l3) ≤ 6 * l.l3 := (le_div_iff₀ hden_pos).mp h2t
    have h3mt_mul : t ≤ (3 - t) * l.l3 := by nlinarith
    have ht3 : t < 3 := by
      by_contra hge
      have hle : 3 - t ≤ 0 := by linarith
      have : (3 - t) * l.l3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
      linarith
    refine ⟨ht1, ht3, ?_⟩
    unfold lambda3; simp [ht2]
    exact (div_le_iff₀ (by linarith : 0 < 3 - t)).mpr (by linarith)

theorem P06_L2_sigmaC {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ) :
    sigmaC (-low l) δ ≤ high l := by
  set t := -low l
  set σ := high l
  have h3 := sq_sqrt3
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hc.delta_nonneg
    (by linarith [hc.delta_lt, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hc.delta_nonneg, Real.pi_pos], by linarith [hc.delta_lt, Real.pi_pos]⟩
  have hR_pos : 0 < σ + t := by
    have hlow : low l < -1 := by rw [← hc.l0_eq]; exact hc.hU.2.1
    linarith [hc.hU.2.2.1]
  have hl4_nonpos : l.l4 ≤ 0 := by
    rw [hc.l4_eq]
    have : high l - low l = σ + t := by ring
    rw [this]
    have : 0 ≤ 2 * (σ + t) * Real.sin δ * Real.cos δ := by positivity
    linarith
  have h43c := hc.hC.h43c
  unfold cond43c at h43c
  rw [hc.l0_eq, abs_of_nonpos hl4_nonpos] at h43c
  have hcos_sub : Real.cos (Real.pi / 6 - δ) =
      Real.sqrt 3 / 2 * Real.cos δ + 1 / 2 * Real.sin δ := by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsin_sub : Real.sin (Real.pi / 6 - δ) =
      1 / 2 * Real.cos δ - Real.sqrt 3 / 2 * Real.sin δ := by
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hid : l.l1 + 3 * l.l2 + Real.sqrt 3 * l.l4 =
      4 * (σ * (Real.sin (Real.pi / 6 - δ)) ^ 2 - t * (Real.cos (Real.pi / 6 - δ)) ^ 2) := by
    rw [hc.l1_eq, hc.l2_eq, hc.l4_eq, hcos_sub, hsin_sub]
    have hlow_eq : low l = -t := by ring
    rw [hlow_eq]
    ring_nf; rw [h3]; ring
  have hbound : 0 ≤ 1 + (σ * (Real.sin (Real.pi / 6 - δ)) ^ 2 - t * (Real.cos (Real.pi / 6 - δ)) ^ 2) := by
    linarith
  unfold sigmaC
  have hs2 : 0 < (Real.sin (Real.pi / 6 - δ)) ^ 2 :=
    sq_pos_of_pos (sin_pi_div_six_sub_pos hc.delta_nonneg hc.delta_lt)
  exact (div_le_iff₀ hs2).mpr (by linarith)

theorem tStar_lt_four_cos_sq_alpha {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6) :
    tStar δ < 4 * (Real.cos (alphaOf δ)) ^ 2 := by
  have hc_sub : 0 < Real.cos (Real.pi / 6 - δ) := cos_pi_div_six_sub_pos hδ0 hδ1
  have hc_a : 0 < Real.cos (alphaOf δ) := cos_alpha_pos hδ0 hδ1
  unfold tStar
  rw [div_lt_iff₀ hc_sub]
  have hprod : 2 * Real.cos (alphaOf δ) * Real.cos (Real.pi / 6 - δ) =
      Real.cos (2 * δ) + 1 / 2 := by
    have hsum : alphaOf δ + (Real.pi / 6 - δ) = Real.pi / 3 := by unfold alphaOf; ring
    have hdif : alphaOf δ - (Real.pi / 6 - δ) = 2 * δ := by unfold alphaOf; ring
    have h1 := Real.cos_add (alphaOf δ) (Real.pi / 6 - δ)
    have h2 := Real.cos_sub (alphaOf δ) (Real.pi / 6 - δ)
    rw [hsum, Real.cos_pi_div_three] at h1
    rw [hdif] at h2
    linarith
  have hcos2 : 1 / 2 < Real.cos (2 * δ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  nlinarith

theorem P06_L2_sigmaMin_and_bound {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ) :
    -low l < 4 * (Real.cos (alphaOf δ)) ^ 2 ∧ sigmaMin (-low l) δ ≤ high l := by
  set t := -low l
  set σ := high l
  have hsigC : sigmaC t δ ≤ σ := P06_L2_sigmaC hc
  by_cases ht : t ≤ tStar δ
  · refine ⟨lt_of_le_of_lt ht (tStar_lt_four_cos_sq_alpha hc.delta_nonneg hc.delta_lt), ?_⟩
    unfold sigmaMin; simp [ht]; exact hsigC
  · have ht_gt : tStar δ < t := lt_of_not_ge ht
    have h3 := sq_sqrt3
    have hs3 : 0 < Real.sqrt 3 := by positivity
    have hσ_pos : 0 < σ := hc.hU.2.2.1
    have ht1 : 1 < t := by
      have hlow : low l < -1 := by rw [← hc.l0_eq]; exact hc.hU.2.1
      linarith
    have hc_a : 0 < Real.cos (alphaOf δ) := cos_alpha_pos hc.delta_nonneg hc.delta_lt
    have hs_a : 0 < Real.sin (alphaOf δ) := sin_alpha_pos hc.delta_nonneg hc.delta_lt
    have hc_sub : 0 < Real.cos (Real.pi / 6 - δ) := cos_pi_div_six_sub_pos hc.delta_nonneg hc.delta_lt
    have hs_sub : 0 < Real.sin (Real.pi / 6 - δ) := sin_pi_div_six_sub_pos hc.delta_nonneg hc.delta_lt
    have hcos_a : Real.cos (alphaOf δ) =
        Real.sqrt 3 / 2 * Real.cos δ - 1 / 2 * Real.sin δ := by
      unfold alphaOf; rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    have hsin_a : Real.sin (alphaOf δ) =
        1 / 2 * Real.cos δ + Real.sqrt 3 / 2 * Real.sin δ := by
      unfold alphaOf; rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]; ring
    have hcos_sub : Real.cos (Real.pi / 6 - δ) =
        Real.sqrt 3 / 2 * Real.cos δ + 1 / 2 * Real.sin δ := by
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsin_sub : Real.sin (Real.pi / 6 - δ) =
        1 / 2 * Real.cos δ - Real.sqrt 3 / 2 * Real.sin δ := by
      rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hlow_eq : low l = -t := by ring
    have hTp : Tplus l = 4 * (σ * (Real.cos (alphaOf δ)) ^ 2 - t * (Real.sin (alphaOf δ)) ^ 2) := by
      unfold Tplus
      rw [hc.l1_eq, hc.l2_eq, hc.l4_eq, hcos_a, hsin_a, hlow_eq]
      ring_nf; rw [h3]; ring
    have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [h3]
    have hX46 : 3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4 =
        -4 * Real.sqrt 3 * (σ + t) * Real.sin (alphaOf δ) * Real.cos (alphaOf δ) := by
      rw [hc.l1_eq, hc.l2_eq, hc.l4_eq, hcos_a, hsin_a, hlow_eq]
      ring_nf; rw [h3, h3c]; ring
    have hX46_neg : 3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4 < 0 := by
      rw [hX46]
      have : 0 < 4 * Real.sqrt 3 * (σ + t) * Real.sin (alphaOf δ) * Real.cos (alphaOf δ) := by
        positivity
      linarith
    have hcomb : 3 * Tplus l + (3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4) =
        8 * Real.sqrt 3 * (σ * Real.cos (alphaOf δ) * Real.sin (Real.pi / 6 - δ) -
          t * Real.sin (alphaOf δ) * Real.cos (Real.pi / 6 - δ)) := by
      rw [hTp, hX46, hcos_a, hsin_a, hcos_sub, hsin_sub]
      ring_nf; rw [h3, h3c]; ring
    have hsig_mul : t * (Real.cos (Real.pi / 6 - δ)) ^ 2 - 1 ≤
        σ * (Real.sin (Real.pi / 6 - δ)) ^ 2 := by
      unfold sigmaC at hsigC
      exact (div_le_iff₀ (sq_pos_of_pos hs_sub)).mp hsigC
    have hcos_sum : Real.cos (alphaOf δ) * Real.cos (Real.pi / 6 - δ) -
        Real.sin (alphaOf δ) * Real.sin (Real.pi / 6 - δ) = 1 / 2 := by
      have h := Real.cos_add (alphaOf δ) (Real.pi / 6 - δ)
      have heq : alphaOf δ + (Real.pi / 6 - δ) = Real.pi / 3 := by unfold alphaOf; ring
      rw [heq, Real.cos_pi_div_three] at h
      linarith
    have ht_mul : 2 * Real.cos (alphaOf δ) < t * Real.cos (Real.pi / 6 - δ) := by
      unfold tStar at ht_gt
      exact (div_lt_iff₀ hc_sub).mp ht_gt
    have hpos_inner : 0 < σ * Real.cos (alphaOf δ) * Real.sin (Real.pi / 6 - δ) -
        t * Real.sin (alphaOf δ) * Real.cos (Real.pi / 6 - δ) := by
      have h1 : 0 < (σ * Real.cos (alphaOf δ) * Real.sin (Real.pi / 6 - δ) -
          t * Real.sin (alphaOf δ) * Real.cos (Real.pi / 6 - δ)) * Real.sin (Real.pi / 6 - δ) := by
        have hstep1 : (t * (Real.cos (Real.pi / 6 - δ)) ^ 2 - 1) * Real.cos (alphaOf δ) ≤
            σ * (Real.sin (Real.pi / 6 - δ)) ^ 2 * Real.cos (alphaOf δ) :=
          mul_le_mul_of_nonneg_right hsig_mul (le_of_lt hc_a)
        nlinarith
      exact pos_of_mul_pos_left h1 (le_of_lt hs_sub)
    have hact46 : |3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4| < 3 * Tplus l := by
      rw [abs_of_neg hX46_neg]
      have : 0 < 3 * Tplus l + (3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4) := by
        rw [hcomb]; positivity
      linarith
    have h46 := hc.hC.h46 hact46
    have hTp_pos : 0 < Tplus l := cond46_den_pos l hact46
    have hdisc : discriminant l = -4 * t * σ := by
      have hlm := low_mul_high l
      nlinarith
    rw [hc.l0_eq, hdisc] at h46
    have h4Tp_pos : 0 < 4 * Tplus l := by linarith
    have h46' : 0 ≤ 4 * Tplus l + (-4 * t * σ) := by
      have hmul := mul_nonneg (le_of_lt h4Tp_pos) h46
      have hid : 4 * Tplus l * (1 + -4 * t * σ / (4 * Tplus l)) = 4 * Tplus l + -4 * t * σ := by
        field_simp
      linarith
    rw [hTp] at h46'
    have hmain : 4 * t * (Real.sin (alphaOf δ)) ^ 2 ≤
        σ * (4 * (Real.cos (alphaOf δ)) ^ 2 - t) := by linarith
    have hden_pos : 0 < 4 * (Real.cos (alphaOf δ)) ^ 2 - t := by
      have hsin_term : 0 < 4 * t * (Real.sin (alphaOf δ)) ^ 2 := by positivity
      have hprod_pos : 0 < σ * (4 * (Real.cos (alphaOf δ)) ^ 2 - t) := lt_of_lt_of_le hsin_term hmain
      exact pos_of_mul_pos_right hprod_pos (le_of_lt hσ_pos)
    refine ⟨by linarith, ?_⟩
    unfold sigmaMin; simp [ht]
    unfold sigmaT2
    exact (div_le_iff₀ hden_pos).mpr (by linarith)

/-- Exact rotated orbital representation of `3 V₄` for any canonical `l ∈ U`. -/
theorem potential_canonical_eq {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ)
    (u v w : Doublet) :
    3 * potential l u v w =
      (gramTrace u v w) ^ 2
      + l.l3 * zI_raw (re u u) (re v v) (re w w)
      + high l * P_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u)
      - (-low l) * Q_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u) := by
  have hedge : ∀ r i : ℝ,
      edge l r i = high l * (p_rot δ r i) ^ 2 + low l * (q_rot δ r i) ^ 2 := by
    intro r i
    unfold edge p_rot q_rot
    rw [hc.l1_eq, hc.l2_eq, hc.l4_eq]
    ring
  unfold potential gramTrace zI_raw P_rot Q_rot
  rw [hc.l0_eq, hedge, hedge, hedge]
  ring

/-- `P06-L2` (unnormalized): `N² + λ₃(t) zI_raw + σ_min(t, δ) P_rot - t Q_rot ≤ 3 V₄`. -/
theorem P06_L2_potential_lower_unnorm {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ)
    (u v w : Doublet) :
    (gramTrace u v w) ^ 2
      + lambda3 (-low l) * zI_raw (re u u) (re v v) (re w w)
      + sigmaMin (-low l) δ * P_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u)
      - (-low l) * Q_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u)
      ≤ 3 * potential l u v w := by
  rw [potential_canonical_eq hc u v w]
  have hl3 := (P06_L2_lambda3 hc).2.2
  have hsig := (P06_L2_sigmaMin_and_bound hc).2
  have hz := zI_raw_nonneg (re u u) (re v v) (re w w)
  have hP := P_rot_nonneg δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u)
  nlinarith

/-- `P06-L2` (normalized): for any nonzero field configuration (`N > 0`),
`Fmin_val t δ z_I P_δ Q_δ ≤ 3 V₄ / N²`. -/
theorem P06_L2_potential_lower_norm {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ)
    (u v w : Doublet) (hN : 0 < gramTrace u v w) :
    let N := gramTrace u v w
    let n1 := re u u / N; let n2 := re v v / N; let n3 := re w w / N
    let u12 := re u v / N; let v12 := im u v / N
    let u23 := re v w / N; let v23 := im v w / N
    let u31 := re w u / N; let v31 := im w u / N
    Fmin_val (-low l) δ (zI_raw n1 n2 n3) (P_rot δ u12 v12 u23 v23 u31 v31)
      (Q_rot δ u12 v12 u23 v23 u31 v31) ≤ 3 * potential l u v w / N ^ 2 := by
  dsimp only
  have hN2 : 0 < (gramTrace u v w) ^ 2 := sq_pos_of_pos hN
  have hNne : gramTrace u v w ≠ 0 := ne_of_gt hN
  have hun := P06_L2_potential_lower_unnorm hc u v w
  have hz : zI_raw (re u u / gramTrace u v w) (re v v / gramTrace u v w)
      (re w w / gramTrace u v w) = zI_raw (re u u) (re v v) (re w w) / (gramTrace u v w) ^ 2 := by
    unfold zI_raw; field_simp
  have hP : P_rot δ (re u v / gramTrace u v w) (im u v / gramTrace u v w)
      (re v w / gramTrace u v w) (im v w / gramTrace u v w)
      (re w u / gramTrace u v w) (im w u / gramTrace u v w) =
      P_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u) / (gramTrace u v w) ^ 2 := by
    unfold P_rot p_rot; field_simp
  have hQ : Q_rot δ (re u v / gramTrace u v w) (im u v / gramTrace u v w)
      (re v w / gramTrace u v w) (im v w / gramTrace u v w)
      (re w u / gramTrace u v w) (im w u / gramTrace u v w) =
      Q_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u) / (gramTrace u v w) ^ 2 := by
    unfold Q_rot q_rot; field_simp
  unfold Fmin_val
  rw [hz, hP, hQ]
  have hid : 1 + lambda3 (-low l) * (zI_raw (re u u) (re v v) (re w w) / (gramTrace u v w) ^ 2)
      + sigmaMin (-low l) δ * (P_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u) /
          (gramTrace u v w) ^ 2)
      - (-low l) * (Q_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u) /
          (gramTrace u v w) ^ 2) =
      ((gramTrace u v w) ^ 2
        + lambda3 (-low l) * zI_raw (re u u) (re v v) (re w w)
        + sigmaMin (-low l) δ * P_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u)
        - (-low l) * Q_rot δ (re u v) (im u v) (re v w) (im v w) (re w u) (im w u)) /
      (gramTrace u v w) ^ 2 := by
    field_simp
  rw [hid]
  exact div_le_div_of_nonneg_right hun (le_of_lt hN2)

/-- `P06-L2` on arbitrary normalized coordinates (`tr G = 1`, including rank 3). -/
theorem P06_L2_normalized_bound {l : Couplings} {δ : ℝ} (hc : IsCanonicalU l δ)
    (n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ) :
    Fmin_val (-low l) δ (zI_raw n1 n2 n3) (P_rot δ u12 v12 u23 v23 u31 v31)
      (Q_rot δ u12 v12 u23 v23 u31 v31) ≤
      1 + l.l3 * zI_raw n1 n2 n3
        + high l * P_rot δ u12 v12 u23 v23 u31 v31
        - (-low l) * Q_rot δ u12 v12 u23 v23 u31 v31 := by
  unfold Fmin_val
  have hl3 := (P06_L2_lambda3 hc).2.2
  have hsig := (P06_L2_sigmaMin_and_bound hc).2
  have hz := zI_raw_nonneg n1 n2 n3
  have hP := P_rot_nonneg δ u12 v12 u23 v23 u31 v31
  nlinarith

/-! ## 6. Explicit non-emptiness witnesses in sector `U` -/

/-- Rational `S₄`-symmetric witness `(1, 2, -2, 2, 0) ∈ C ∩ U` (`t = 2, σ = 2, δ = 0`). -/
def witnessU : Couplings := ⟨1, 2, -2, 2, 0⟩

theorem C_and_U_witnessU : C witnessU ∧ U witnessU := by
  have hR : radius witnessU = 4 := by
    unfold radius witnessU
    have h1 : ((2 : ℝ) - (-2)) ^ 2 + 0 ^ 2 = 4 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hdisc : discriminant witnessU = -16 := by unfold discriminant witnessU; norm_num
  have hTp : Tplus witnessU = 4 := by unfold Tplus witnessU; norm_num
  have hTm : Tminus witnessU = 4 := by unfold Tminus witnessU; norm_num
  have hlow : low witnessU = -2 := by unfold low; rw [hR]; unfold witnessU; norm_num
  have hhigh : high witnessU = 2 := by unfold high; rw [hR]; unfold witnessU; norm_num
  have hC : C witnessU := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cond43a witnessU; norm_num
    · unfold cond43b witnessU; norm_num
    · unfold cond43c witnessU; norm_num
    · unfold cond43d; rw [hR]; unfold witnessU; norm_num
    · unfold cond43e witnessU; norm_num
    · intro hact; exfalso; unfold witnessU at hact
      have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
      have habs : |(0 : ℝ)| = 0 := by norm_num
      rw [habs] at hact; nlinarith
    · intro hact; exfalso; rw [hTm] at hact; unfold witnessU at hact; norm_num at hact
    · intro hact; exfalso; rw [hTp] at hact; unfold witnessU at hact; norm_num at hact
    · intro hact; exfalso; unfold witnessU at hact
      have h2 : (2 : ℝ) ≤ max 0 (2 * 1) := by norm_num
      linarith
  refine ⟨hC, ?_⟩
  rw [U, hlow, hhigh]
  unfold witnessU
  norm_num

/-- Non-emptiness of the undecided indefinite sector `C ∩ U`. -/
theorem U_nonempty : ∃ l : Couplings, C l ∧ U l :=
  ⟨witnessU, C_and_U_witnessU⟩

#print axioms A4Proof.sigmaMin_zero
#print axioms A4Proof.sigmaMin_add_t_pos
#print axioms A4Proof.C_scale
#print axioms A4Proof.C_flip
#print axioms A4Proof.C_rot
#print axioms A4Proof.P06_L1_canonical_reduction
#print axioms A4Proof.P06_L2_lambda3
#print axioms A4Proof.P06_L2_sigmaC
#print axioms A4Proof.P06_L2_sigmaMin_and_bound
#print axioms A4Proof.P06_L2_potential_lower_unnorm
#print axioms A4Proof.P06_L2_potential_lower_norm
#print axioms A4Proof.P06_L2_normalized_bound
#print axioms A4Proof.C_and_U_witnessU
#print axioms A4Proof.U_nonempty

end A4Proof
