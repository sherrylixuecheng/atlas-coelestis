module
public import Envelope4D.Core

/-!
# Local U(N) four-cell defect bound

Four corner three-cubes share six plaquettes, whose trace sum controls a
weighted sum of the cube deficits. For positive matrix rank this rules out
simultaneous saturation of both cube bounds on all four corners.
-/

@[expose] public noncomputable section

namespace Envelope4D

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Helper expansion of `ns (c0 • x0 + c1 • x1 + c2 • x2 + c3 • x3)` into norms and 6 inner products. -/
theorem ns_lin4 (x0 x1 x2 x3 : M ι) (c0 c1 c2 c3 : ℝ) :
    ns (c0 • x0 + c1 • x1 + c2 • x2 + c3 • x3) =
      c0 ^ 2 * ns x0 + c1 ^ 2 * ns x1 + c2 ^ 2 * ns x2 + c3 ^ 2 * ns x3
      + 2 * c0 * c1 * ⟪x0, x1⟫ + 2 * c0 * c2 * ⟪x0, x2⟫ + 2 * c0 * c3 * ⟪x0, x3⟫
      + 2 * c1 * c2 * ⟪x1, x2⟫ + 2 * c1 * c3 * ⟪x1, x3⟫ + 2 * c2 * c3 * ⟪x2, x3⟫ := by
  rw [ns_add, ns_add, ns_add]
  simp only [ns_smul, dot_add_left, dot_smul_left, dot_smul_right]
  ring

namespace Hex

variable (h : Hex ι)

theorem ns_e1_le : ns h.e1 ≤ (3 / 2 : ℝ) * ns h.v1 + 3 * ns h.u3 := by
  rw [h.e1_eq]
  have hw := ns_add_le_weighted (1 / 2 : ℝ) (by norm_num) (-(h.v1 * star (h.c : M ι))) ((h.a : M ι) * star h.u3)
  rw [ns_neg, ns_mul_star_right, ns_mul_unit_left, ns_star] at hw
  linarith

theorem ns_e2_le : ns h.e2 ≤ (3 / 2 : ℝ) * ns h.v2 + 3 * ns h.u2 := by
  rw [← ns_star h.e2, h.e2_star_eq]
  have hw := ns_add_le_weighted (1 / 2 : ℝ) (by norm_num) (h.v2 * star (h.b : M ι)) ((h.d : M ι) * star h.u2)
  rw [ns_mul_star_right, ns_mul_unit_left, ns_star] at hw
  linarith

theorem ns_e3_le : ns h.e3 ≤ (3 / 2 : ℝ) * ns h.v3 + 3 * ns h.u1 := by
  rw [h.e3_eq]
  have hw := ns_add_le_weighted (1 / 2 : ℝ) (by norm_num) (-(h.v3 * star (h.d : M ι))) ((h.f : M ι) * star h.u1)
  rw [ns_neg, ns_mul_star_right, ns_mul_unit_left, ns_star] at hw
  linarith

/-- **Exact Rational 4x4 LDL^T Sum-of-Squares Certificate** (`t = 9/2, r = 1/2, K = 49/25`):
    `ns e1 + ns e2 + ns e3 ≤ (49/25) * (((8/3) * Sf - Sh) + (9/2) * (8 * dim - Sh))`. -/
theorem e_sq_sum_le :
    ns h.e1 + ns h.e2 + ns h.e3 ≤
      (49 / 25 : ℝ) * (((8 / 3 : ℝ) * h.Sf - h.Sh) + (9 / 2 : ℝ) * (8 * dim ι - h.Sh)) := by
  have he1 := h.ns_e1_le
  have he2 := h.ns_e2_le
  have he3 := h.ns_e3_le
  have hsos := h.cube_sos_identity
  have h8 := h.eight_dim_sub_Sh
  have hrhs : ((8 / 3 : ℝ) * h.Sf - h.Sh) + (9 / 2 : ℝ) * (8 * dim ι - h.Sh) =
      (2 / 3 : ℝ) * ns h.z + (2 / 3 : ℝ) * h.q
      + (25 / 12 : ℝ) * (ns h.u1 + ns h.u2 + ns h.u3)
      + (11 / 4 : ℝ) * ns ((h.W : M ι) + 1) := by
    linarith
  have hq_exp : h.q = 2 * ns h.u1 + 2 * ns h.u2 + 2 * ns h.u3
      - 2 * ⟪h.u1, h.u2⟫ - 2 * ⟪h.u2, h.u3⟫ - 2 * ⟪h.u1, h.u3⟫ := by
    unfold q
    rw [ns_sub, ns_sub, ns_sub, dot_comm h.u3 h.u1]
    ring
  have hv1_exp : ns h.v1 = (1 / 4 : ℝ) * (ns h.z + ns h.u1 + ns h.u2 + ns h.u3
      + 2 * ⟪h.z, h.u1⟫ - 2 * ⟪h.z, h.u2⟫ + 2 * ⟪h.z, h.u3⟫
      - 2 * ⟪h.u1, h.u2⟫ + 2 * ⟪h.u1, h.u3⟫ - 2 * ⟪h.u2, h.u3⟫) := by
    rw [h.v1_eq, ns_smul]
    have h4 : h.z + h.u1 - h.u2 + h.u3 =
        (1 : ℝ) • h.z + (1 : ℝ) • h.u1 + (-1 : ℝ) • h.u2 + (1 : ℝ) • h.u3 := by
      simp [sub_eq_add_neg]
    rw [h4, ns_lin4]
    ring
  have hv2_exp : ns h.v2 = (1 / 4 : ℝ) * (ns h.z + ns h.u1 + ns h.u2 + ns h.u3
      - 2 * ⟪h.z, h.u1⟫ - 2 * ⟪h.z, h.u2⟫ + 2 * ⟪h.z, h.u3⟫
      + 2 * ⟪h.u1, h.u2⟫ - 2 * ⟪h.u1, h.u3⟫ - 2 * ⟪h.u2, h.u3⟫) := by
    rw [h.v2_eq, ns_smul]
    have h4 : h.z - h.u1 - h.u2 + h.u3 =
        (1 : ℝ) • h.z + (-1 : ℝ) • h.u1 + (-1 : ℝ) • h.u2 + (1 : ℝ) • h.u3 := by
      simp [sub_eq_add_neg]
    rw [h4, ns_lin4]
    ring
  have hv3_exp : ns h.v3 = (1 / 4 : ℝ) * (ns h.z + ns h.u1 + ns h.u2 + ns h.u3
      - 2 * ⟪h.z, h.u1⟫ + 2 * ⟪h.z, h.u2⟫ - 2 * ⟪h.z, h.u3⟫
      - 2 * ⟪h.u1, h.u2⟫ + 2 * ⟪h.u1, h.u3⟫ - 2 * ⟪h.u2, h.u3⟫) := by
    rw [h.v3_eq, ns_smul]
    have h4 : -h.z + h.u1 - h.u2 + h.u3 =
        (-1 : ℝ) • h.z + (1 : ℝ) • h.u1 + (-1 : ℝ) • h.u2 + (1 : ℝ) • h.u3 := by
      simp [sub_eq_add_neg]
    rw [h4, ns_lin4]
    ring
  have hw0 := ns_nonneg ((1 : ℝ) • h.z + (225 / 109 : ℝ) • h.u1 + (225 / 109 : ℝ) • h.u2 + (-225 / 109 : ℝ) • h.u3)
  have hw1 := ns_nonneg ((0 : ℝ) • h.z + (1 : ℝ) • h.u1 + (-55778 / 58781 : ℝ) • h.u2 + (-29678 / 58781 : ℝ) • h.u3)
  have hw2 := ns_nonneg ((0 : ℝ) • h.z + (0 : ℝ) • h.u1 + (1 : ℝ) • h.u2 + (-4740128 / 3156153 : ℝ) • h.u3)
  have hw3 := ns_nonneg h.u3
  have hwW := ns_nonneg ((h.W : M ι) + 1)
  have hpsd :
      (49 / 25 : ℝ) * ((2 / 3 : ℝ) * ns h.z + (2 / 3 : ℝ) * h.q + (25 / 12 : ℝ) * (ns h.u1 + ns h.u2 + ns h.u3))
      - ((3 / 2 : ℝ) * (ns h.v1 + ns h.v2 + ns h.v3) + 3 * (ns h.u1 + ns h.u2 + ns h.u3)) =
      (109 / 600 : ℝ) * ns ((1 : ℝ) • h.z + (225 / 109 : ℝ) • h.u1 + (225 / 109 : ℝ) • h.u2 + (-225 / 109 : ℝ) • h.u3)
      + (58781 / 32700 : ℝ) * ns ((0 : ℝ) • h.z + (1 : ℝ) • h.u1 + (-55778 / 58781 : ℝ) • h.u2 + (-29678 / 58781 : ℝ) • h.u3)
      + (1052051 / 5878100 : ℝ) * ns ((0 : ℝ) • h.z + (0 : ℝ) • h.u1 + (1 : ℝ) • h.u2 + (-4740128 / 3156153 : ℝ) • h.u3)
      + (35436589 / 37873836 : ℝ) * ns h.u3 := by
    rw [hq_exp, hv1_exp, hv2_exp, hv3_exp, ns_lin4, ns_lin4, ns_lin4]
    ring
  linarith

end Hex

/-- Unitary distance squared to `(1/2) • 1`. -/
theorem ns_sub_half_one (P : G ι) :
    ns ((P : M ι) - (1 / 2 : ℝ) • (1 : M ι)) = (5 / 4 : ℝ) * dim ι - tr (P : M ι) := by
  rw [ns_sub, unit_sq, ns_smul, dot_smul_right, dot_one_right]
  have h1 : ns (1 : M ι) = dim ι := by rw [ns, dot_one_right, tr_one]
  rw [h1]; ring

/-- **Exact Single-Vertex 3-Plaquette Parallelogram Frustration Identity.** -/
theorem triple_frustration_identity (P1 P2 P3 : G ι) :
    ns ((P1 : M ι) + (P2 : M ι) - 1) + ns ((P1 : M ι) + (P3 : M ι) - 1) + ns ((P2 : M ι) + (P3 : M ι) - 1) =
      ((15 / 4 : ℝ) * dim ι - (tr (P1 : M ι) + tr (P2 : M ι) + tr (P3 : M ι)))
      + ns (((P1 : M ι) - (1 / 2 : ℝ) • 1) + ((P2 : M ι) - (1 / 2 : ℝ) • 1) + ((P3 : M ι) - (1 / 2 : ℝ) • 1)) := by
  set X1 : M ι := (P1 : M ι) - (1 / 2 : ℝ) • 1
  set X2 : M ι := (P2 : M ι) - (1 / 2 : ℝ) • 1
  set X3 : M ι := (P3 : M ι) - (1 / 2 : ℝ) • 1
  have h12 : (P1 : M ι) + (P2 : M ι) - 1 = X1 + X2 := by
    simp only [X1, X2]; ext i j; simp; ring
  have h13 : (P1 : M ι) + (P3 : M ι) - 1 = X1 + X3 := by
    simp only [X1, X3]; ext i j; simp; ring
  have h23 : (P2 : M ι) + (P3 : M ι) - 1 = X2 + X3 := by
    simp only [X2, X3]; ext i j; simp; ring
  rw [h12, h13, h23, ns_add, ns_add, ns_add, ns_add, ns_add, dot_add_left]
  have hn1 : ns X1 = (5 / 4 : ℝ) * dim ι - tr (P1 : M ι) := ns_sub_half_one P1
  have hn2 : ns X2 = (5 / 4 : ℝ) * dim ι - tr (P2 : M ι) := ns_sub_half_one P2
  have hn3 : ns X3 = (5 / 4 : ℝ) * dim ι - tr (P3 : M ι) := ns_sub_half_one P3
  linarith

theorem triple_frustration_bound (P1 P2 P3 : G ι) :
    (15 / 4 : ℝ) * dim ι - (tr (P1 : M ι) + tr (P2 : M ι) + tr (P3 : M ι)) ≤
      ns ((P1 : M ι) + (P2 : M ι) - 1) + ns ((P1 : M ι) + (P3 : M ι) - 1) + ns ((P2 : M ι) + (P3 : M ι) - 1) := by
  linarith [triple_frustration_identity P1 P2 P3,
    ns_nonneg (((P1 : M ι) - (1 / 2 : ℝ) • 1) + ((P2 : M ι) - (1 / 2 : ℝ) • 1) + ((P3 : M ι) - (1 / 2 : ℝ) • 1))]

/-- A 4-cell at a single vertex `x`: 4 corner 3-cubes `Q012, Q013, Q023, Q123` sharing
    6 corner plaquettes `P01, P02, P03, P12, P13, P23`. -/
structure FourCell (ι : Type) [Fintype ι] [DecidableEq ι] where
  P01 : G ι
  P02 : G ι
  P03 : G ι
  P12 : G ι
  P13 : G ι
  P23 : G ι
  Q012 : Hex ι
  Q013 : Hex ι
  Q023 : Hex ι
  Q123 : Hex ι
  h012_01 : Q012.P01 = P01
  h012_02 : Q012.P02 = P02
  h012_12 : Q012.P12 = P12
  h013_01 : Q013.P01 = P01
  h013_02 : Q013.P02 = P03
  h013_12 : Q013.P12 = P13
  h023_01 : Q023.P01 = P02
  h023_02 : Q023.P02 = P03
  h023_12 : Q023.P12 = P23
  h123_01 : Q123.P01 = P12
  h123_02 : Q123.P02 = P13
  h123_12 : Q123.P12 = P23

/-- **Symmetric 4-Triple Single-Vertex Frustration Bound on Any U(N) 4-Cell.** -/
theorem FourCell.frustration_e_sq (C : FourCell ι) :
    15 * dim ι - 2 * (tr (C.P01 : M ι) + tr (C.P02 : M ι) + tr (C.P03 : M ι)
      + tr (C.P12 : M ι) + tr (C.P13 : M ι) + tr (C.P23 : M ι)) ≤
      (ns C.Q012.e1 + ns C.Q012.e2 + ns C.Q012.e3)
      + (ns C.Q013.e1 + ns C.Q013.e2 + ns C.Q013.e3)
      + (ns C.Q023.e1 + ns C.Q023.e2 + ns C.Q023.e3)
      + (ns C.Q123.e1 + ns C.Q123.e2 + ns C.Q123.e3) := by
  have hT1 := triple_frustration_bound C.P01 C.P02 C.P03
  have hT2 := triple_frustration_bound C.P01⁻¹ C.P12 C.P13
  have hT3 := triple_frustration_bound C.P02 C.P12 C.P23⁻¹
  have hT4 := triple_frustration_bound C.P03 C.P13 C.P23
  have htr_inv : ∀ P : G ι, tr ((P⁻¹ : G ι) : M ι) = tr (P : M ι) := fun P => tr_star (P : M ι)
  rw [htr_inv C.P01] at hT2
  rw [htr_inv C.P23] at hT3
  have he_012_1 : ns C.Q012.e1 = ns ((C.P01 : M ι) + (C.P02 : M ι) - 1) := by
    simp [Hex.e1, C.h012_01, C.h012_02]
  have he_013_1 : ns C.Q013.e1 = ns ((C.P01 : M ι) + (C.P03 : M ι) - 1) := by
    simp [Hex.e1, C.h013_01, C.h013_02]
  have he_023_1 : ns C.Q023.e1 = ns ((C.P02 : M ι) + (C.P03 : M ι) - 1) := by
    simp [Hex.e1, C.h023_01, C.h023_02]
  have he_123_1 : ns C.Q123.e1 = ns ((C.P12 : M ι) + (C.P13 : M ι) - 1) := by
    simp [Hex.e1, C.h123_01, C.h123_02]
  have he_012_2 : ns C.Q012.e2 = ns ((C.P02 : M ι) + (C.P12 : M ι) - 1) := by
    simp [Hex.e2, C.h012_12, C.h012_02, add_comm]
  have he_013_2 : ns C.Q013.e2 = ns ((C.P03 : M ι) + (C.P13 : M ι) - 1) := by
    simp [Hex.e2, C.h013_12, C.h013_02, add_comm]
  have he_023_2 : ns C.Q023.e2 = ns ((C.P03 : M ι) + (C.P23 : M ι) - 1) := by
    simp [Hex.e2, C.h023_12, C.h023_02, add_comm]
  have he_123_2 : ns C.Q123.e2 = ns ((C.P13 : M ι) + (C.P23 : M ι) - 1) := by
    simp [Hex.e2, C.h123_12, C.h123_02, add_comm]
  have he_012_3 : ns C.Q012.e3 = ns (((C.P01⁻¹ : G ι) : M ι) + (C.P12 : M ι) - 1) := by
    simp [Hex.e3, C.h012_12, C.h012_01, add_comm]
  have he_013_3 : ns C.Q013.e3 = ns (((C.P01⁻¹ : G ι) : M ι) + (C.P13 : M ι) - 1) := by
    simp [Hex.e3, C.h013_12, C.h013_01, add_comm]
  have he_023_3 : ns C.Q023.e3 = ns ((C.P02 : M ι) + ((C.P23⁻¹ : G ι) : M ι) - 1) := by
    rw [← ns_star C.Q023.e3]
    simp [Hex.e3, C.h023_12, C.h023_01, star_sub, star_add, star_star, star_one, add_comm]
  have he_123_3 : ns C.Q123.e3 = ns ((C.P12 : M ι) + ((C.P23⁻¹ : G ι) : M ι) - 1) := by
    rw [← ns_star C.Q123.e3]
    simp [Hex.e3, C.h123_12, C.h123_01, star_sub, star_add, star_star, star_one, add_comm]
  linarith

/-- **Local Non-Abelian 4-Cell Quantitative Defect Bound (ALL U(N), N >= 1).** -/
theorem FourCell.defect_bound (C : FourCell ι) :
    (25 / 49 : ℝ) * (15 * dim ι - 2 * (tr (C.P01 : M ι) + tr (C.P02 : M ι) + tr (C.P03 : M ι)
      + tr (C.P12 : M ι) + tr (C.P13 : M ι) + tr (C.P23 : M ι))) ≤
      (((8 / 3 : ℝ) * C.Q012.Sf - C.Q012.Sh) + (9 / 2 : ℝ) * (8 * dim ι - C.Q012.Sh))
      + (((8 / 3 : ℝ) * C.Q013.Sf - C.Q013.Sh) + (9 / 2 : ℝ) * (8 * dim ι - C.Q013.Sh))
      + (((8 / 3 : ℝ) * C.Q023.Sf - C.Q023.Sh) + (9 / 2 : ℝ) * (8 * dim ι - C.Q023.Sh))
      + (((8 / 3 : ℝ) * C.Q123.Sf - C.Q123.Sh) + (9 / 2 : ℝ) * (8 * dim ι - C.Q123.Sh)) := by
  have hf := C.frustration_e_sq
  have h1 := C.Q012.e_sq_sum_le
  have h2 := C.Q013.e_sq_sum_le
  have h3 := C.Q023.e_sq_sum_le
  have h4 := C.Q123.e_sq_sum_le
  linarith

/-- **Qualitative Non-Abelian Impossibility of `-9/2 * C(D, 3)` in D >= 4 (ALL U(N), N >= 1):**
    No 4-cell can simultaneously saturate `Sh = 8 * dim ι` and `3 * Sh = 8 * Sf` on all 4 corner cubes. -/
theorem FourCell.exact_floor_impossible [Nonempty ι] (C : FourCell ι)
    (h1 : C.Q012.Sh = 8 * dim ι ∧ 3 * C.Q012.Sh = 8 * C.Q012.Sf)
    (h2 : C.Q013.Sh = 8 * dim ι ∧ 3 * C.Q013.Sh = 8 * C.Q013.Sf)
    (h3 : C.Q023.Sh = 8 * dim ι ∧ 3 * C.Q023.Sh = 8 * C.Q023.Sf)
    (h4 : C.Q123.Sh = 8 * dim ι ∧ 3 * C.Q123.Sh = 8 * C.Q123.Sf) : False := by
  have hb := C.defect_bound
  have htr_le : ∀ P : G ι, tr (P : M ι) ≤ dim ι := fun P => by
    have h0 := ns_nonneg ((P : M ι) - 1)
    rw [ns_sub, unit_sq, dot_one_right] at h0
    have h1' : ns (1 : M ι) = dim ι := by rw [ns, dot_one_right, tr_one]
    linarith
  have hdim : 0 < dim ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp1 := htr_le C.P01
  have hp2 := htr_le C.P02
  have hp3 := htr_le C.P03
  have hp4 := htr_le C.P12
  have hp5 := htr_le C.P13
  have hp6 := htr_le C.P23
  linarith

end Envelope4D
