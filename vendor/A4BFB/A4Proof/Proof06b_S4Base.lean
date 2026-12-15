import A4Proof.Core
import A4Proof.Proof01_Foundation
import A4Proof.Proof06a_UReduction
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The zero-angle bound

Principal minors describe a trace-one Hermitian positive-semidefinite matrix. The lower bound covers vanishing diagonal entries and the zero-angle family.
-/

namespace A4Proof

/-! ## 1. General `3 × 3` Hermitian PSD interface (`IsPSD3` and `Vec3C`) -/

/-- Determinant of the `3 × 3` Hermitian matrix with diagonal `(n₁, n₂, n₃)` and
cyclic off-diagonal entries `G₁₂ = u₁₂ + i v₁₂`, `G₂₃ = u₂₃ + i v₂₃`, `G₃₁ = u₃₁ + i v₃₁`. -/
def det3 (n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ) : ℝ :=
  n1 * n2 * n3
  + 2 * ((u12 * u23 - v12 * v23) * u31 - (u12 * v23 + v12 * u23) * v31)
  - n1 * (u23 ^ 2 + v23 ^ 2)
  - n2 * (u31 ^ 2 + v31 ^ 2)
  - n3 * (u12 ^ 2 + v12 ^ 2)

/-- Coordinate-level positive semidefiniteness for a `3 × 3` Hermitian matrix `G`. -/
structure IsPSD3 (n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ) : Prop where
  hn1 : 0 ≤ n1
  hn2 : 0 ≤ n2
  hn3 : 0 ≤ n3
  h12 : u12 ^ 2 + v12 ^ 2 ≤ n1 * n2
  h23 : u23 ^ 2 + v23 ^ 2 ≤ n2 * n3
  h31 : u31 ^ 2 + v31 ^ 2 ≤ n3 * n1
  hdet : 0 ≤ det3 n1 n2 n3 u12 v12 u23 v23 u31 v31

/-- A complex vector in `ℂ³` represented in 6 real coordinates `(a + i b, c + i d, e + i f)`. -/
structure Vec3C where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

/-- Real part of the `ℂ³` Hermitian inner product `x† y`. -/
def re3 (x y : Vec3C) : ℝ :=
  x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d + x.e * y.e + x.f * y.f

/-- Imaginary part of the `ℂ³` Hermitian inner product `x† y`. -/
def im3 (x y : Vec3C) : ℝ :=
  x.a * y.b - x.b * y.a + x.c * y.d - x.d * y.c + x.e * y.f - x.f * y.e

/-- Embed a physical `ℂ²` doublet into `ℂ³` by setting the third component to `0`. -/
def Doublet.toVec3C (u : Doublet) : Vec3C :=
  ⟨u.a, u.b, u.c, u.d, 0, 0⟩

theorem re3_toVec3C (u v : Doublet) : re3 u.toVec3C v.toVec3C = re u v := by
  unfold re3 Doublet.toVec3C re; ring

theorem im3_toVec3C (u v : Doublet) : im3 u.toVec3C v.toVec3C = im u v := by
  unfold im3 Doublet.toVec3C im; ring

theorem re3_self_nonneg (x : Vec3C) : 0 ≤ re3 x x := by
  unfold re3
  nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
             sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]

theorem cauchy_schwarz_vec3C (x y : Vec3C) :
    (re3 x y) ^ 2 + (im3 x y) ^ 2 ≤ re3 x x * re3 y y := by
  have hid : re3 x x * re3 y y - ((re3 x y) ^ 2 + (im3 x y) ^ 2) =
      (x.a * y.c - x.b * y.d - x.c * y.a + x.d * y.b) ^ 2
      + (x.a * y.d + x.b * y.c - x.c * y.b - x.d * y.a) ^ 2
      + (x.a * y.e - x.b * y.f - x.e * y.a + x.f * y.b) ^ 2
      + (x.a * y.f + x.b * y.e - x.e * y.b - x.f * y.a) ^ 2
      + (x.c * y.e - x.d * y.f - x.e * y.c + x.f * y.d) ^ 2
      + (x.c * y.f + x.d * y.e - x.e * y.d - x.f * y.c) ^ 2 := by
    unfold re3 im3; ring
  have hnn : 0 ≤ re3 x x * re3 y y - ((re3 x y) ^ 2 + (im3 x y) ^ 2) := by
    rw [hid]; positivity
  linarith

/-- Any `3 × 3` Gram matrix `G = L† L` (columns `x, y, z ∈ ℂ³`, covering rank `1, 2, 3`)
satisfies `IsPSD3`. -/
theorem vec3C_isPSD3 (x y z : Vec3C) :
    IsPSD3 (re3 x x) (re3 y y) (re3 z z)
      (re3 x y) (im3 x y) (re3 y z) (im3 y z) (re3 z x) (im3 z x) := by
  refine ⟨re3_self_nonneg x, re3_self_nonneg y, re3_self_nonneg z,
    cauchy_schwarz_vec3C x y, cauchy_schwarz_vec3C y z, cauchy_schwarz_vec3C z x, ?_⟩
  let detRe : ℝ :=
    (x.a * (y.c * z.e - y.d * z.f - y.e * z.c + y.f * z.d)
     - x.b * (y.c * z.f + y.d * z.e - y.e * z.d - y.f * z.c))
    - (x.c * (y.a * z.e - y.b * z.f - y.e * z.a + y.f * z.b)
       - x.d * (y.a * z.f + y.b * z.e - y.e * z.b - y.f * z.a))
    + (x.e * (y.a * z.c - y.b * z.d - y.c * z.a + y.d * z.b)
       - x.f * (y.a * z.d + y.b * z.c - y.c * z.b - y.d * z.a))
  let detIm : ℝ :=
    (x.a * (y.c * z.f + y.d * z.e - y.e * z.d - y.f * z.c)
     + x.b * (y.c * z.e - y.d * z.f - y.e * z.c + y.f * z.d))
    - (x.c * (y.a * z.f + y.b * z.e - y.e * z.b - y.f * z.a)
       + x.d * (y.a * z.e - y.b * z.f - y.e * z.a + y.f * z.b))
    + (x.e * (y.a * z.d + y.b * z.c - y.c * z.b - y.d * z.a)
       + x.f * (y.a * z.c - y.b * z.d - y.c * z.a + y.d * z.b))
  have hid : det3 (re3 x x) (re3 y y) (re3 z z)
      (re3 x y) (im3 x y) (re3 y z) (im3 y z) (re3 z x) (im3 z x) =
      detRe ^ 2 + detIm ^ 2 := by
    dsimp only [detRe, detIm]
    unfold det3 re3 im3
    ring
  rw [hid]; positivity

/-- Positive scaling preserves `IsPSD3` (e.g. normalizing by `N⁻¹`). -/
theorem IsPSD3.scale {c : ℝ} (hc : 0 ≤ c) {n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) :
    IsPSD3 (c * n1) (c * n2) (c * n3) (c * u12) (c * v12) (c * u23) (c * v23) (c * u31) (c * v31) := by
  refine ⟨mul_nonneg hc h.hn1, mul_nonneg hc h.hn2, mul_nonneg hc h.hn3, ?_, ?_, ?_, ?_⟩
  · have : (c * u12) ^ 2 + (c * v12) ^ 2 = c ^ 2 * (u12 ^ 2 + v12 ^ 2) := by ring
    have : c * n1 * (c * n2) = c ^ 2 * (n1 * n2) := by ring
    nlinarith [sq_nonneg c, h.h12]
  · have : (c * u23) ^ 2 + (c * v23) ^ 2 = c ^ 2 * (u23 ^ 2 + v23 ^ 2) := by ring
    have : c * n2 * (c * n3) = c ^ 2 * (n2 * n3) := by ring
    nlinarith [sq_nonneg c, h.h23]
  · have : (c * u31) ^ 2 + (c * v31) ^ 2 = c ^ 2 * (u31 ^ 2 + v31 ^ 2) := by ring
    have : c * n3 * (c * n1) = c ^ 2 * (n3 * n1) := by ring
    nlinarith [sq_nonneg c, h.h31]
  · have hid : det3 (c * n1) (c * n2) (c * n3) (c * u12) (c * v12) (c * u23) (c * v23)
        (c * u31) (c * v31) = c ^ 3 * det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 := by
      unfold det3; ring
    rw [hid]
    exact mul_nonneg (pow_nonneg hc 3) h.hdet

/-- Every physical `Doublet` triple `(u, v, w)` generates a `3 × 3` PSD Gram matrix. -/
theorem doublet_isPSD3 (u v w : Doublet) :
    IsPSD3 (re u u) (re v v) (re w w) (re u v) (im u v) (re v w) (im v w) (re w u) (im w u) := by
  have h := vec3C_isPSD3 u.toVec3C v.toVec3C w.toVec3C
  simpa only [re3_toVec3C, im3_toVec3C] using h

/-- Squared Frobenius norm `‖L Lᵀ‖_F²` for `L = [x | y | z] ∈ ℂ^{3×3}` (18 real coordinates). -/
def frobNormSq_LLT (x y z : Vec3C) : ℝ :=
  let s11r := x.a ^ 2 - x.b ^ 2 + y.a ^ 2 - y.b ^ 2 + z.a ^ 2 - z.b ^ 2
  let s11i := 2 * (x.a * x.b + y.a * y.b + z.a * z.b)
  let s22r := x.c ^ 2 - x.d ^ 2 + y.c ^ 2 - y.d ^ 2 + z.c ^ 2 - z.d ^ 2
  let s22i := 2 * (x.c * x.d + y.c * y.d + z.c * z.d)
  let s33r := x.e ^ 2 - x.f ^ 2 + y.e ^ 2 - y.f ^ 2 + z.e ^ 2 - z.f ^ 2
  let s33i := 2 * (x.e * x.f + y.e * y.f + z.e * z.f)
  let s12r := x.a * x.c - x.b * x.d + y.a * y.c - y.b * y.d + z.a * z.c - z.b * z.d
  let s12i := x.a * x.d + x.b * x.c + y.a * y.d + y.b * y.c + z.a * z.d + z.b * z.c
  let s23r := x.c * x.e - x.d * x.f + y.c * y.e - y.d * y.f + z.c * z.e - z.d * z.f
  let s23i := x.c * x.f + x.d * x.e + y.c * y.f + y.d * y.e + z.c * z.f + z.d * z.e
  let s31r := x.e * x.a - x.f * x.b + y.e * y.a - y.f * y.b + z.e * z.a - z.f * z.b
  let s31i := x.e * x.b + x.f * x.a + y.e * y.b + y.f * y.a + z.e * z.b + z.f * z.a
  (s11r ^ 2 + s11i ^ 2) + (s22r ^ 2 + s22i ^ 2) + (s33r ^ 2 + s33i ^ 2)
  + 2 * ((s12r ^ 2 + s12i ^ 2) + (s23r ^ 2 + s23i ^ 2) + (s31r ^ 2 + s31i ^ 2))

/-- Exact 18-real-component SOS identity for any rank-≤3 Gram matrix `G = L† L`:
`N² + 2 zI_raw + 2 xI_raw - 2 yI_raw = 3 ‖L Lᵀ‖_F²`. -/
theorem vec3C_LLT_identity (x y z : Vec3C) :
    (re3 x x + re3 y y + re3 z z) ^ 2
      + 2 * zI_raw (re3 x x) (re3 y y) (re3 z z)
      + 2 * xI_raw (re3 x y) (re3 y z) (re3 z x)
      - 2 * yI_raw (im3 x y) (im3 y z) (im3 z x) =
      3 * frobNormSq_LLT x y z := by
  unfold zI_raw xI_raw yI_raw frobNormSq_LLT re3 im3
  ring

theorem vec3C_LLT_nonneg (x y z : Vec3C) :
    0 ≤ (re3 x x + re3 y y + re3 z z) ^ 2
      + 2 * zI_raw (re3 x x) (re3 y y) (re3 z z)
      + 2 * xI_raw (re3 x y) (re3 y z) (re3 z x)
      - 2 * yI_raw (im3 x y) (im3 y z) (im3 z x) := by
  rw [vec3C_LLT_identity]
  unfold frobNormSq_LLT
  positivity

/-! ## 2. `P06-L3(1)`: Degenerate boundary (`n₁ = 0 ∨ n₂ = 0 ∨ n₃ = 0`) -/

private theorem degen_core {t a b : ℝ} (ht1 : 1 < t) (ht3 : t < 3)
    (hab : a + b = 1) :
    0 ≤ 1 + lambda3 t * (a ^ 2 + b ^ 2 - a * b) - t * (3 * (a * b)) := by
  let d := (b - a) / 2
  have ha : a = 1 / 2 - d := by dsimp [d]; linarith
  have hb : b = 1 / 2 + d := by dsimp [d]; linarith
  have hz : a ^ 2 + b ^ 2 - a * b = 1 / 4 + 3 * d ^ 2 := by rw [ha, hb]; ring
  have hp : 3 * (a * b) = 3 / 4 - 3 * d ^ 2 := by rw [ha, hb]; ring
  rw [hz, hp]
  unfold lambda3
  split_ifs with ht2
  · have hid : 1 + (3 * t - 4) * (1 / 4 + 3 * d ^ 2) - t * (3 / 4 - 3 * d ^ 2) =
        12 * (t - 1) * d ^ 2 := by ring
    rw [hid]
    have : 0 < t - 1 := by linarith
    positivity
  · have h3mt : 0 < 3 - t := by linarith
    have hid : 1 + t / (3 - t) * (1 / 4 + 3 * d ^ 2) - t * (3 / 4 - 3 * d ^ 2) =
        (3 * (t - 2) ^ 2 + 12 * t * (4 - t) * d ^ 2) / (4 * (3 - t)) := by
      field_simp; ring
    rw [hid]
    have hnum : 0 ≤ 3 * (t - 2) ^ 2 + 12 * t * (4 - t) * d ^ 2 := by
      have h1 : 0 ≤ 3 * (t - 2) ^ 2 := by positivity
      have h2 : 0 ≤ 12 * t * (4 - t) * d ^ 2 := by
        have ht0 : 0 < t := by linarith
        have h4t : 0 < 4 - t := by linarith
        positivity
      linarith
    exact div_nonneg hnum (by linarith)

/-- `P06-L3(1)` (strong form without `P_δ`): if any `n_i = 0`, then
`1 + λ₃(t) z_I - t (P_δ + Q_δ) ≥ 0` for all `t ∈ (1, 3)` and all `δ : ℝ`. -/
theorem P06_L3_degenerate_strong {t δ n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (ht1 : 1 < t) (ht3 : t < 3)
    (hpsd : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1)
    (hdeg : n1 = 0 ∨ n2 = 0 ∨ n3 = 0) :
    0 ≤ 1 + lambda3 t * zI_raw n1 n2 n3
      - t * (P_rot δ u12 v12 u23 v23 u31 v31 + Q_rot δ u12 v12 u23 v23 u31 v31) := by
  rw [P_rot_add_Q_rot]
  unfold zI_raw xI_raw yI_raw
  rcases hdeg with h1 | h2 | h3
  · have h12 : u12 ^ 2 + v12 ^ 2 = 0 := by
      have hm := hpsd.h12; rw [h1] at hm; nlinarith [sq_nonneg u12, sq_nonneg v12]
    have h31 : u31 ^ 2 + v31 ^ 2 = 0 := by
      have hm := hpsd.h31; rw [h1] at hm; nlinarith [sq_nonneg u31, sq_nonneg v31]
    have hcore := degen_core ht1 ht3 (by linarith : n2 + n3 = 1)
    rw [h1]
    nlinarith [hpsd.h23]
  · have h12 : u12 ^ 2 + v12 ^ 2 = 0 := by
      have hm := hpsd.h12; rw [h2] at hm; nlinarith [sq_nonneg u12, sq_nonneg v12]
    have h23 : u23 ^ 2 + v23 ^ 2 = 0 := by
      have hm := hpsd.h23; rw [h2] at hm; nlinarith [sq_nonneg u23, sq_nonneg v23]
    have hcore := degen_core ht1 ht3 (by linarith : n3 + n1 = 1)
    rw [h2]
    nlinarith [hpsd.h31]
  · have h23 : u23 ^ 2 + v23 ^ 2 = 0 := by
      have hm := hpsd.h23; rw [h3] at hm; nlinarith [sq_nonneg u23, sq_nonneg v23]
    have h31 : u31 ^ 2 + v31 ^ 2 = 0 := by
      have hm := hpsd.h31; rw [h3] at hm; nlinarith [sq_nonneg u31, sq_nonneg v31]
    have hcore := degen_core ht1 ht3 (by linarith : n1 + n2 = 1)
    rw [h3]
    nlinarith [hpsd.h12]

/-- `P06-L3(1)` (master-family form): if any `n_i = 0`, then `F_min(t, δ; G) ≥ 0`. -/
theorem P06_L3_degenerate_Fmin {t δ n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht2 : t < 4 * (Real.cos (alphaOf δ)) ^ 2)
    (hpsd : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1)
    (hdeg : n1 = 0 ∨ n2 = 0 ∨ n3 = 0) :
    0 ≤ Fmin_val t δ (zI_raw n1 n2 n3)
      (P_rot δ u12 v12 u23 v23 u31 v31) (Q_rot δ u12 v12 u23 v23 u31 v31) := by
  have ht3 : t < 3 := lt_of_lt_of_le ht2 (four_cos_sq_alpha_le_three hδ0 hδ1)
  have hstrong := P06_L3_degenerate_strong (δ := δ) ht1 ht3 hpsd htr hdeg
  have hK : 0 < sigmaMin t δ + t := sigmaMin_add_t_pos hδ0 hδ1 ht1 ht2
  have hP : 0 ≤ P_rot δ u12 v12 u23 v23 u31 v31 := P_rot_nonneg _ _ _ _ _ _ _
  unfold Fmin_val
  nlinarith

/-! ## 3. Hermitian quadratic form nonnegativity from `IsPSD3` -/

/-- Hermitian quadratic form `z† G z` for `z = (x₁ + i y₁, x₂ + i y₂, x₃ + i y₃) ∈ ℂ³`. -/
def hermForm3 (n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 : ℝ) : ℝ :=
  n1 * (x1 ^ 2 + y1 ^ 2)
  + n2 * (x2 ^ 2 + y2 ^ 2)
  + n3 * (x3 ^ 2 + y3 ^ 2)
  + 2 * (u12 * (x1 * x2 + y1 * y2) - v12 * (x1 * y2 - y1 * x2))
  + 2 * (u23 * (x2 * x3 + y2 * y3) - v23 * (x2 * y3 - y2 * x3))
  + 2 * (u31 * (x3 * x1 + y3 * y1) - v31 * (x3 * y1 - y3 * x1))

/-- Purely algebraic 3-case Schur-complement proof: `IsPSD3` implies `z† G z ≥ 0` on `ℂ³`. -/
theorem IsPSD3.hermForm3_nonneg {n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (x1 y1 x2 y2 x3 y3 : ℝ) :
    0 ≤ hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 := by
  rcases eq_or_lt_of_le h.hn1 with hn1_0 | hn1_pos
  · have hn1_eq : n1 = 0 := hn1_0.symm
    have h12 : u12 ^ 2 + v12 ^ 2 = 0 := by
      have hm := h.h12; rw [hn1_eq] at hm; nlinarith [sq_nonneg u12, sq_nonneg v12]
    have h31 : u31 ^ 2 + v31 ^ 2 = 0 := by
      have hm := h.h31; rw [hn1_eq] at hm; nlinarith [sq_nonneg u31, sq_nonneg v31]
    have hu12 : u12 = 0 := by nlinarith [sq_nonneg u12, sq_nonneg v12]
    have hv12 : v12 = 0 := by nlinarith [sq_nonneg u12, sq_nonneg v12]
    have hu31 : u31 = 0 := by nlinarith [sq_nonneg u31, sq_nonneg v31]
    have hv31 : v31 = 0 := by nlinarith [sq_nonneg u31, sq_nonneg v31]
    rcases eq_or_lt_of_le h.hn2 with hn2_0 | hn2_pos
    · have hn2_eq : n2 = 0 := hn2_0.symm
      have h23 : u23 ^ 2 + v23 ^ 2 = 0 := by
        have hm := h.h23; rw [hn2_eq] at hm; nlinarith [sq_nonneg u23, sq_nonneg v23]
      have hu23 : u23 = 0 := by nlinarith [sq_nonneg u23, sq_nonneg v23]
      have hv23 : v23 = 0 := by nlinarith [sq_nonneg u23, sq_nonneg v23]
      unfold hermForm3
      rw [hn1_eq, hn2_eq, hu12, hv12, hu23, hv23, hu31, hv31]
      have : 0 ≤ n3 * (x3 ^ 2 + y3 ^ 2) := mul_nonneg h.hn3 (by positivity)
      linarith
    · have hid : n2 * hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 =
          (n2 * x2 + u23 * x3 - v23 * y3) ^ 2
          + (n2 * y2 + u23 * y3 + v23 * x3) ^ 2
          + (n2 * n3 - (u23 ^ 2 + v23 ^ 2)) * (x3 ^ 2 + y3 ^ 2) := by
        unfold hermForm3
        rw [hn1_eq, hu12, hv12, hu31, hv31]; ring
      have hnn : 0 ≤ n2 * hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 := by
        rw [hid]
        have h1 : 0 ≤ (n2 * n3 - (u23 ^ 2 + v23 ^ 2)) * (x3 ^ 2 + y3 ^ 2) :=
          mul_nonneg (by linarith [h.h23]) (by positivity)
        nlinarith [sq_nonneg (n2 * x2 + u23 * x3 - v23 * y3),
                   sq_nonneg (n2 * y2 + u23 * y3 + v23 * x3)]
      exact nonneg_of_mul_nonneg_right hnn hn2_pos
  · let d12 := n1 * n2 - (u12 ^ 2 + v12 ^ 2)
    let d13 := n1 * n3 - (u31 ^ 2 + v31 ^ 2)
    let w1r := n1 * x1 + (u12 * x2 - v12 * y2) + (u31 * x3 + v31 * y3)
    let w1i := n1 * y1 + (u12 * y2 + v12 * x2) + (u31 * y3 - v31 * x3)
    let c23r := n1 * u23 - (u12 * u31 - v12 * v31)
    let c23i := n1 * v23 + (u12 * v31 + v12 * u31)
    have hd12_nn : 0 ≤ d12 := by dsimp [d12]; linarith [h.h12]
    have hd13_nn : 0 ≤ d13 := by dsimp [d13]; linarith [h.h31]
    rcases eq_or_lt_of_le hd12_nn with hd12_0 | hd12_pos
    · have hd12_eq : d12 = 0 := hd12_0.symm
      have hdet_id : n1 * det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 =
          d12 * d13 - (c23r ^ 2 + c23i ^ 2) := by
        dsimp [d12, d13, c23r, c23i]; unfold det3; ring
      have hdet_nn : 0 ≤ n1 * det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 :=
        mul_nonneg (le_of_lt hn1_pos) h.hdet
      rw [hdet_id, hd12_eq] at hdet_nn
      have hc23r : c23r = 0 := by nlinarith [sq_nonneg c23r, sq_nonneg c23i]
      have hc23i : c23i = 0 := by nlinarith [sq_nonneg c23r, sq_nonneg c23i]
      have hn1_ne : n1 ≠ 0 := ne_of_gt hn1_pos
      have hn2_eq : n2 = (u12 ^ 2 + v12 ^ 2) / n1 := by
        dsimp [d12] at hd12_eq; field_simp; linarith
      have hu23_eq : u23 = (u12 * u31 - v12 * v31) / n1 := by
        dsimp [c23r] at hc23r; field_simp; linarith
      have hv23_eq : v23 = -(u12 * v31 + v12 * u31) / n1 := by
        dsimp [c23i] at hc23i; field_simp; linarith
      have hid : n1 * hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 =
          (w1r ^ 2 + w1i ^ 2) + d13 * (x3 ^ 2 + y3 ^ 2) := by
        dsimp [w1r, w1i, d13]; unfold hermForm3
        rw [hn2_eq, hu23_eq, hv23_eq]
        field_simp; ring
      have hnn : 0 ≤ n1 * hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 := by
        rw [hid]
        have h1 : 0 ≤ d13 * (x3 ^ 2 + y3 ^ 2) := mul_nonneg hd13_nn (by positivity)
        nlinarith [sq_nonneg w1r, sq_nonneg w1i]
      exact nonneg_of_mul_nonneg_right hnn hn1_pos
    · let w2r := d12 * x2 + (c23r * x3 - c23i * y3)
      let w2i := d12 * y2 + (c23r * y3 + c23i * x3)
      have hid : n1 * d12 * hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 =
          d12 * (w1r ^ 2 + w1i ^ 2) + (w2r ^ 2 + w2i ^ 2)
          + n1 * det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 * (x3 ^ 2 + y3 ^ 2) := by
        dsimp [d12, w1r, w1i, w2r, w2i, c23r, c23i]; unfold hermForm3 det3; ring
      have hnn : 0 ≤ n1 * d12 * hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 x1 y1 x2 y2 x3 y3 := by
        rw [hid]
        have h1 : 0 ≤ d12 * (w1r ^ 2 + w1i ^ 2) := mul_nonneg (le_of_lt hd12_pos) (by positivity)
        have h2 : 0 ≤ w2r ^ 2 + w2i ^ 2 := by positivity
        have h3 : 0 ≤ n1 * det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 * (x3 ^ 2 + y3 ^ 2) := by
          have : 0 ≤ n1 * det3 n1 n2 n3 u12 v12 u23 v23 u31 v31 :=
            mul_nonneg (le_of_lt hn1_pos) h.hdet
          exact mul_nonneg this (by positivity)
        linarith
      exact nonneg_of_mul_nonneg_right hnn (mul_pos hn1_pos hd12_pos)

/-! ## 4. Real `3 × 3` symmetric spectral bound (`y_I / 3 ≤ α₁ α₂`) -/

private theorem pair_psd_bound {p q c : ℝ} (hp : 0 ≤ p)
    (h : ∀ x y : ℝ, 0 ≤ p * x ^ 2 + q * y ^ 2 + 2 * c * x * y) : c ^ 2 ≤ p * q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · by_cases hc : c = 0
    · rw [hc]; norm_num
    · exfalso
      have hbad := h (-(q + 1) / (2 * c)) 1
      have hid : 0 * (-(q + 1) / (2 * c)) ^ 2 + q * 1 ^ 2 +
          2 * c * (-(q + 1) / (2 * c)) * 1 = -1 := by field_simp; ring
      linarith
  · have hq := h (-c) p
    have hid : p * (-c) ^ 2 + q * p ^ 2 + 2 * c * (-c) * p = p * (p * q - c ^ 2) := by ring
    rw [hid] at hq
    have hnn : 0 ≤ p * q - c ^ 2 := nonneg_of_mul_nonneg_right hq hp_pos
    linarith

/-- Purely algebraic cofactor bound for a diagonal-real + skew-imaginary `3 × 3` Hermitian
PSD form: when `0 ≤ l2 ≤ l0, l1`, the imaginary Frobenius norm satisfies `b0² + b1² + b2² ≤ l0 l1`. -/
private theorem diag_skew_psd_bound {l0 l1 l2 b0 b1 b2 : ℝ}
    (hl2_nn : 0 ≤ l2) (hl20 : l2 ≤ l0) (hl21 : l2 ≤ l1)
    (hQ : ∀ ξ0 η0 ξ1 η1 ξ2 η2 : ℝ,
      0 ≤ l0 * (ξ0 ^ 2 + η0 ^ 2) + l1 * (ξ1 ^ 2 + η1 ^ 2) + l2 * (ξ2 ^ 2 + η2 ^ 2)
        + 2 * b0 * (ξ1 * η2 - ξ2 * η1)
        + 2 * b1 * (ξ2 * η0 - ξ0 * η2)
        + 2 * b2 * (ξ0 * η1 - ξ1 * η0)) :
    b0 ^ 2 + b1 ^ 2 + b2 ^ 2 ≤ l0 * l1 := by
  have hl0_nn : 0 ≤ l0 := le_trans hl2_nn hl20
  have hl1_nn : 0 ≤ l1 := le_trans hl2_nn hl21
  have hb0 : b0 ^ 2 ≤ l1 * l2 := pair_psd_bound hl1_nn fun x y => by
    have := hQ 0 0 x 0 0 y; linarith
  have hb1 : b1 ^ 2 ≤ l2 * l0 := pair_psd_bound hl2_nn fun x y => by
    have := hQ 0 y 0 0 x 0; linarith
  have hb2 : b2 ^ 2 ≤ l0 * l1 := pair_psd_bound hl0_nn fun x y => by
    have := hQ x 0 0 y 0 0; linarith
  rcases eq_or_lt_of_le hl2_nn with hl2_0 | hl2_pos
  · have h0 : l2 = 0 := hl2_0.symm
    rw [h0] at hb0 hb1
    nlinarith [sq_nonneg b0, sq_nonneg b1]
  · have hl0_pos : 0 < l0 := lt_of_lt_of_le hl2_pos hl20
    have hl1_pos : 0 < l1 := lt_of_lt_of_le hl2_pos hl21
    rcases eq_or_lt_of_le hb2 with hb2_eq | hb2_lt
    · have hb2_ne : b2 ≠ 0 := by
        intro h0; rw [h0] at hb2_eq; nlinarith [mul_pos hl0_pos hl1_pos]
      have hb0_0 : b0 = 0 := by
        by_contra hne
        let t := -(l2 + 1) / (2 * l0 * b0)
        have hbad := hQ (b2 * t) 0 0 (-l0 * t) 1 0
        have hden : 2 * l0 * b0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hl0_pos)) hne
        have hid : l0 * ((b2 * t) ^ 2 + 0 ^ 2) + l1 * (0 ^ 2 + (-l0 * t) ^ 2)
            + l2 * (1 ^ 2 + 0 ^ 2)
            + 2 * b0 * (0 * 0 - 1 * (-l0 * t))
            + 2 * b1 * (1 * 0 - (b2 * t) * 0)
            + 2 * b2 * ((b2 * t) * (-l0 * t) - 0 * 0) =
            l0 * (l0 * l1 - b2 ^ 2) * t ^ 2 + 2 * l0 * b0 * t + l2 := by ring
        rw [hid, hb2_eq] at hbad
        have hlin : 2 * l0 * b0 * t + l2 = -1 := by
          dsimp [t]; field_simp; ring
        linarith
      have hb1_0 : b1 = 0 := by
        by_contra hne
        let t := (l2 + 1) / (2 * b2 * b1)
        have hbad := hQ (b2 * t) 0 0 (-l0 * t) 0 1
        have hden : 2 * b2 * b1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb2_ne) hne
        have hid : l0 * ((b2 * t) ^ 2 + 0 ^ 2) + l1 * (0 ^ 2 + (-l0 * t) ^ 2)
            + l2 * (0 ^ 2 + 1 ^ 2)
            + 2 * b0 * (0 * 1 - 0 * (-l0 * t))
            + 2 * b1 * (0 * 0 - (b2 * t) * 1)
            + 2 * b2 * ((b2 * t) * (-l0 * t) - 0 * 0) =
            l0 * (l0 * l1 - b2 ^ 2) * t ^ 2 - 2 * b2 * b1 * t + l2 := by ring
        rw [hid, hb2_eq] at hbad
        have hlin : -2 * b2 * b1 * t + l2 = -1 := by
          dsimp [t]; field_simp; ring
        linarith
      rw [hb0_0, hb1_0, hb2_eq]; ring_nf; exact le_rfl
    · have hcof := hQ (-b0 * b2) (-l1 * b1) (-b1 * b2) (l0 * b0) (l0 * l1 - b2 ^ 2) 0
      have hid : l0 * ((-b0 * b2) ^ 2 + (-l1 * b1) ^ 2)
          + l1 * ((-b1 * b2) ^ 2 + (l0 * b0) ^ 2)
          + l2 * ((l0 * l1 - b2 ^ 2) ^ 2 + 0 ^ 2)
          + 2 * b0 * ((-b1 * b2) * 0 - (l0 * l1 - b2 ^ 2) * (l0 * b0))
          + 2 * b1 * ((l0 * l1 - b2 ^ 2) * (-l1 * b1) - (-b0 * b2) * 0)
          + 2 * b2 * ((-b0 * b2) * (l0 * b0) - (-b1 * b2) * (-l1 * b1)) =
          (l0 * l1 - b2 ^ 2) * (l0 * l1 * l2 - l0 * b0 ^ 2 - l1 * b1 ^ 2 - l2 * b2 ^ 2) := by
        ring
      rw [hid] at hcof
      have hdet_nn : 0 ≤ l0 * l1 * l2 - l0 * b0 ^ 2 - l1 * b1 ^ 2 - l2 * b2 ^ 2 :=
        nonneg_of_mul_nonneg_right hcof (by linarith)
      have hle : l2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) ≤ l2 * (l0 * l1) := by
        nlinarith [sq_nonneg b0, sq_nonneg b1]
      exact le_of_mul_le_mul_left hle hl2_pos

open scoped Matrix in
/-- Real symmetric spectral reduction for any trace-1 `3 × 3` PSD matrix (any rank `≤ 3`):
yields nonnegative eigenvalues `a1, a2, a3` with `a1 + a2 + a3 = 1`,
`(1 + 2 (z_I + x_I)) / 3 = a1² + a2² + a3²`, and `y_I / 3 ≤ a1 a2`. -/
theorem IsPSD3.exists_spectral_eigs {n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    ∃ a1 a2 a3 : ℝ, 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ a1 + a2 + a3 = 1 ∧
      (1 + 2 * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31)) / 3 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ∧
      yI_raw v12 v23 v31 / 3 ≤ a1 * a2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![n1, u12, u31; u12, n2, u23; u31, u23, n3]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, v12, -v31; -v12, 0, v23; v31, -v23, 0]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose]
  have hB_skew : Bᵀ = -B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary.1
  let lam : Fin 3 → ℝ := hA.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hA.spectral_theorem
  have hUtAU : Uᵀ * A * U = Matrix.diagonal lam := by
    calc Uᵀ * A * U = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hspec]
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  let Bt : Matrix (Fin 3) (Fin 3) ℝ := Uᵀ * B * U
  have hBt_skew : Btᵀ = -Bt := by
    dsimp [Bt]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB_skew]
    simp [Matrix.mul_assoc]
  have hBt_diag : ∀ i : Fin 3, Bt i i = 0 := by
    intro i
    have h1 : Bt i i = -Bt i i := by
      have := congr_fun (congr_fun hBt_skew i) i
      simpa [Matrix.transpose_apply] using this
    linarith
  have hBt_anti : ∀ i j : Fin 3, Bt j i = -Bt i j := by
    intro i j
    have := congr_fun (congr_fun hBt_skew i) j
    simpa [Matrix.transpose_apply] using this
  let b0 := Bt 1 2
  let b1 := Bt 2 0
  let b2 := Bt 0 1
  have hQ_all : ∀ ξ0 η0 ξ1 η1 ξ2 η2 : ℝ,
      0 ≤ lam 0 * (ξ0 ^ 2 + η0 ^ 2) + lam 1 * (ξ1 ^ 2 + η1 ^ 2) + lam 2 * (ξ2 ^ 2 + η2 ^ 2)
        + 2 * b0 * (ξ1 * η2 - ξ2 * η1)
        + 2 * b1 * (ξ2 * η0 - ξ0 * η2)
        + 2 * b2 * (ξ0 * η1 - ξ1 * η0) := by
    intro ξ0 η0 ξ1 η1 ξ2 η2
    let ξ : Fin 3 → ℝ := ![ξ0, ξ1, ξ2]
    let η : Fin 3 → ℝ := ![η0, η1, η2]
    let x : Fin 3 → ℝ := U.mulVec ξ
    let y : Fin 3 → ℝ := U.mulVec (-η)
    have hform := h.hermForm3_nonneg (x 0) (y 0) (x 1) (y 1) (x 2) (y 2)
    have hmat_eq : hermForm3 n1 n2 n3 u12 v12 u23 v23 u31 v31 (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) =
        x ⬝ᵥ A.mulVec x + y ⬝ᵥ A.mulVec y - 2 * (x ⬝ᵥ B.mulVec y) := by
      unfold hermForm3
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, A, B]
      ring
    have hquad : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ),
        (U *ᵥ u) ⬝ᵥ (M *ᵥ (U *ᵥ v)) = u ⬝ᵥ ((Uᵀ * M * U) *ᵥ v) := by
      intro M u v
      symm
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hxAx : x ⬝ᵥ A.mulVec x = lam 0 * ξ0 ^ 2 + lam 1 * ξ1 ^ 2 + lam 2 * ξ2 ^ 2 := by
      rw [show x ⬝ᵥ A.mulVec x = ξ ⬝ᵥ ((Uᵀ * A * U) *ᵥ ξ) from hquad A ξ ξ, hUtAU]
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, ξ]; ring
    have hyAy : y ⬝ᵥ A.mulVec y = lam 0 * η0 ^ 2 + lam 1 * η1 ^ 2 + lam 2 * η2 ^ 2 := by
      rw [show y ⬝ᵥ A.mulVec y = (-η) ⬝ᵥ ((Uᵀ * A * U) *ᵥ (-η)) from hquad A (-η) (-η), hUtAU]
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, η]; ring
    have hxBy : -(x ⬝ᵥ B.mulVec y) =
        b0 * (ξ1 * η2 - ξ2 * η1) + b1 * (ξ2 * η0 - ξ0 * η2) + b2 * (ξ0 * η1 - ξ1 * η0) := by
      have h1 : -(x ⬝ᵥ B.mulVec y) = ξ ⬝ᵥ Bt.mulVec η := by
        dsimp [x, y, Bt]
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
        exact hquad B ξ η
      rw [h1]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ξ, η]
      have hd0 := hBt_diag 0; have hd1 := hBt_diag 1; have hd2 := hBt_diag 2
      have ha10 := hBt_anti 0 1; have ha21 := hBt_anti 1 2; have ha02 := hBt_anti 2 0
      dsimp [b0, b1, b2]
      rw [hd0, hd1, hd2, ha10, ha21, ha02]
      ring
    linarith
  have hlam0 : 0 ≤ lam 0 := by have := hQ_all 1 0 0 0 0 0; linarith
  have hlam1 : 0 ≤ lam 1 := by have := hQ_all 0 0 1 0 0 0; linarith
  have hlam2 : 0 ≤ lam 2 := by have := hQ_all 0 0 0 0 1 0; linarith
  have hlam_sum : lam 0 + lam 1 + lam 2 = 1 := by
    have htA := hA.trace_eq_sum_eigenvalues
    simp [Matrix.trace, Fin.sum_univ_three, A] at htA
    change n1 + n2 + n3 = lam 0 + lam 1 + lam 2 at htA
    linarith
  have hlam_sq : (1 + 2 * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31)) / 3 =
      lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
    have htrAA : (A * A).trace = (Matrix.diagonal lam * Matrix.diagonal lam).trace := by
      rw [hspec]
      calc (U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)).trace
          = (U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ).trace := by
            simp [Matrix.mul_assoc]
        _ = (U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ).trace := by
            rw [hUtU, Matrix.mul_one]
        _ = (Uᵀ * U * (Matrix.diagonal lam * Matrix.diagonal lam)).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = (Matrix.diagonal lam * Matrix.diagonal lam).trace := by
            rw [hUtU, Matrix.one_mul]
    have hL : (A * A).trace = n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 2 * (u12 ^ 2 + u23 ^ 2 + u31 ^ 2) := by
      simp [Matrix.trace, Fin.sum_univ_three, A]
      ring
    have hR : (Matrix.diagonal lam * Matrix.diagonal lam).trace =
        lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
      rw [Matrix.diagonal_mul_diagonal]
      simp [Matrix.trace, Fin.sum_univ_three, sq]
    unfold zI_raw xI_raw
    nlinarith [htrAA, hL, hR, htr]
  have hyI_eq : yI_raw v12 v23 v31 / 3 = b0 ^ 2 + b1 ^ 2 + b2 ^ 2 := by
    have htrBB : (Bt * Bt).trace = (B * B).trace := by
      dsimp [Bt]
      calc (Uᵀ * B * U * (Uᵀ * B * U)).trace
          = (Uᵀ * B * (U * Uᵀ) * B * U).trace := by simp [Matrix.mul_assoc]
        _ = (Uᵀ * B * B * U).trace := by rw [hUUt, Matrix.mul_one]
        _ = (U * Uᵀ * (B * B)).trace := by
            rw [Matrix.trace_mul_cycle]; simp [Matrix.mul_assoc]
        _ = (B * B).trace := by rw [hUUt, Matrix.one_mul]
    have hL : (B * B).trace = -2 * (v12 ^ 2 + v23 ^ 2 + v31 ^ 2) := by
      simp [Matrix.trace, Fin.sum_univ_three, B]
      ring
    have hR : (Bt * Bt).trace = -2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
      have hd0 := hBt_diag 0; have hd1 := hBt_diag 1; have hd2 := hBt_diag 2
      have ha10 := hBt_anti 0 1; have ha21 := hBt_anti 1 2; have ha02 := hBt_anti 2 0
      dsimp [b0, b1, b2]
      rw [hd0, hd1, hd2, ha10, ha21, ha02]; ring
    unfold yI_raw
    linarith
  by_cases h20 : lam 2 ≤ lam 0
  · by_cases h21 : lam 2 ≤ lam 1
    · refine ⟨lam 0, lam 1, lam 2, hlam0, hlam1, hlam2, hlam_sum, hlam_sq, ?_⟩
      rw [hyI_eq]
      exact diag_skew_psd_bound hlam2 h20 h21 hQ_all
    · refine ⟨lam 2, lam 0, lam 1, hlam2, hlam0, hlam1, by linarith, by linarith, ?_⟩
      rw [hyI_eq]
      have hb := diag_skew_psd_bound (b0 := b2) (b1 := b0) (b2 := b1)
        hlam1 (by linarith : lam 1 ≤ lam 2) (by linarith : lam 1 ≤ lam 0)
        fun ξ0 η0 ξ1 η1 ξ2 η2 => by
          have := hQ_all ξ1 η1 ξ2 η2 ξ0 η0; linarith
      linarith
  · by_cases h01 : lam 0 ≤ lam 1
    · refine ⟨lam 1, lam 2, lam 0, hlam1, hlam2, hlam0, by linarith, by linarith, ?_⟩
      rw [hyI_eq]
      have hb := diag_skew_psd_bound (b0 := b1) (b1 := b2) (b2 := b0)
        hlam0 h01 (by linarith : lam 0 ≤ lam 2)
        fun ξ0 η0 ξ1 η1 ξ2 η2 => by
          have := hQ_all ξ2 η2 ξ0 η0 ξ1 η1; linarith
      linarith
    · refine ⟨lam 2, lam 0, lam 1, hlam2, hlam0, hlam1, by linarith, by linarith, ?_⟩
      rw [hyI_eq]
      have hb := diag_skew_psd_bound (b0 := b2) (b1 := b0) (b2 := b1)
        hlam1 (by linarith : lam 1 ≤ lam 2) (by linarith : lam 1 ≤ lam 0)
        fun ξ0 η0 ξ1 η1 ξ2 η2 => by
          have := hQ_all ξ1 η1 ξ2 η2 ξ0 η0; linarith
      linarith

/-! ## 5. `P06-L3(2)`: Full `3 × 3` PSD `S₄` (`δ = 0`) base theorem (`1 < t < 3`) -/

/-- General `3 × 3` PSD trace bound: `z_I + x_I + y_I ≤ 1` whenever `tr G = 1`. -/
theorem P06_L3_trace_bound {n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    zI_raw n1 n2 n3 + xI_raw u12 u23 u31 + yI_raw v12 v23 v31 ≤ 1 := by
  have hid : 1 - (zI_raw n1 n2 n3 + xI_raw u12 u23 u31 + yI_raw v12 v23 v31) =
      3 * ((n1 * n2 - (u12 ^ 2 + v12 ^ 2))
         + (n2 * n3 - (u23 ^ 2 + v23 ^ 2))
         + (n3 * n1 - (u31 ^ 2 + v31 ^ 2))) := by
    unfold zI_raw xI_raw yI_raw
    nlinarith [htr]
  linarith [h.h12, h.h23, h.h31]

/-- General rank-≤3 inequality `1 + 2 z_I + 2 x_I - 2 y_I ≥ 0` for any trace-1 `3 × 3` PSD matrix. -/
theorem P06_L3_LLT_nonneg {n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    0 ≤ 1 + 2 * zI_raw n1 n2 n3 + 2 * xI_raw u12 u23 u31 - 2 * yI_raw v12 v23 v31 := by
  obtain ⟨a1, a2, a3, _, _, _, _, hsq, hy⟩ := h.exists_spectral_eigs htr
  nlinarith [sq_nonneg (a1 - a2), sq_nonneg a3]

/-- `P06-L3(2a)` (`1 < t ≤ 2`): convex combination of the trace bound and `1 + 2 z_I + 2 x_I - 2 y_I ≥ 0`. -/
theorem P06_L3_S4_le_two {t n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (ht1 : 1 < t) (ht2 : t ≤ 2)
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    0 ≤ 1 + (3 * t - 4) * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31) - t * yI_raw v12 v23 v31 := by
  have htrb := P06_L3_trace_bound h htr
  have hllt := P06_L3_LLT_nonneg h htr
  have hid : 1 + (3 * t - 4) * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31) - t * yI_raw v12 v23 v31 =
      (2 - t) * (1 - zI_raw n1 n2 n3 - xI_raw u12 u23 u31 - yI_raw v12 v23 v31)
      + (t - 1) * (1 + 2 * zI_raw n1 n2 n3 + 2 * xI_raw u12 u23 u31 - 2 * yI_raw v12 v23 v31) := by
    ring
  rw [hid]
  nlinarith

/-- `P06-L3(2b)` (`2 < t < 3`): exact root-free quadratic lower bound
`3 (1 - t s₁₂ / 2)² / (3 - t) ≥ 0` valid for every trace-1 `3 × 3` PSD matrix (including rank 3). -/
theorem P06_L3_S4_gt_two {t n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (ht2 : 2 < t) (ht3 : t < 3)
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    0 ≤ 1 + t / (3 - t) * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31) - t * yI_raw v12 v23 v31 := by
  obtain ⟨a1, a2, a3, _, _, _, hsum, hsq, hy⟩ := h.exists_spectral_eigs htr
  let s12 := a1 + a2
  have ha3 : a3 = 1 - s12 := by dsimp [s12]; linarith
  have hy_bound : yI_raw v12 v23 v31 ≤ 3 / 4 * s12 ^ 2 := by
    dsimp [s12]; nlinarith [sq_nonneg (a1 - a2)]
  have hzx_bound : (3 / 2 * s12 - 1) ^ 2 ≤ zI_raw n1 n2 n3 + xI_raw u12 u23 u31 := by
    have h1 : s12 ^ 2 / 2 + (1 - s12) ^ 2 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
      rw [ha3]; dsimp [s12]; nlinarith [sq_nonneg (a1 - a2)]
    nlinarith
  have h3mt : 0 < 3 - t := by linarith
  have hcoeff : 0 < t / (3 - t) := div_pos (by linarith) h3mt
  have hstep : 1 + t / (3 - t) * (3 / 2 * s12 - 1) ^ 2 - t * (3 / 4 * s12 ^ 2) ≤
      1 + t / (3 - t) * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31) - t * yI_raw v12 v23 v31 := by
    nlinarith
  have hid : 1 + t / (3 - t) * (3 / 2 * s12 - 1) ^ 2 - t * (3 / 4 * s12 ^ 2) =
      3 * (1 - t * s12 / 2) ^ 2 / (3 - t) := by
    field_simp; ring
  have hnn : 0 ≤ 3 * (1 - t * s12 / 2) ^ 2 / (3 - t) :=
    div_nonneg (by positivity) (le_of_lt h3mt)
  linarith

/-- Unified `P06-L3(2)` (`S₄` base theorem at `δ = 0`, all `1 < t < 3`, all `3 × 3` PSD
matrices of trace 1 including rank 3): `Fmin_val t 0 z_I P_0 Q_0 ≥ 0`. -/
theorem P06_L3_S4_base {t n1 n2 n3 u12 v12 u23 v23 u31 v31 : ℝ}
    (ht1 : 1 < t) (ht3 : t < 3)
    (h : IsPSD3 n1 n2 n3 u12 v12 u23 v23 u31 v31) (htr : n1 + n2 + n3 = 1) :
    0 ≤ Fmin_val t 0 (zI_raw n1 n2 n3)
      (P_rot 0 u12 v12 u23 v23 u31 v31) (Q_rot 0 u12 v12 u23 v23 u31 v31) := by
  unfold Fmin_val
  rw [sigmaMin_zero, P_rot_zero, Q_rot_zero]
  have hcomb : 1 + lambda3 t * zI_raw n1 n2 n3 + lambda3 t * xI_raw u12 u23 u31
      - t * yI_raw v12 v23 v31 =
      1 + lambda3 t * (zI_raw n1 n2 n3 + xI_raw u12 u23 u31) - t * yI_raw v12 v23 v31 := by
    ring
  rw [hcomb]
  unfold lambda3
  split_ifs with ht2
  · exact P06_L3_S4_le_two ht1 ht2 h htr
  · exact P06_L3_S4_gt_two (lt_of_not_ge ht2) ht3 h htr

/-- Corollary of `P06-L3(2)` for any `Vec3C` triple (`G = L† L`, rank `≤ 3`) with unit trace. -/
theorem P06_L3_S4_base_vec3C {t : ℝ} (ht1 : 1 < t) (ht3 : t < 3) (x y z : Vec3C)
    (htr : re3 x x + re3 y y + re3 z z = 1) :
    0 ≤ Fmin_val t 0 (zI_raw (re3 x x) (re3 y y) (re3 z z))
      (P_rot 0 (re3 x y) (im3 x y) (re3 y z) (im3 y z) (re3 z x) (im3 z x))
      (Q_rot 0 (re3 x y) (im3 x y) (re3 y z) (im3 y z) (re3 z x) (im3 z x)) :=
  P06_L3_S4_base ht1 ht3 (vec3C_isPSD3 x y z) htr

/-- Corollary of `P06-L3(2)` for any nonzero physical `Doublet` triple `(u, v, w)`. -/
theorem P06_L3_S4_base_doublet {t : ℝ} (ht1 : 1 < t) (ht3 : t < 3) (u v w : Doublet)
    (hN : 0 < gramTrace u v w) :
    let N := gramTrace u v w
    0 ≤ Fmin_val t 0 (zI_raw (re u u / N) (re v v / N) (re w w / N))
      (P_rot 0 (re u v / N) (im u v / N) (re v w / N) (im v w / N) (re w u / N) (im w u / N))
      (Q_rot 0 (re u v / N) (im u v / N) (re v w / N) (im v w / N) (re w u / N) (im w u / N)) := by
  dsimp only
  have hinv : 0 ≤ (gramTrace u v w)⁻¹ := le_of_lt (inv_pos.mpr hN)
  have hpsd := (doublet_isPSD3 u v w).scale hinv
  have htr : re u u / gramTrace u v w + re v v / gramTrace u v w + re w w / gramTrace u v w = 1 := by
    have hne : gramTrace u v w ≠ 0 := ne_of_gt hN
    unfold gramTrace at hne ⊢
    field_simp
  have hpsd' : IsPSD3 (re u u / gramTrace u v w) (re v v / gramTrace u v w)
      (re w w / gramTrace u v w) (re u v / gramTrace u v w) (im u v / gramTrace u v w)
      (re v w / gramTrace u v w) (im v w / gramTrace u v w) (re w u / gramTrace u v w)
      (im w u / gramTrace u v w) := by
    simpa only [div_eq_inv_mul] using hpsd
  exact P06_L3_S4_base ht1 ht3 hpsd' htr

/-- Seamless bridge to `P06d` (`E₃` correlation elliptope): for any `n₁, n₂, n₃ ≥ 0` and
`Z ∈ E₃` parameterized by `0 ≤ r_k ≤ 1` and `det(Z) ≥ 0`, `G = D^{1/2} Z D^{1/2}` satisfies `IsPSD3`. -/
theorem elliptope_scale_isPSD3 {n1 n2 n3 r1 r2 r3 φ1 φ2 φ3 : ℝ}
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hn3 : 0 ≤ n3)
    (hr1 : 0 ≤ r1) (hr1' : r1 ≤ 1) (hr2 : 0 ≤ r2) (hr2' : r2 ≤ 1)
    (hr3 : 0 ≤ r3) (hr3' : r3 ≤ 1)
    (hdetZ : 0 ≤ 1 + 2 * r1 * r2 * r3 * Real.cos (φ1 + φ2 + φ3) - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2)) :
    IsPSD3 n1 n2 n3
      (Real.sqrt (n1 * n2) * r3 * Real.cos φ3) (Real.sqrt (n1 * n2) * r3 * Real.sin φ3)
      (Real.sqrt (n2 * n3) * r1 * Real.cos φ1) (Real.sqrt (n2 * n3) * r1 * Real.sin φ1)
      (Real.sqrt (n3 * n1) * r2 * Real.cos φ2) (Real.sqrt (n3 * n1) * r2 * Real.sin φ2) := by
  have hsq12 : (Real.sqrt (n1 * n2)) ^ 2 = n1 * n2 := Real.sq_sqrt (mul_nonneg hn1 hn2)
  have hsq23 : (Real.sqrt (n2 * n3)) ^ 2 = n2 * n3 := Real.sq_sqrt (mul_nonneg hn2 hn3)
  have hsq31 : (Real.sqrt (n3 * n1)) ^ 2 = n3 * n1 := Real.sq_sqrt (mul_nonneg hn3 hn1)
  have hcs1 := Real.sin_sq_add_cos_sq φ1
  have hcs2 := Real.sin_sq_add_cos_sq φ2
  have hcs3 := Real.sin_sq_add_cos_sq φ3
  have hprod_sqrt :
      Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1) = n1 * n2 * n3 := by
    have hnn1 : 0 ≤ n1 * n2 * n3 := mul_nonneg (mul_nonneg hn1 hn2) hn3
    have hnn2 : 0 ≤ Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1) := by
      positivity
    have hsq_eq : (Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1)) ^ 2 =
        (n1 * n2 * n3) ^ 2 := by
      calc (Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1)) ^ 2
          = (Real.sqrt (n1 * n2)) ^ 2 * (Real.sqrt (n2 * n3)) ^ 2 * (Real.sqrt (n3 * n1)) ^ 2 := by
            ring
        _ = (n1 * n2) * (n2 * n3) * (n3 * n1) := by rw [hsq12, hsq23, hsq31]
        _ = (n1 * n2 * n3) ^ 2 := by ring
    nlinarith
  have hcos_sum : Real.cos (φ1 + φ2 + φ3) =
      (Real.cos φ3 * Real.cos φ1 - Real.sin φ3 * Real.sin φ1) * Real.cos φ2
      - (Real.cos φ3 * Real.sin φ1 + Real.sin φ3 * Real.cos φ1) * Real.sin φ2 := by
    have h1 : φ1 + φ2 + φ3 = (φ3 + φ1) + φ2 := by ring
    rw [h1, Real.cos_add, Real.cos_add, Real.sin_add]; ring
  refine ⟨hn1, hn2, hn3, ?_, ?_, ?_, ?_⟩
  · have h12 : (Real.sqrt (n1 * n2) * r3 * Real.cos φ3) ^ 2 +
        (Real.sqrt (n1 * n2) * r3 * Real.sin φ3) ^ 2 = n1 * n2 * r3 ^ 2 := by
      calc _ = (Real.sqrt (n1 * n2)) ^ 2 * r3 ^ 2 * (Real.sin φ3 ^ 2 + Real.cos φ3 ^ 2) := by ring
        _ = n1 * n2 * r3 ^ 2 := by rw [hsq12, hcs3, mul_one]
    rw [h12]
    have hr3sq : r3 ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hn1 hn2]
  · have h23 : (Real.sqrt (n2 * n3) * r1 * Real.cos φ1) ^ 2 +
        (Real.sqrt (n2 * n3) * r1 * Real.sin φ1) ^ 2 = n2 * n3 * r1 ^ 2 := by
      calc _ = (Real.sqrt (n2 * n3)) ^ 2 * r1 ^ 2 * (Real.sin φ1 ^ 2 + Real.cos φ1 ^ 2) := by ring
        _ = n2 * n3 * r1 ^ 2 := by rw [hsq23, hcs1, mul_one]
    rw [h23]
    have hr1sq : r1 ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hn2 hn3]
  · have h31 : (Real.sqrt (n3 * n1) * r2 * Real.cos φ2) ^ 2 +
        (Real.sqrt (n3 * n1) * r2 * Real.sin φ2) ^ 2 = n3 * n1 * r2 ^ 2 := by
      calc _ = (Real.sqrt (n3 * n1)) ^ 2 * r2 ^ 2 * (Real.sin φ2 ^ 2 + Real.cos φ2 ^ 2) := by ring
        _ = n3 * n1 * r2 ^ 2 := by rw [hsq31, hcs2, mul_one]
    rw [h31]
    have hr2sq : r2 ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hn3 hn1]
  · have hdet_eq : det3 n1 n2 n3
        (Real.sqrt (n1 * n2) * r3 * Real.cos φ3) (Real.sqrt (n1 * n2) * r3 * Real.sin φ3)
        (Real.sqrt (n2 * n3) * r1 * Real.cos φ1) (Real.sqrt (n2 * n3) * r1 * Real.sin φ1)
        (Real.sqrt (n3 * n1) * r2 * Real.cos φ2) (Real.sqrt (n3 * n1) * r2 * Real.sin φ2) =
        n1 * n2 * n3 *
          (1 + 2 * r1 * r2 * r3 * Real.cos (φ1 + φ2 + φ3) - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2)) := by
      unfold det3
      rw [hcos_sum]
      have ha1 : (Real.sqrt (n2 * n3) * r1 * Real.cos φ1) ^ 2 +
          (Real.sqrt (n2 * n3) * r1 * Real.sin φ1) ^ 2 = n2 * n3 * r1 ^ 2 := by
        calc _ = (Real.sqrt (n2 * n3)) ^ 2 * r1 ^ 2 * (Real.sin φ1 ^ 2 + Real.cos φ1 ^ 2) := by ring
          _ = n2 * n3 * r1 ^ 2 := by rw [hsq23, hcs1, mul_one]
      have ha2 : (Real.sqrt (n3 * n1) * r2 * Real.cos φ2) ^ 2 +
          (Real.sqrt (n3 * n1) * r2 * Real.sin φ2) ^ 2 = n3 * n1 * r2 ^ 2 := by
        calc _ = (Real.sqrt (n3 * n1)) ^ 2 * r2 ^ 2 * (Real.sin φ2 ^ 2 + Real.cos φ2 ^ 2) := by ring
          _ = n3 * n1 * r2 ^ 2 := by rw [hsq31, hcs2, mul_one]
      have ha3 : (Real.sqrt (n1 * n2) * r3 * Real.cos φ3) ^ 2 +
          (Real.sqrt (n1 * n2) * r3 * Real.sin φ3) ^ 2 = n1 * n2 * r3 ^ 2 := by
        calc _ = (Real.sqrt (n1 * n2)) ^ 2 * r3 ^ 2 * (Real.sin φ3 ^ 2 + Real.cos φ3 ^ 2) := by ring
          _ = n1 * n2 * r3 ^ 2 := by rw [hsq12, hcs3, mul_one]
      rw [ha1, ha2, ha3]
      have hcross :
          ((Real.sqrt (n1 * n2) * r3 * Real.cos φ3 * (Real.sqrt (n2 * n3) * r1 * Real.cos φ1) -
            Real.sqrt (n1 * n2) * r3 * Real.sin φ3 * (Real.sqrt (n2 * n3) * r1 * Real.sin φ1)) *
            (Real.sqrt (n3 * n1) * r2 * Real.cos φ2) -
           (Real.sqrt (n1 * n2) * r3 * Real.cos φ3 * (Real.sqrt (n2 * n3) * r1 * Real.sin φ1) +
            Real.sqrt (n1 * n2) * r3 * Real.sin φ3 * (Real.sqrt (n2 * n3) * r1 * Real.cos φ1)) *
            (Real.sqrt (n3 * n1) * r2 * Real.sin φ2)) =
          (Real.sqrt (n1 * n2) * Real.sqrt (n2 * n3) * Real.sqrt (n3 * n1)) * (r1 * r2 * r3) *
            ((Real.cos φ3 * Real.cos φ1 - Real.sin φ3 * Real.sin φ1) * Real.cos φ2 -
             (Real.cos φ3 * Real.sin φ1 + Real.sin φ3 * Real.cos φ1) * Real.sin φ2) := by
        ring
      rw [hcross, hprod_sqrt]
      ring
    rw [hdet_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg hn1 hn2) hn3) hdetZ

#print axioms A4Proof.vec3C_isPSD3
#print axioms A4Proof.doublet_isPSD3
#print axioms A4Proof.vec3C_LLT_identity
#print axioms A4Proof.vec3C_LLT_nonneg
#print axioms A4Proof.P06_L3_degenerate_strong
#print axioms A4Proof.P06_L3_degenerate_Fmin
#print axioms A4Proof.IsPSD3.hermForm3_nonneg
#print axioms A4Proof.IsPSD3.exists_spectral_eigs
#print axioms A4Proof.P06_L3_trace_bound
#print axioms A4Proof.P06_L3_LLT_nonneg
#print axioms A4Proof.P06_L3_S4_le_two
#print axioms A4Proof.P06_L3_S4_gt_two
#print axioms A4Proof.P06_L3_S4_base
#print axioms A4Proof.P06_L3_S4_base_vec3C
#print axioms A4Proof.P06_L3_S4_base_doublet
#print axioms A4Proof.elliptope_scale_isPSD3

end A4Proof
