import A4Proof.Core
import A4Proof.MainGoal
import A4Proof.Proof01_Foundation
import A4Proof.Proof04_ConcaveReduction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Algebraic proof of neutral sufficiency

The four neutral inequalities of Buskin and Ivanov (arXiv:2104.11428) imply positivity or vanishing on the neutral subspace. The proof uses a Fourier sum of squares and principal-minor bounds for a Hermitian quadratic form.
-/

namespace A4Proof

/-! ## 1. Buskin–Ivanov parameter dictionary and `(43a)–(43d)` alignment (`P07-L1`) -/

private noncomputable def biA (l : Couplings) : ℝ := (l.l0 + l.l3) / 3

private noncomputable def biB (l : Couplings) : ℝ :=
  (4 * l.l0 - 2 * l.l3 + 3 * (l.l1 + l.l2)) / 12

private noncomputable def biAtilde (l : Couplings) : ℝ := biA l - biB l

private noncomputable def biDr (l : Couplings) : ℝ := (l.l1 - l.l2) / 4

private noncomputable def biDi (l : Couplings) : ℝ := -l.l4 / 4

private noncomputable def biDabs (l : Couplings) : ℝ := radius l / 4

private noncomputable def biLam0 (l : Couplings) : ℝ := biAtilde l + 2 * biDr l

private noncomputable def biLam1 (l : Couplings) : ℝ :=
  biAtilde l - biDr l - Real.sqrt 3 * biDi l

private noncomputable def biLam2 (l : Couplings) : ℝ :=
  biAtilde l - biDr l + Real.sqrt 3 * biDi l

private lemma biDabs_nonneg (l : Couplings) : 0 ≤ biDabs l := by
  unfold biDabs
  linarith [radius_nonneg l]

private lemma biDabs_sq (l : Couplings) :
    (biDabs l) ^ 2 = (biDr l) ^ 2 + (biDi l) ^ 2 := by
  unfold biDabs biDr biDi
  have hs := radius_sq l
  linear_combination hs / 16

private lemma biA_nonneg (l : Couplings) (ha : cond43a l) : 0 ≤ biA l := by
  unfold biA cond43a at *
  linarith

private lemma biAB_sub_d_nonneg (l : Couplings) (hd : cond43d l) :
    0 ≤ biA l + biB l - biDabs l := by
  unfold biA biB biDabs cond43d at *
  linarith

private lemma biLam0_add_3b_nonneg (l : Couplings) (hb : cond43b l) :
    0 ≤ biLam0 l + 3 * biB l := by
  unfold biLam0 biAtilde biA biB biDr cond43b at *
  linarith

private lemma biLam1_add_3b_nonneg (l : Couplings) (hc : cond43c l) :
    0 ≤ biLam1 l + 3 * biB l := by
  unfold biLam1 biAtilde biA biB biDr biDi cond43c at *
  have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have habs : -l.l4 ≤ |l.l4| := neg_le_abs l.l4
  nlinarith

private lemma biLam2_add_3b_nonneg (l : Couplings) (hc : cond43c l) :
    0 ≤ biLam2 l + 3 * biB l := by
  unfold biLam2 biAtilde biA biB biDr biDi cond43c at *
  have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have habs : l.l4 ≤ |l.l4| := le_abs_self l.l4
  nlinarith

/-- Neutral potential written in terms of squared complex components `z_k = (z_kr, z_ki) = φ_k²`. -/
private noncomputable def biV4 (l : Couplings)
    (z1r z1i z2r z2i z3r z3i n1 n2 n3 : ℝ) : ℝ :=
  let Sr := (z1r * z2r + z1i * z2i) + (z2r * z3r + z2i * z3i) + (z3r * z1r + z3i * z1i)
  let Si := (z1r * z2i - z1i * z2r) + (z2r * z3i - z2i * z3r) + (z3r * z1i - z3i * z1r)
  biAtilde l * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) + 2 * (biDr l * Sr - biDi l * Si)
    + biB l * (n1 + n2 + n3) ^ 2

private lemma potential_eq_biV4 (l : Couplings) {u v w : Doublet} (hN : IsNeutral u v w) :
    potential l u v w =
      biV4 l (u.a ^ 2 - u.b ^ 2) (2 * u.a * u.b)
             (v.a ^ 2 - v.b ^ 2) (2 * v.a * v.b)
             (w.a ^ 2 - w.b ^ 2) (2 * w.a * w.b)
             (u.a ^ 2 + u.b ^ 2) (v.a ^ 2 + v.b ^ 2) (w.a ^ 2 + w.b ^ 2) := by
  rcases hN with ⟨huc, hud, hvc, hvd, hwc, hwd⟩
  unfold potential edge re im biV4 biAtilde biA biB biDr biDi
  simp only [huc, hud, hvc, hvd, hwc, hwd]
  ring

/-! ## 2. Branch `b ≤ 0`: explicit discrete Fourier sum-of-squares (`P07-L2`) -/

private lemma biV4_nonneg_of_b_nonpos (l : Couplings)
    (hb : cond43b l) (hc : cond43c l) (hble : biB l ≤ 0)
    (z1r z1i z2r z2i z3r z3i n1 n2 n3 : ℝ)
    (hn1 : z1r ^ 2 + z1i ^ 2 = n1 ^ 2)
    (hn2 : z2r ^ 2 + z2i ^ 2 = n2 ^ 2)
    (hn3 : z3r ^ 2 + z3i ^ 2 = n3 ^ 2) :
    0 ≤ biV4 l z1r z1i z2r z2i z3r z3i n1 n2 n3 := by
  set s3 := Real.sqrt 3
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let P0 : ℝ := (z1r + z2r + z3r) ^ 2 + (z1i + z2i + z3i) ^ 2
  let P1 : ℝ :=
    (z1r - z2r / 2 + s3 / 2 * z2i - z3r / 2 - s3 / 2 * z3i) ^ 2 +
    (z1i - z2i / 2 - s3 / 2 * z2r - z3i / 2 + s3 / 2 * z3r) ^ 2
  let P2 : ℝ :=
    (z1r - z2r / 2 - s3 / 2 * z2i - z3r / 2 + s3 / 2 * z3i) ^ 2 +
    (z1i - z2i / 2 + s3 / 2 * z2r - z3i / 2 - s3 / 2 * z3r) ^ 2
  have hP0 : 0 ≤ P0 := by positivity
  have hP1 : 0 ≤ P1 := by positivity
  have hP2 : 0 ≤ P2 := by positivity
  have hL0 : 0 ≤ biLam0 l + 3 * biB l := biLam0_add_3b_nonneg l hb
  have hL1 : 0 ≤ biLam1 l + 3 * biB l := biLam1_add_3b_nonneg l hc
  have hL2 : 0 ≤ biLam2 l + 3 * biB l := biLam2_add_3b_nonneg l hc
  have hstep1 :
      biV4 l z1r z1i z2r z2i z3r z3i n1 n2 n3 -
        (biAtilde l + 3 * biB l) * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) -
        2 * (biDr l * ((z1r * z2r + z1i * z2i) + (z2r * z3r + z2i * z3i) +
              (z3r * z1r + z3i * z1i)) -
             biDi l * ((z1r * z2i - z1i * z2r) + (z2r * z3i - z2i * z3r) +
              (z3r * z1i - z3i * z1r))) =
      (-biB l) * ((n1 - n2) ^ 2 + (n2 - n3) ^ 2 + (n3 - n1) ^ 2) := by
    unfold biV4
    ring
  have hfourier :
      (biAtilde l + 3 * biB l) * (z1r ^ 2 + z1i ^ 2 + z2r ^ 2 + z2i ^ 2 + z3r ^ 2 + z3i ^ 2) +
        2 * (biDr l * ((z1r * z2r + z1i * z2i) + (z2r * z3r + z2i * z3i) +
              (z3r * z1r + z3i * z1i)) -
             biDi l * ((z1r * z2i - z1i * z2r) + (z2r * z3i - z2i * z3r) +
              (z3r * z1i - z3i * z1r))) =
      ((biLam0 l + 3 * biB l) * P0 + (biLam1 l + 3 * biB l) * P1 +
        (biLam2 l + 3 * biB l) * P2) / 3 := by
    dsimp only [P0, P1, P2]
    unfold biLam0 biLam1 biLam2
    change _ = ((biAtilde l + 2 * biDr l + 3 * biB l) * _ +
      (biAtilde l - biDr l - s3 * biDi l + 3 * biB l) * _ +
      (biAtilde l - biDr l + s3 * biDi l + 3 * biB l) * _) / 3
    linear_combination
      -(biAtilde l - biDr l + 3 * biB l) *
        ((z2i - z3i) ^ 2 + (z2r - z3r) ^ 2) / 6 * hs3
      + biDi l * ((z1r * z2i - z1i * z2r) + (z2r * z3i - z2i * z3r) +
        (z3r * z1i - z3i * z1r)) * (2 / 3) * hs3
  have hsum_nn : 0 ≤ ((biLam0 l + 3 * biB l) * P0 + (biLam1 l + 3 * biB l) * P1 +
      (biLam2 l + 3 * biB l) * P2) / 3 := by
    positivity
  have hdiff_nn : 0 ≤ (-biB l) * ((n1 - n2) ^ 2 + (n2 - n3) ^ 2 + (n3 - n1) ^ 2) := by
    have hnb : 0 ≤ -biB l := by linarith
    positivity
  have hn_sum : z1r ^ 2 + z1i ^ 2 + z2r ^ 2 + z2i ^ 2 + z3r ^ 2 + z3i ^ 2 =
      n1 ^ 2 + n2 ^ 2 + n3 ^ 2 := by linarith
  rw [hn_sum] at hfourier
  linarith

/-! ## 3. Pure real `3 × 3` Hermitian Schur complement & Cholesky closure (`P07-L5`) -/

private def herm3Form
    (m11 m22 m33 m12r m12i m13r m13i m23r m23i
     w1r w1i w2r w2i w3r w3i : ℝ) : ℝ :=
  m11 * (w1r ^ 2 + w1i ^ 2) + m22 * (w2r ^ 2 + w2i ^ 2) + m33 * (w3r ^ 2 + w3i ^ 2)
  + 2 * (m12r * (w1r * w2r + w1i * w2i) - m12i * (w1r * w2i - w1i * w2r))
  + 2 * (m13r * (w1r * w3r + w1i * w3i) - m13i * (w1r * w3i - w1i * w3r))
  + 2 * (m23r * (w2r * w3r + w2i * w3i) - m23i * (w2r * w3i - w2i * w3r))

private def herm3Det
    (m11 m22 m33 m12r m12i m13r m13i m23r m23i : ℝ) : ℝ :=
  m11 * m22 * m33
  + 2 * ((m12r * m23r - m12i * m23i) * m13r + (m12r * m23i + m12i * m23r) * m13i)
  - m11 * (m23r ^ 2 + m23i ^ 2)
  - m22 * (m13r ^ 2 + m13i ^ 2)
  - m33 * (m12r ^ 2 + m12i ^ 2)

private lemma herm3Form_nonneg
    {m11 m22 m33 m12r m12i m13r m13i m23r m23i : ℝ}
    (hm11 : 0 < m11)
    (hD12 : 0 ≤ m11 * m22 - (m12r ^ 2 + m12i ^ 2))
    (hD13 : 0 ≤ m11 * m33 - (m13r ^ 2 + m13i ^ 2))
    (hdet : 0 ≤ herm3Det m11 m22 m33 m12r m12i m13r m13i m23r m23i)
    (w1r w1i w2r w2i w3r w3i : ℝ) :
    0 ≤ herm3Form m11 m22 m33 m12r m12i m13r m13i m23r m23i w1r w1i w2r w2i w3r w3i := by
  set D12 := m11 * m22 - (m12r ^ 2 + m12i ^ 2)
  set D13 := m11 * m33 - (m13r ^ 2 + m13i ^ 2)
  set cr := m11 * m23r - (m12r * m13r + m12i * m13i)
  set ci := m11 * m23i - (m12r * m13i - m12i * m13r)
  set t1r := m11 * w1r + (m12r * w2r - m12i * w2i) + (m13r * w3r - m13i * w3i)
  set t1i := m11 * w1i + (m12r * w2i + m12i * w2r) + (m13r * w3i + m13i * w3r)
  set t2r := D12 * w2r + (cr * w3r - ci * w3i)
  set t2i := D12 * w2i + (cr * w3i + ci * w3r)
  have hschur1 :
      m11 * herm3Form m11 m22 m33 m12r m12i m13r m13i m23r m23i w1r w1i w2r w2i w3r w3i =
        (t1r ^ 2 + t1i ^ 2) + D12 * (w2r ^ 2 + w2i ^ 2)
        + 2 * (cr * (w2r * w3r + w2i * w3i) - ci * (w2r * w3i - w2i * w3r))
        + D13 * (w3r ^ 2 + w3i ^ 2) := by
    unfold herm3Form
    dsimp only [D12, D13, cr, ci, t1r, t1i]
    ring
  have hjacobi : D12 * D13 - (cr ^ 2 + ci ^ 2) =
      m11 * herm3Det m11 m22 m33 m12r m12i m13r m13i m23r m23i := by
    unfold herm3Det
    dsimp only [D12, D13, cr, ci]
    ring
  have hcholesky :
      m11 * D12 * herm3Form m11 m22 m33 m12r m12i m13r m13i m23r m23i w1r w1i w2r w2i w3r w3i =
        D12 * (t1r ^ 2 + t1i ^ 2) + (t2r ^ 2 + t2i ^ 2)
        + m11 * herm3Det m11 m22 m33 m12r m12i m13r m13i m23r m23i * (w3r ^ 2 + w3i ^ 2) := by
    have hstep :
        D12 * (D12 * (w2r ^ 2 + w2i ^ 2)
          + 2 * (cr * (w2r * w3r + w2i * w3i) - ci * (w2r * w3i - w2i * w3r))
          + D13 * (w3r ^ 2 + w3i ^ 2)) =
        (t2r ^ 2 + t2i ^ 2) + (D12 * D13 - (cr ^ 2 + ci ^ 2)) * (w3r ^ 2 + w3i ^ 2) := by
      dsimp only [t2r, t2i]
      ring
    linear_combination D12 * hschur1 + hstep + (w3r ^ 2 + w3i ^ 2) * hjacobi
  by_cases hD12z : D12 = 0
  · have hsum0 : -(cr ^ 2 + ci ^ 2) =
        m11 * herm3Det m11 m22 m33 m12r m12i m13r m13i m23r m23i := by
      rw [hD12z, zero_mul, zero_sub] at hjacobi
      exact hjacobi
    have hmul_nn : 0 ≤ m11 * herm3Det m11 m22 m33 m12r m12i m13r m13i m23r m23i :=
      mul_nonneg (le_of_lt hm11) hdet
    have hcr0 : cr = 0 := by nlinarith only [hsum0, hmul_nn, sq_nonneg cr, sq_nonneg ci]
    have hci0 : ci = 0 := by nlinarith only [hsum0, hmul_nn, sq_nonneg cr, sq_nonneg ci]
    rw [hD12z, hcr0, hci0] at hschur1
    have hrhs : 0 ≤ (t1r ^ 2 + t1i ^ 2) + D13 * (w3r ^ 2 + w3i ^ 2) := by positivity
    have hmq : 0 ≤ m11 * herm3Form m11 m22 m33 m12r m12i m13r m13i m23r m23i
        w1r w1i w2r w2i w3r w3i := by linarith only [hschur1, hrhs]
    exact nonneg_of_mul_nonneg_right hmq hm11
  · have hD12p : 0 < D12 := lt_of_le_of_ne hD12 (Ne.symm hD12z)
    have hrhs : 0 ≤ D12 * (t1r ^ 2 + t1i ^ 2) + (t2r ^ 2 + t2i ^ 2)
        + m11 * herm3Det m11 m22 m33 m12r m12i m13r m13i m23r m23i * (w3r ^ 2 + w3i ^ 2) := by
      positivity
    have hprod : 0 < m11 * D12 := mul_pos hm11 hD12p
    have hmq : 0 ≤ (m11 * D12) * herm3Form m11 m22 m33 m12r m12i m13r m13i m23r m23i
        w1r w1i w2r w2i w3r w3i := by linarith only [hcholesky, hrhs]
    exact nonneg_of_mul_nonneg_right hmq hprod

/-! ## 4. Principal minors & Schur cubic convex decomposition (`P07-L4`) -/

private lemma schur_cubic_ordered {p q r : ℝ} (hr : 0 ≤ r) (hqr : r ≤ q) (hpq : q ≤ p) :
    0 ≤ p * (p - q) * (p - r) + q * (q - r) * (q - p) + r * (r - p) * (r - q) := by
  have hid :
      p * (p - q) * (p - r) + q * (q - r) * (q - p) + r * (r - p) * (r - q) =
        (p - q) ^ 2 * (p + q - r) + r * (p - r) * (q - r) := by ring
  rw [hid]
  have h1 : 0 ≤ p + q - r := by linarith
  have h2 : 0 ≤ p - r := by linarith
  have h3 : 0 ≤ q - r := by linarith
  positivity

private lemma schur_cubic_nonneg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    0 ≤ x * (x - y) * (x - s) + y * (y - s) * (y - x) + s * (s - x) * (s - y) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y s with hys | hsy
    · have := schur_cubic_ordered hx hxy hys; linarith
    · rcases le_total x s with hxs | hsx
      · have := schur_cubic_ordered hx hxs hsy; linarith
      · have := schur_cubic_ordered hs hsx hxy; linarith
  · rcases le_total x s with hxs | hsx
    · have := schur_cubic_ordered hy hyx hxs; linarith
    · rcases le_total y s with hys | hsy
      · have := schur_cubic_ordered hy hys hsx; linarith
      · have := schur_cubic_ordered hs hsy hyx; linarith

/-- Nonnegativity of `2 × 2` principal minor `(b + ã x)(b + ã y) - |d|² x y` on the simplex. -/
private lemma biM_minor2_nonneg (l : Couplings)
    (ha : cond43a l) (hd : cond43d l) (hbpos : 0 < biB l)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy1 : x + y ≤ 1) :
    0 ≤ (biB l + biAtilde l * x) * (biB l + biAtilde l * y) -
        ((biDr l) ^ 2 + (biDi l) ^ 2) * (x * y) := by
  have hA : 0 ≤ biA l := biA_nonneg l ha
  have hABd : 0 ≤ biA l + biB l - biDabs l := biAB_sub_d_nonneg l hd
  have hDnn : 0 ≤ biDabs l := biDabs_nonneg l
  have hDsq : (biDabs l) ^ 2 = (biDr l) ^ 2 + (biDi l) ^ 2 := biDabs_sq l
  set u := x + y
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  have hcoef : (biB l + biAtilde l * x) * (biB l + biAtilde l * y) -
      ((biDr l) ^ 2 + (biDi l) ^ 2) * (x * y) =
      (biB l) ^ 2 + biB l * biAtilde l * u + ((biAtilde l) ^ 2 - (biDabs l) ^ 2) * (x * y) := by
    linear_combination (x * y) * hDsq
  rw [hcoef]
  by_cases hsign : 0 ≤ (biAtilde l) ^ 2 - (biDabs l) ^ 2
  · have hxy0 : 0 ≤ x * y := mul_nonneg hx hy
    have hlin : (biB l) ^ 2 + biB l * biAtilde l * u =
        biB l * (biB l * (1 - u) + biA l * u) := by
      unfold biAtilde; ring
    have hlin_nn : 0 ≤ biB l * (biB l * (1 - u) + biA l * u) := by positivity
    nlinarith
  · have hneg : (biAtilde l) ^ 2 - (biDabs l) ^ 2 < 0 := not_le.mp hsign
    have hamgm : 4 * (x * y) ≤ u ^ 2 := by
      dsimp only [u]; nlinarith [sq_nonneg (x - y)]
    have hstep : (biB l) ^ 2 + biB l * biAtilde l * u +
        ((biAtilde l) ^ 2 - (biDabs l) ^ 2) * (u ^ 2 / 4) ≤
        (biB l) ^ 2 + biB l * biAtilde l * u +
        ((biAtilde l) ^ 2 - (biDabs l) ^ 2) * (x * y) := by
      nlinarith
    have hfac : (biB l) ^ 2 + biB l * biAtilde l * u +
        ((biAtilde l) ^ 2 - (biDabs l) ^ 2) * (u ^ 2 / 4) =
        (biB l * (1 - u) + (biA l + biB l - biDabs l) / 2 * u) *
        (biB l * (1 - u) + (biA l + biB l + biDabs l) / 2 * u) := by
      unfold biAtilde; ring
    have hfac_nn : 0 ≤ (biB l * (1 - u) + (biA l + biB l - biDabs l) / 2 * u) *
        (biB l * (1 - u) + (biA l + biB l + biDabs l) / 2 * u) := by
      have hABd_plus : 0 ≤ biA l + biB l + biDabs l := by linarith
      positivity
    linarith

/-- Nonnegativity of `det M(x, y, s)` on the simplex via Schur's cubic convex decomposition. -/
private lemma biM_det_nonneg (l : Couplings)
    (ha : cond43a l) (hb : cond43b l) (hc : cond43c l) (hd : cond43d l)
    (hbpos : 0 < biB l)
    {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hsum : x + y + s = 1) :
    0 ≤ herm3Det
      (biB l + biAtilde l * x) (biB l + biAtilde l * y) (biB l + biAtilde l * s)
      (biDr l * Real.sqrt x * Real.sqrt y) (biDi l * Real.sqrt x * Real.sqrt y)
      (biDr l * Real.sqrt x * Real.sqrt s) (-biDi l * Real.sqrt x * Real.sqrt s)
      (biDr l * Real.sqrt y * Real.sqrt s) (biDi l * Real.sqrt y * Real.sqrt s) := by
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hDsq : (biDabs l) ^ 2 = (biDr l) ^ 2 + (biDi l) ^ 2 := biDabs_sq l
  set e2 := x * y + y * s + s * x
  set e3 := x * y * s
  set w0 := 1 - 4 * e2 + 9 * e3
  set w1 := 4 * (e2 - 9 * e3)
  set w2 := 27 * e3
  set P0s := (biB l) ^ 2 * biA l
  set P1s := biB l / 4 * (biA l + biB l - biDabs l) * (biA l + biB l + biDabs l)
  set P2s := (biLam0 l + 3 * biB l) * (biLam1 l + 3 * biB l) * (biLam2 l + 3 * biB l) / 27
  have hdet_poly :
      herm3Det
        (biB l + biAtilde l * x) (biB l + biAtilde l * y) (biB l + biAtilde l * s)
        (biDr l * Real.sqrt x * Real.sqrt y) (biDi l * Real.sqrt x * Real.sqrt y)
        (biDr l * Real.sqrt x * Real.sqrt s) (-biDi l * Real.sqrt x * Real.sqrt s)
        (biDr l * Real.sqrt y * Real.sqrt s) (biDi l * Real.sqrt y * Real.sqrt s) =
      (biB l) ^ 3 + biAtilde l * (biB l) ^ 2
      + ((biAtilde l) ^ 2 - (biDabs l) ^ 2) * biB l * e2
      + ((biAtilde l) ^ 3 - 3 * biAtilde l * (biDabs l) ^ 2
          + 2 * ((biDr l) ^ 3 - 3 * biDr l * (biDi l) ^ 2)) * e3 := by
    unfold herm3Det
    dsimp only [e2, e3]
    have hxys : (Real.sqrt x ^ 2) * (Real.sqrt y ^ 2) * (Real.sqrt s ^ 2) = x * y * s := by
      rw [hsqx, hsqy, hsqs]
    have hxy_sq : Real.sqrt x ^ 2 * Real.sqrt y ^ 2 = x * y := by rw [hsqx, hsqy]
    have hys_sq : Real.sqrt y ^ 2 * Real.sqrt s ^ 2 = y * s := by rw [hsqy, hsqs]
    have hsx_sq : Real.sqrt x ^ 2 * Real.sqrt s ^ 2 = x * s := by rw [hsqx, hsqs]
    linear_combination
      biAtilde l * (biB l) ^ 2 * hsum
      + 2 * ((biDr l) ^ 3 - 3 * biDr l * (biDi l) ^ 2) * hxys
      - (biB l + biAtilde l * x) * ((biDr l) ^ 2 + (biDi l) ^ 2) * hys_sq
      - (biB l + biAtilde l * y) * ((biDr l) ^ 2 + (biDi l) ^ 2) * hsx_sq
      - (biB l + biAtilde l * s) * ((biDr l) ^ 2 + (biDi l) ^ 2) * hxy_sq
      + (biB l * (x * y + y * s + s * x) + 3 * biAtilde l * (x * y * s)) * hDsq
  have hconvex :
      (biB l) ^ 3 + biAtilde l * (biB l) ^ 2
      + ((biAtilde l) ^ 2 - (biDabs l) ^ 2) * biB l * e2
      + ((biAtilde l) ^ 3 - 3 * biAtilde l * (biDabs l) ^ 2
          + 2 * ((biDr l) ^ 3 - 3 * biDr l * (biDi l) ^ 2)) * e3 =
      w0 * P0s + w1 * P1s + w2 * P2s := by
    dsimp only [w0, w1, w2, P0s, P1s, P2s]
    unfold biLam0 biLam1 biLam2 biAtilde
    have hP1 : biB l / 4 * (biA l + biB l - biDabs l) * (biA l + biB l + biDabs l) =
        biB l / 4 * ((biA l + biB l) ^ 2 - (biDabs l) ^ 2) := by ring
    rw [hP1, hDsq]
    linear_combination
      e3 * (biA l + 2 * biB l + 2 * biDr l) * (biDi l) ^ 2 * hsq3
  have hw0_nn : 0 ≤ w0 := by
    have hschur := schur_cubic_nonneg hx hy hs
    have hw0_eq : w0 =
        x * (x - y) * (x - s) + y * (y - s) * (y - x) + s * (s - x) * (s - y) := by
      dsimp only [w0, e2, e3]
      linear_combination (-(x + y + s) ^ 2 - (x + y + s) - 1 + 4 * (x * y + y * s + s * x)) * hsum
    linarith
  have hw1_nn : 0 ≤ w1 := by
    have hw1_eq : w1 = 4 * (x * (y - s) ^ 2 + y * (s - x) ^ 2 + s * (x - y) ^ 2) := by
      dsimp only [w1, e2, e3]
      linear_combination -4 * (x * y + y * s + s * x) * hsum
    rw [hw1_eq]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2, e3]; positivity
  have hP0_nn : 0 ≤ P0s := by
    have hA := biA_nonneg l ha
    dsimp only [P0s]; positivity
  have hP1_nn : 0 ≤ P1s := by
    have hABd := biAB_sub_d_nonneg l hd
    have hDnn := biDabs_nonneg l
    have hABd_plus : 0 ≤ biA l + biB l + biDabs l := by linarith
    dsimp only [P1s]; positivity
  have hP2_nn : 0 ≤ P2s := by
    have hL0 := biLam0_add_3b_nonneg l hb
    have hL1 := biLam1_add_3b_nonneg l hc
    have hL2 := biLam2_add_3b_nonneg l hc
    dsimp only [P2s]; positivity
  rw [hdet_poly, hconvex]
  positivity

/-! ## 5. Branch `b > 0` global quadratic form (`P07-L3`) and main theorems -/

private lemma sqrt_scaled_pair {zr zi t : ℝ} (ht : 0 ≤ t) (hsq : zr ^ 2 + zi ^ 2 = t ^ 2) :
    let wr := if t = 0 then 0 else zr / Real.sqrt t
    let wi := if t = 0 then 0 else zi / Real.sqrt t
    wr ^ 2 + wi ^ 2 = t ∧ Real.sqrt t * wr = zr ∧ Real.sqrt t * wi = zi := by
  by_cases ht0 : t = 0
  · subst ht0
    have hzr : zr = 0 := by nlinarith [sq_nonneg zr, sq_nonneg zi]
    have hzi : zi = 0 := by nlinarith [sq_nonneg zr, sq_nonneg zi]
    simp [hzr, hzi]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hsr : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htpos)
    have hsr2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    simp only [ht0, ↓reduceIte]
    refine ⟨?_, mul_div_cancel₀ zr hsr, mul_div_cancel₀ zi hsr⟩
    have h1 : (zr / Real.sqrt t) ^ 2 + (zi / Real.sqrt t) ^ 2 = (zr ^ 2 + zi ^ 2) / (Real.sqrt t ^ 2) := by
      field_simp [hsr]
    rw [h1, hsq, hsr2]
    field_simp [ht0]

private lemma biV4_nonneg_of_b_pos_norm (l : Couplings)
    (ha : cond43a l) (hb : cond43b l) (hc : cond43c l) (hd : cond43d l)
    (hbpos : 0 < biB l)
    (z1r z1i z2r z2i z3r z3i x y s : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hsum : x + y + s = 1)
    (hn1 : z1r ^ 2 + z1i ^ 2 = x ^ 2)
    (hn2 : z2r ^ 2 + z2i ^ 2 = y ^ 2)
    (hn3 : z3r ^ 2 + z3i ^ 2 = s ^ 2) :
    0 ≤ biV4 l z1r z1i z2r z2i z3r z3i x y s := by
  by_cases hx1 : x = 1
  · have hy0 : y = 0 := by linarith
    have hs0 : s = 0 := by linarith
    have hz2r : z2r = 0 := by rw [hy0] at hn2; nlinarith [sq_nonneg z2r, sq_nonneg z2i]
    have hz2i : z2i = 0 := by rw [hy0] at hn2; nlinarith [sq_nonneg z2r, sq_nonneg z2i]
    have hz3r : z3r = 0 := by rw [hs0] at hn3; nlinarith [sq_nonneg z3r, sq_nonneg z3i]
    have hz3i : z3i = 0 := by rw [hs0] at hn3; nlinarith [sq_nonneg z3r, sq_nonneg z3i]
    have hA : 0 ≤ biA l := biA_nonneg l ha
    unfold biV4 biAtilde
    rw [hx1, hy0, hs0, hz2r, hz2i, hz3r, hz3i]
    linarith
  · have hxlt : x < 1 := lt_of_le_of_ne (by linarith) hx1
    have hA : 0 ≤ biA l := biA_nonneg l ha
    have hm11 : 0 < biB l + biAtilde l * x := by
      have hid : biB l + biAtilde l * x = biB l * (1 - x) + biA l * x := by
        unfold biAtilde; ring
      rw [hid]
      have h1x : 0 < 1 - x := by linarith
      nlinarith
    obtain ⟨hw1n, hw1r, hw1i⟩ := sqrt_scaled_pair hx hn1
    obtain ⟨hw2n, hw2r, hw2i⟩ := sqrt_scaled_pair hy hn2
    obtain ⟨hw3n, hw3r, hw3i⟩ := sqrt_scaled_pair hs hn3
    set w1r := if x = 0 then 0 else z1r / Real.sqrt x
    set w1i := if x = 0 then 0 else z1i / Real.sqrt x
    set w2r := if y = 0 then 0 else z2r / Real.sqrt y
    set w2i := if y = 0 then 0 else z2i / Real.sqrt y
    set w3r := if s = 0 then 0 else z3r / Real.sqrt s
    set w3i := if s = 0 then 0 else z3i / Real.sqrt s
    have hq_eq :
        biV4 l z1r z1i z2r z2i z3r z3i x y s =
        herm3Form
          (biB l + biAtilde l * x) (biB l + biAtilde l * y) (biB l + biAtilde l * s)
          (biDr l * Real.sqrt x * Real.sqrt y) (biDi l * Real.sqrt x * Real.sqrt y)
          (biDr l * Real.sqrt x * Real.sqrt s) (-biDi l * Real.sqrt x * Real.sqrt s)
          (biDr l * Real.sqrt y * Real.sqrt s) (biDi l * Real.sqrt y * Real.sqrt s)
          w1r w1i w2r w2i w3r w3i := by
      unfold biV4 herm3Form
      rw [hw1n, hw2n, hw3n, ← hw1r, ← hw1i, ← hw2r, ← hw2i, ← hw3r, ← hw3i]
      linear_combination biB l * (x + y + s) * hsum
    rw [hq_eq]
    have hD12 : 0 ≤ (biB l + biAtilde l * x) * (biB l + biAtilde l * y) -
        ((biDr l * Real.sqrt x * Real.sqrt y) ^ 2 + (biDi l * Real.sqrt x * Real.sqrt y) ^ 2) := by
      have hsq : (biDr l * Real.sqrt x * Real.sqrt y) ^ 2 + (biDi l * Real.sqrt x * Real.sqrt y) ^ 2 =
          ((biDr l) ^ 2 + (biDi l) ^ 2) * (x * y) := by
        have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
        have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
        linear_combination ((biDr l) ^ 2 + (biDi l) ^ 2) * (Real.sqrt y ^ 2 * h1 + x * h2)
      rw [hsq]
      exact biM_minor2_nonneg l ha hd hbpos hx hy (by linarith)
    have hD13 : 0 ≤ (biB l + biAtilde l * x) * (biB l + biAtilde l * s) -
        ((biDr l * Real.sqrt x * Real.sqrt s) ^ 2 + (-biDi l * Real.sqrt x * Real.sqrt s) ^ 2) := by
      have hsq : (biDr l * Real.sqrt x * Real.sqrt s) ^ 2 + (-biDi l * Real.sqrt x * Real.sqrt s) ^ 2 =
          ((biDr l) ^ 2 + (biDi l) ^ 2) * (x * s) := by
        have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
        have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
        linear_combination ((biDr l) ^ 2 + (biDi l) ^ 2) * (Real.sqrt s ^ 2 * h1 + x * h2)
      rw [hsq]
      exact biM_minor2_nonneg l ha hd hbpos hx hs (by linarith)
    have hdet := biM_det_nonneg l ha hb hc hd hbpos hx hy hs hsum
    exact herm3Form_nonneg hm11 hD12 hD13 hdet w1r w1i w2r w2i w3r w3i

/-- Neutral sufficiency from the four neutral inequalities `(43a)–(43d)`. -/
theorem neutral_sufficient_of_43ad (l : Couplings)
    (ha : cond43a l) (hb : cond43b l) (hc : cond43c l) (hd : cond43d l) :
    NeutralSufficient l := by
  intro u v w hN
  rw [potential_eq_biV4 l hN]
  set z1r := u.a ^ 2 - u.b ^ 2; set z1i := 2 * u.a * u.b; set n1 := u.a ^ 2 + u.b ^ 2
  set z2r := v.a ^ 2 - v.b ^ 2; set z2i := 2 * v.a * v.b; set n2 := v.a ^ 2 + v.b ^ 2
  set z3r := w.a ^ 2 - w.b ^ 2; set z3i := 2 * w.a * w.b; set n3 := w.a ^ 2 + w.b ^ 2
  have hn1 : z1r ^ 2 + z1i ^ 2 = n1 ^ 2 := by dsimp [z1r, z1i, n1]; ring
  have hn2 : z2r ^ 2 + z2i ^ 2 = n2 ^ 2 := by dsimp [z2r, z2i, n2]; ring
  have hn3 : z3r ^ 2 + z3i ^ 2 = n3 ^ 2 := by dsimp [z3r, z3i, n3]; ring
  have hn1_nn : 0 ≤ n1 := by dsimp [n1]; positivity
  have hn2_nn : 0 ≤ n2 := by dsimp [n2]; positivity
  have hn3_nn : 0 ≤ n3 := by dsimp [n3]; positivity
  by_cases hble : biB l ≤ 0
  · exact biV4_nonneg_of_b_nonpos l hb hc hble z1r z1i z2r z2i z3r z3i n1 n2 n3 hn1 hn2 hn3
  · have hbpos : 0 < biB l := lt_of_not_ge hble
    set L := n1 + n2 + n3
    by_cases hL0 : L = 0
    · have h1 : n1 = 0 := by linarith
      have h2 : n2 = 0 := by linarith
      have h3 : n3 = 0 := by linarith
      have hz1r : z1r = 0 := by rw [h1] at hn1; nlinarith [sq_nonneg z1r, sq_nonneg z1i]
      have hz1i : z1i = 0 := by rw [h1] at hn1; nlinarith [sq_nonneg z1r, sq_nonneg z1i]
      have hz2r : z2r = 0 := by rw [h2] at hn2; nlinarith [sq_nonneg z2r, sq_nonneg z2i]
      have hz2i : z2i = 0 := by rw [h2] at hn2; nlinarith [sq_nonneg z2r, sq_nonneg z2i]
      have hz3r : z3r = 0 := by rw [h3] at hn3; nlinarith [sq_nonneg z3r, sq_nonneg z3i]
      have hz3i : z3i = 0 := by rw [h3] at hn3; nlinarith [sq_nonneg z3r, sq_nonneg z3i]
      unfold biV4; rw [h1, h2, h3, hz1r, hz1i, hz2r, hz2i, hz3r, hz3i]; norm_num
    · have hLpos : 0 < L := lt_of_le_of_ne (by linarith) (Ne.symm hL0)
      have hscale :
          biV4 l z1r z1i z2r z2i z3r z3i n1 n2 n3 =
            L ^ 2 * biV4 l (z1r / L) (z1i / L) (z2r / L) (z2i / L)
              (z3r / L) (z3i / L) (n1 / L) (n2 / L) (n3 / L) := by
        unfold biV4; field_simp [hL0]
      rw [hscale]
      refine mul_nonneg (sq_nonneg L) ?_
      exact biV4_nonneg_of_b_pos_norm l ha hb hc hd hbpos
        (z1r / L) (z1i / L) (z2r / L) (z2i / L) (z3r / L) (z3i / L)
        (n1 / L) (n2 / L) (n3 / L)
        (div_nonneg hn1_nn (le_of_lt hLpos))
        (div_nonneg hn2_nn (le_of_lt hLpos))
        (div_nonneg hn3_nn (le_of_lt hLpos))
        (by rw [← add_div, ← add_div]; exact div_self hL0)
        (by field_simp [hL0]; exact hn1)
        (by field_simp [hL0]; exact hn2)
        (by field_simp [hL0]; exact hn3)

/-- Neutral BFB sufficiency under the full Lavoura–Milagre coupling criterion `C l`. -/
theorem neutral_sufficient_of_C (l : Couplings) (hC : C l) : NeutralSufficient l :=
  neutral_sufficient_of_43ad l hC.h43a hC.h43b hC.h43c hC.h43d

/-- Unconditional closure of Sector `S3` (`high l ≤ 0`), matching `MainGoal.SectorGoal S3` verbatim. -/
theorem sectorGoal_S3 : SectorGoal S3 :=
  sectorGoal_S3_of_neutral neutral_sufficient_of_C

#print axioms A4Proof.neutral_sufficient_of_43ad
#print axioms A4Proof.neutral_sufficient_of_C
#print axioms A4Proof.sectorGoal_S3

end A4Proof
