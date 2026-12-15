import A4Proof.Core
import Mathlib.Tactic.NormNum

/-!
# Field identities and coupling inequalities

The doublet coordinates give the quartic of Eq. (3) in Lavoura and Milagre. Their Gram matrix is positive semidefinite with rank at most two.
-/

namespace A4Proof

/-! ## 1. Potential equivalence and basic symmetries -/

/-- `potential` matches the literal Eq. (3) expression of Lavoura and Milagre (arXiv:2611.05475v1). -/
theorem potential_eq_eq3 (l : Couplings) (u v w : Doublet) :
    potential l u v w =
      let n1 := re u u
      let n2 := re v v
      let n3 := re w w
      let r12 := re u v; let i12 := im u v
      let r23 := re v w; let i23 := im v w
      let r31 := re w u; let i31 := im w u
      (l.l0 + l.l3) / 3 * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2)
      + (2 * l.l0 - l.l3) / 3 * (n1 * n2 + n2 * n3 + n3 * n1)
      + (l.l1 + l.l2) / 2 * ((r12 ^ 2 + i12 ^ 2) + (r23 ^ 2 + i23 ^ 2) + (r31 ^ 2 + i31 ^ 2))
      + (l.l1 - l.l2) / 2 * ((r12 ^ 2 - i12 ^ 2) + (r23 ^ 2 - i23 ^ 2) + (r31 ^ 2 - i31 ^ 2))
      + l.l4 / 2 * (2 * r12 * i12 + 2 * r23 * i23 + 2 * r31 * i31) := by
  unfold potential edge
  ring

/-- The zero field configuration `(0, 0, 0)` evaluates `V₄` to `0`. -/
theorem potential_zero_fields (l : Couplings) :
    potential l ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ = 0 := by
  unfold potential edge re im
  ring

/-- Cyclic permutation invariance `(χ₁, χ₂, χ₃) ↦ (χ₂, χ₃, χ₁)` of `V₄`. -/
theorem potential_cyclic (l : Couplings) (u v w : Doublet) :
    potential l u v w = potential l v w u := by
  unfold potential edge
  ring

/-! ## 2. Basic `re` / `im` identities and Cauchy–Schwarz -/

theorem re_self_nonneg (u : Doublet) : 0 ≤ re u u := by
  unfold re
  nlinarith [sq_nonneg u.a, sq_nonneg u.b, sq_nonneg u.c, sq_nonneg u.d]

theorem im_self (u : Doublet) : im u u = 0 := by
  unfold im
  ring

theorem re_symm (u v : Doublet) : re u v = re v u := by
  unfold re
  ring

theorem im_antisymm (u v : Doublet) : im u v = -im v u := by
  unfold im
  ring

/-- Exact `ℂ²` Lagrange identity: `n₁ n₂ - |G₁₂|² = |det(χ₁, χ₂)|² ≥ 0`. -/
theorem cauchy_schwarz_identity (u v : Doublet) :
    re u u * re v v - ((re u v) ^ 2 + (im u v) ^ 2) =
      (u.a * v.c - u.b * v.d - u.c * v.a + u.d * v.b) ^ 2 +
      (u.a * v.d + u.b * v.c - u.c * v.b - u.d * v.a) ^ 2 := by
  unfold re im
  ring

theorem cauchy_schwarz_doublet (u v : Doublet) :
    (re u v) ^ 2 + (im u v) ^ 2 ≤ re u u * re v v := by
  have hid := cauchy_schwarz_identity u v
  nlinarith [sq_nonneg (u.a * v.c - u.b * v.d - u.c * v.a + u.d * v.b),
             sq_nonneg (u.a * v.d + u.b * v.c - u.c * v.b - u.d * v.a)]

/-! ## 3. Physical Gram matrix PSD and rank `≤ 2` properties -/

/-- Hermitian quadratic form `α† G α ≥ 0` for any complex vector `α ∈ ℂ³`,
written in real coordinates `α_k = x_k + i y_k`. -/
theorem gram_psd (u v w : Doublet) (x1 y1 x2 y2 x3 y3 : ℝ) :
    0 ≤ re u u * (x1 ^ 2 + y1 ^ 2)
      + re v v * (x2 ^ 2 + y2 ^ 2)
      + re w w * (x3 ^ 2 + y3 ^ 2)
      + 2 * (re u v * (x1 * x2 + y1 * y2) - im u v * (x1 * y2 - y1 * x2))
      + 2 * (re v w * (x2 * x3 + y2 * y3) - im v w * (x2 * y3 - y2 * x3))
      + 2 * (re w u * (x3 * x1 + y3 * y1) - im w u * (x3 * y1 - y3 * x1)) := by
  have hid :
      re u u * (x1 ^ 2 + y1 ^ 2)
      + re v v * (x2 ^ 2 + y2 ^ 2)
      + re w w * (x3 ^ 2 + y3 ^ 2)
      + 2 * (re u v * (x1 * x2 + y1 * y2) - im u v * (x1 * y2 - y1 * x2))
      + 2 * (re v w * (x2 * x3 + y2 * y3) - im v w * (x2 * y3 - y2 * x3))
      + 2 * (re w u * (x3 * x1 + y3 * y1) - im w u * (x3 * y1 - y3 * x1)) =
      (u.a * x1 - u.b * y1 + v.a * x2 - v.b * y2 + w.a * x3 - w.b * y3) ^ 2
      + (u.a * y1 + u.b * x1 + v.a * y2 + v.b * x2 + w.a * y3 + w.b * x3) ^ 2
      + (u.c * x1 - u.d * y1 + v.c * x2 - v.d * y2 + w.c * x3 - w.d * y3) ^ 2
      + (u.c * y1 + u.d * x1 + v.c * y2 + v.d * x2 + w.c * y3 + w.d * x3) ^ 2 := by
    unfold re im
    ring
  rw [hid]
  positivity

/-- The determinant of the `3 × 3` physical Gram matrix `G = F† F` vanishes identically
(`rank G ≤ 2`). -/
theorem gram_det_zero (u v w : Doublet) :
    let n1 := re u u; let n2 := re v v; let n3 := re w w
    let r12 := re u v; let i12 := im u v
    let r23 := re v w; let i23 := im v w
    let r31 := re w u; let i31 := im w u
    n1 * n2 * n3
      + 2 * ((r12 * r23 - i12 * i23) * r31 - (r12 * i23 + i12 * r23) * i31)
      - n1 * (r23 ^ 2 + i23 ^ 2)
      - n2 * (r31 ^ 2 + i31 ^ 2)
      - n3 * (r12 ^ 2 + i12 ^ 2) = 0 := by
  dsimp only
  unfold re im
  ring

/-- Trace `N = tr(G) = n₁ + n₂ + n₃`. -/
def gramTrace (u v w : Doublet) : ℝ :=
  re u u + re v v + re w w

/-- Squared Hilbert–Schmidt norm `Q = tr(G²) = ∑ n_i² + 2 ∑_cyc |G_ij|²`. -/
def gramTrSq (u v w : Doublet) : ℝ :=
  (re u u) ^ 2 + (re v v) ^ 2 + (re w w) ^ 2
  + 2 * (((re u v) ^ 2 + (im u v) ^ 2)
       + ((re v w) ^ 2 + (im v w) ^ 2)
       + ((re w u) ^ 2 + (im w u) ^ 2))

theorem gramTrace_nonneg (u v w : Doublet) : 0 ≤ gramTrace u v w := by
  unfold gramTrace
  linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]

/-- Physical `rank(G) ≤ 2` lower bound on `tr(G²)`: `N² ≤ 2 tr(G²)`. -/
theorem two_rows_trace_lower (u v w : Doublet) :
    (gramTrace u v w) ^ 2 ≤ 2 * gramTrSq u v w := by
  let rowDiff (x : Doublet) : ℝ := x.a ^ 2 + x.b ^ 2 - x.c ^ 2 - x.d ^ 2
  let rowRe (x : Doublet) : ℝ := x.a * x.c + x.b * x.d
  let rowIm (x : Doublet) : ℝ := x.b * x.c - x.a * x.d
  have hid :
      2 * gramTrSq u v w - (gramTrace u v w) ^ 2 =
        (rowDiff u + rowDiff v + rowDiff w) ^ 2
        + 4 * (rowRe u + rowRe v + rowRe w) ^ 2
        + 4 * (rowIm u + rowIm v + rowIm w) ^ 2 := by
    simp only [gramTrace, gramTrSq, re, im, rowDiff, rowRe, rowIm]
    ring
  linarith [sq_nonneg (rowDiff u + rowDiff v + rowDiff w),
            sq_nonneg (rowRe u + rowRe v + rowRe w),
            sq_nonneg (rowIm u + rowIm v + rowIm w)]

/-- PSD upper bound on `tr(G²)`: `tr(G²) ≤ N²` (equivalently `tr(X²) ≤ (2/3) N²`). -/
theorem gram_trSq_le_trace_sq (u v w : Doublet) :
    gramTrSq u v w ≤ (gramTrace u v w) ^ 2 := by
  have h12 := cauchy_schwarz_doublet u v
  have h23 := cauchy_schwarz_doublet v w
  have h31 := cauchy_schwarz_doublet w u
  unfold gramTrSq gramTrace
  linarith

/-! ## 4. Off-diagonal block spectral identities and bounds -/

theorem radius_nonneg (l : Couplings) : 0 ≤ radius l :=
  Real.sqrt_nonneg _

theorem radius_sq (l : Couplings) : (radius l) ^ 2 = (l.l1 - l.l2) ^ 2 + l.l4 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem low_le_high (l : Couplings) : low l ≤ high l := by
  unfold low high
  linarith [radius_nonneg l]

theorem low_add_high (l : Couplings) : low l + high l = l.l1 + l.l2 := by
  unfold low high
  ring

theorem low_mul_high (l : Couplings) : 4 * low l * high l = discriminant l := by
  have hs := radius_sq l
  unfold low high discriminant
  nlinarith

/-- Lower eigenvalue bound for a single off-diagonal block: `s (r² + i²) ≤ edge l r i`. -/
theorem edge_lower (l : Couplings) (r i : ℝ) :
    low l * (r ^ 2 + i ^ 2) ≤ edge l r i := by
  have hr : 0 ≤ radius l := radius_nonneg l
  have hs : (radius l) ^ 2 = (l.l1 - l.l2) ^ 2 + l.l4 ^ 2 := radius_sq l
  let x := (l.l1 - l.l2) * (r ^ 2 - i ^ 2) + l.l4 * (2 * r * i)
  let y := radius l * (r ^ 2 + i ^ 2)
  have hy : 0 ≤ y := mul_nonneg hr (by positivity)
  have hid : y ^ 2 - x ^ 2 = ((l.l1 - l.l2) * (2 * r * i) - l.l4 * (r ^ 2 - i ^ 2)) ^ 2 := by
    dsimp [x, y]
    rw [mul_pow, hs]
    ring
  have hxy : 0 ≤ x + y := by
    by_contra! h
    have hm : 0 < (-x - y) * (-x + y) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg ((l.l1 - l.l2) * (2 * r * i) - l.l4 * (r ^ 2 - i ^ 2))]
  dsimp [x, y] at hxy
  unfold low edge
  linarith only [hxy]

/-- Upper eigenvalue bound for a single off-diagonal block: `edge l r i ≤ λ_max(M) (r² + i²)`. -/
theorem edge_upper (l : Couplings) (r i : ℝ) :
    edge l r i ≤ high l * (r ^ 2 + i ^ 2) := by
  have hr : 0 ≤ radius l := radius_nonneg l
  have hs : (radius l) ^ 2 = (l.l1 - l.l2) ^ 2 + l.l4 ^ 2 := radius_sq l
  let x := (l.l1 - l.l2) * (r ^ 2 - i ^ 2) + l.l4 * (2 * r * i)
  let y := radius l * (r ^ 2 + i ^ 2)
  have hy : 0 ≤ y := mul_nonneg hr (by positivity)
  have hid : y ^ 2 - x ^ 2 = ((l.l1 - l.l2) * (2 * r * i) - l.l4 * (r ^ 2 - i ^ 2)) ^ 2 := by
    dsimp [x, y]
    rw [mul_pow, hs]
    ring
  have hxy : 0 ≤ y - x := by
    by_contra! h
    have hm : 0 < (x - y) * (x + y) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg ((l.l1 - l.l2) * (2 * r * i) - l.l4 * (r ^ 2 - i ^ 2))]
  dsimp [x, y] at hxy
  unfold high edge
  linarith only [hxy]

/-! ## 5. Positive-denominator lemmas for active conditional inequalities -/

theorem cond44_den_pos (l : Couplings) (h : |l.l4| < 2 * Real.sqrt 3 * l.l2) :
    0 < l.l2 := by
  have h0 : 0 < 2 * Real.sqrt 3 * l.l2 := lt_of_le_of_lt (abs_nonneg _) h
  have hsqrt : 0 < 2 * Real.sqrt 3 := by positivity
  nlinarith

theorem cond45_den_pos (l : Couplings)
    (h : |3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4| < 3 * Tminus l) :
    0 < Tminus l := by
  have h0 : 0 < 3 * Tminus l := lt_of_le_of_lt (abs_nonneg _) h
  linarith

theorem cond46_den_pos (l : Couplings)
    (h : |3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4| < 3 * Tplus l) :
    0 < Tplus l := by
  have h0 : 0 < 3 * Tplus l := lt_of_le_of_lt (abs_nonneg _) h
  linarith

theorem cond47_den_pos (l : Couplings) (h43e : cond43e l) (hact : max 0 (2 * l.l0) < l.l3) :
    0 < l.l0 + l.l3 := by
  unfold cond43e at h43e
  have h3 : 0 < l.l3 := lt_of_le_of_lt (le_max_left _ _) hact
  linarith

/-! ## 6. Non-emptiness witnesses (anti-vacuous-truth) -/

/-- Simple strictly positive coupling point `(1, 1, 1, 1, 0)`. -/
def witnessPositive : Couplings := ⟨1, 1, 1, 1, 0⟩

theorem C_witnessPositive : C witnessPositive := by
  have hrad : radius witnessPositive = 0 := by
    unfold radius witnessPositive
    norm_num
  have hdisc : discriminant witnessPositive = 4 := by
    unfold discriminant witnessPositive
    norm_num
  have hTp : Tplus witnessPositive = 4 := by
    unfold Tplus witnessPositive
    norm_num
  have hTm : Tminus witnessPositive = 4 := by
    unfold Tminus witnessPositive
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cond43a witnessPositive; norm_num
  · unfold cond43b witnessPositive; norm_num
  · unfold cond43c witnessPositive; norm_num
  · unfold cond43d; rw [hrad]; unfold witnessPositive; norm_num
  · unfold cond43e witnessPositive; norm_num
  · intro _; rw [hdisc]; unfold witnessPositive; norm_num
  · intro _; rw [hdisc, hTm]; unfold witnessPositive; norm_num
  · intro _; rw [hdisc, hTp]; unfold witnessPositive; norm_num
  · intro hact
    exfalso
    unfold witnessPositive at hact
    have h2 : (2 : ℝ) ≤ max 0 (2 * 1) := by norm_num
    linarith

/-- Non-emptiness of the coupling domain `C`: rules out vacuous truth of `MainConjecture`. -/
theorem C_nonempty : ∃ l : Couplings, C l :=
  ⟨witnessPositive, C_witnessPositive⟩

/-- Witness `(0, 1, 1, 1, 0)` satisfying `C` with all four conditional criteria (44)–(47)
strictly active simultaneously. -/
def witnessAllActive : Couplings := ⟨0, 1, 1, 1, 0⟩

theorem C_witnessAllActive :
    C witnessAllActive
    ∧ |witnessAllActive.l4| < 2 * Real.sqrt 3 * witnessAllActive.l2
    ∧ |3 * (witnessAllActive.l2 - witnessAllActive.l1) - Real.sqrt 3 * witnessAllActive.l4|
        < 3 * Tminus witnessAllActive
    ∧ |3 * (witnessAllActive.l2 - witnessAllActive.l1) + Real.sqrt 3 * witnessAllActive.l4|
        < 3 * Tplus witnessAllActive
    ∧ max 0 (2 * witnessAllActive.l0) < witnessAllActive.l3 := by
  have hrad : radius witnessAllActive = 0 := by
    unfold radius witnessAllActive
    norm_num
  have hdisc : discriminant witnessAllActive = 4 := by
    unfold discriminant witnessAllActive
    norm_num
  have hTp : Tplus witnessAllActive = 4 := by
    unfold Tplus witnessAllActive
    norm_num
  have hTm : Tminus witnessAllActive = 4 := by
    unfold Tminus witnessAllActive
    norm_num
  have hC : C witnessAllActive := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cond43a witnessAllActive; norm_num
    · unfold cond43b witnessAllActive; norm_num
    · unfold cond43c witnessAllActive; norm_num
    · unfold cond43d; rw [hrad]; unfold witnessAllActive; norm_num
    · unfold cond43e witnessAllActive; norm_num
    · intro _; rw [hdisc]; unfold witnessAllActive; norm_num
    · intro _; rw [hdisc, hTm]; unfold witnessAllActive; norm_num
    · intro _; rw [hdisc, hTp]; unfold witnessAllActive; norm_num
    · intro _
      rw [hrad]
      unfold witnessAllActive
      norm_num
  refine ⟨hC, ?_, ?_, ?_, ?_⟩
  · unfold witnessAllActive
    norm_num
  · rw [hTm]; unfold witnessAllActive; norm_num
  · rw [hTp]; unfold witnessAllActive; norm_num
  · unfold witnessAllActive; norm_num

#print axioms A4Proof.potential_eq_eq3
#print axioms A4Proof.cauchy_schwarz_doublet
#print axioms A4Proof.gram_psd
#print axioms A4Proof.gram_det_zero
#print axioms A4Proof.two_rows_trace_lower
#print axioms A4Proof.gram_trSq_le_trace_sq
#print axioms A4Proof.edge_lower
#print axioms A4Proof.edge_upper
#print axioms A4Proof.C_nonempty
#print axioms A4Proof.C_witnessAllActive

end A4Proof
