import Coelestis.AdvancedQuantum.KochenSpecker

/-!
# QA-12 · Kochen–Specker in dimension three and above; the assignment in dimension two

Setting: finite-dimensional real or complex inner-product spaces and the value assignments
`IsKSAssignment` of `KochenSpecker.lean`.

* `kochen_specker_of_three_le`: no assignment exists once the dimension is at least three. This
  covers the case `d = 3` left open by `kochen_specker`, which assumes `4 ≤ d`.
* `not_isKSAssignment_of_finrank_eq_zero`, `isKSAssignment_one_of_finrank_eq_one`,
  `isKSAssignment_ksTwo`: the statement is false in dimensions one and two, and true for the
  trivial reason in dimension zero. So "three" cannot be lowered.

Proof idea for `d ≥ 3` (Bell's argument with integer angles). Take an orthonormal basis whose first
vector has value one, and restrict to the real span of three basis vectors. If two orthogonal
vectors of the resulting three-space have value zero, their whole plane has value zero. From this
one gets: if `(a, b, 0)` has value one, then so does `(p a - q b, p b + q a, 0)`, whenever
`q (1 + γ²) = γ p` has a real solution `γ`. Use `(p, q) = (5, 2), (5, 2), (7, 3), (7, 3)`. The product
`(5 + 2i)² (7 + 3i)² = 1682 i` is imaginary, so value one is carried from `(1, 0, 0)` to
`(0, 1682, 0)`, which is orthogonal to it. That is a contradiction.

Catalogue id QA-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Module

/-- The explicit value assignment on `ℂ²`: the unit vector `(a, b)` gets value one when
`|a| > |b|`; ties are broken by the sign of the real part, then of the imaginary part, of `ā b`. -/
noncomputable def ksTwo (x : EuclideanSpace ℂ (Fin 2)) : ℕ := by
  classical
  exact if ‖x 1‖ < ‖x 0‖ ∨ (‖x 0‖ = ‖x 1‖ ∧
    (0 < (starRingEnd ℂ (x 0) * x 1).re ∨
      ((starRingEnd ℂ (x 0) * x 1).re = 0 ∧ 0 < (starRingEnd ℂ (x 0) * x 1).im))) then 1 else 0

/-! ### The real three-dimensional core -/

/-- Dot product of real triples, written out. -/
private def dot3 (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Cross product of real triples, written out. -/
private def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem dot3_comm (x y : Fin 3 → ℝ) : dot3 x y = dot3 y x := by
  unfold dot3
  ring

private theorem cross3_zero (x y : Fin 3 → ℝ) : cross3 x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
private theorem cross3_one (x y : Fin 3 → ℝ) : cross3 x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
private theorem cross3_two (x y : Fin 3 → ℝ) : cross3 x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

private theorem dot3_cross3_left (x y : Fin 3 → ℝ) : dot3 x (cross3 x y) = 0 := by
  simp only [dot3, cross3_zero, cross3_one, cross3_two]
  ring

private theorem dot3_cross3_right (x y : Fin 3 → ℝ) : dot3 y (cross3 x y) = 0 := by
  simp only [dot3, cross3_zero, cross3_one, cross3_two]
  ring

private theorem dot3_cross3_self (x y : Fin 3 → ℝ) :
    dot3 (cross3 x y) (cross3 x y) = dot3 x x * dot3 y y - dot3 x y ^ 2 := by
  simp only [dot3, cross3_zero, cross3_one, cross3_two]
  ring

/-- The rule satisfied by a value function on nonzero real triples: three pairwise orthogonal
nonzero triples have value sum one. -/
private def IsFrameRule (u : (Fin 3 → ℝ) → ℕ) : Prop :=
  ∀ x y z : Fin 3 → ℝ, dot3 x x ≠ 0 → dot3 y y ≠ 0 → dot3 z z ≠ 0 →
    dot3 x y = 0 → dot3 x z = 0 → dot3 y z = 0 → u x + u y + u z = 1

private theorem dot3_vec (a b c d e f : ℝ) :
    dot3 ![a, b, c] ![d, e, f] = a * d + b * e + c * f := rfl

private theorem cross3_ne {x y : Fin 3 → ℝ} (hx : dot3 x x ≠ 0) (hy : dot3 y y ≠ 0)
    (hxy : dot3 x y = 0) : dot3 (cross3 x y) (cross3 x y) ≠ 0 := by
  rw [dot3_cross3_self, hxy]
  simpa using mul_ne_zero hx hy

private theorem IsFrameRule.sum_cross {u : (Fin 3 → ℝ) → ℕ} (hu : IsFrameRule u)
    {x y : Fin 3 → ℝ} (hx : dot3 x x ≠ 0) (hy : dot3 y y ≠ 0) (hxy : dot3 x y = 0) :
    u x + u y + u (cross3 x y) = 1 :=
  hu x y (cross3 x y) hx hy (cross3_ne hx hy hxy) hxy (dot3_cross3_left x y)
    (dot3_cross3_right x y)

/-- A nonzero triple orthogonal to a value-one triple has value zero. -/
private theorem IsFrameRule.eq_zero_of_perp {u : (Fin 3 → ℝ) → ℕ} (hu : IsFrameRule u)
    {x y : Fin 3 → ℝ} (hx : dot3 x x ≠ 0) (hy : dot3 y y ≠ 0) (hxy : dot3 x y = 0)
    (hOne : u x = 1) : u y = 0 := by
  have h := hu.sum_cross hx hy hxy
  omega

/-- If two orthogonal nonzero triples have value zero, so does every nonzero combination. -/
private theorem IsFrameRule.eq_zero_of_plane {u : (Fin 3 → ℝ) → ℕ} (hu : IsFrameRule u)
    {x y z : Fin 3 → ℝ} (hx : dot3 x x ≠ 0) (hy : dot3 y y ≠ 0) (hxy : dot3 x y = 0)
    (hux : u x = 0) (huy : u y = 0) (hz : dot3 z z ≠ 0) (α β : ℝ)
    (hComb : ∀ i, z i = α * x i + β * y i) : u z = 0 := by
  have hSum := hu.sum_cross hx hy hxy
  have hOne : u (cross3 x y) = 1 := by omega
  refine hu.eq_zero_of_perp (cross3_ne hx hy hxy) hz ?_ hOne
  simp only [dot3, cross3_zero, cross3_one, cross3_two, hComb]
  ring

/-- The plane lemma with explicit coordinates, so that the combination hypotheses are scalar. -/
private theorem IsFrameRule.eq_zero_of_plane_vec {u : (Fin 3 → ℝ) → ℕ} (hu : IsFrameRule u)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ} (hx : dot3 ![x₀, x₁, x₂] ![x₀, x₁, x₂] ≠ 0)
    (hy : dot3 ![y₀, y₁, y₂] ![y₀, y₁, y₂] ≠ 0)
    (hxy : dot3 ![x₀, x₁, x₂] ![y₀, y₁, y₂] = 0)
    (hux : u ![x₀, x₁, x₂] = 0) (huy : u ![y₀, y₁, y₂] = 0)
    (hz : dot3 ![z₀, z₁, z₂] ![z₀, z₁, z₂] ≠ 0) (α β : ℝ)
    (h₀ : z₀ = α * x₀ + β * y₀) (h₁ : z₁ = α * x₁ + β * y₁) (h₂ : z₂ = α * x₂ + β * y₂) :
    u ![z₀, z₁, z₂] = 0 := by
  refine hu.eq_zero_of_plane hx hy hxy hux huy hz α β fun i => ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- One step of Bell's argument in the coordinate plane. -/
private theorem IsFrameRule.step {u : (Fin 3 → ℝ) → ℕ} (hu : IsFrameRule u)
    (hLe : ∀ x, u x ≤ 1) {a b p q γ : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (hp : 0 < p) (hq : 0 < q)
    (hγ : 0 < γ) (hγq : q * (1 + γ ^ 2) = γ * p) (hOne : u ![a, b, 0] = 1) :
    u ![p * a - q * b, p * b + q * a, 0] = 1 := by
  by_contra hNe
  have hψ : u ![p * a - q * b, p * b + q * a, 0] = 0 := by
    have := hLe ![p * a - q * b, p * b + q * a, 0]
    omega
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = a ^ 2 + b ^ 2 :=
    ⟨√(a ^ 2 + b ^ 2), Real.sqrt_pos.2 hab, Real.sq_sqrt hab.le⟩
  have hγp : γ * p ≠ 0 := (mul_pos hγ hp).ne'
  -- nonvanishing of the vectors used below
  have nφ : dot3 ![a, b, 0] ![a, b, 0] ≠ 0 := by
    have : dot3 ![a, b, 0] ![a, b, 0] = a ^ 2 + b ^ 2 := by rw [dot3_vec]; ring
    rw [this]; exact hab.ne'
  have nψ : dot3 ![p * a - q * b, p * b + q * a, 0] ![p * a - q * b, p * b + q * a, 0] ≠ 0 := by
    have : dot3 ![p * a - q * b, p * b + q * a, 0] ![p * a - q * b, p * b + q * a, 0] =
        (p ^ 2 + q ^ 2) * (a ^ 2 + b ^ 2) := by rw [dot3_vec]; ring
    rw [this]
    exact mul_ne_zero (by positivity) hab.ne'
  have ne3 : dot3 ![0, 0, s] ![0, 0, s] ≠ 0 := by
    have : dot3 ![0, 0, s] ![0, 0, s] = s ^ 2 := by rw [dot3_vec]; ring
    rw [this]; positivity
  -- the third axis has value zero
  have h3 : u ![0, 0, s] = 0 := hu.eq_zero_of_perp nφ ne3 (by rw [dot3_vec]; ring) hOne
  have oψ3 : dot3 ![p * a - q * b, p * b + q * a, 0] ![0, 0, s] = 0 := by
    rw [dot3_vec]; ring
  -- for each sign `σ = ±1`, the vector `(σ a, σ b, s)` has value zero
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → u ![σ * a, σ * b, s] = 0 := by
    intro σ hσ
    have nA : dot3 ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s]
        ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s] ≠ 0 := by
      have : dot3 ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s]
          ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s] =
          σ ^ 2 * (γ ^ 2 * ((p ^ 2 + q ^ 2) * (a ^ 2 + b ^ 2))) + q ^ 2 * s ^ 2 := by
        rw [dot3_vec]; ring
      rw [this, hσ]; positivity
    have nB : dot3 ![q * b, -(q * a), σ * γ * (q * s)] ![q * b, -(q * a), σ * γ * (q * s)] ≠ 0 := by
      have : dot3 ![q * b, -(q * a), σ * γ * (q * s)] ![q * b, -(q * a), σ * γ * (q * s)] =
          q ^ 2 * (a ^ 2 + b ^ 2) + σ ^ 2 * (γ ^ 2 * (q ^ 2 * s ^ 2)) := by
        rw [dot3_vec]; ring
      rw [this, hσ]; positivity
    have nC : dot3 ![σ * a, σ * b, s] ![σ * a, σ * b, s] ≠ 0 := by
      have : dot3 ![σ * a, σ * b, s] ![σ * a, σ * b, s] = σ ^ 2 * (a ^ 2 + b ^ 2) + s ^ 2 := by
        rw [dot3_vec]; ring
      rw [this, hσ]; positivity
    have hA : u ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s] = 0 :=
      hu.eq_zero_of_plane_vec nψ ne3 oψ3 hψ h3 nA (σ * γ) q (by ring) (by ring) (by ring)
    have hB : u ![q * b, -(q * a), σ * γ * (q * s)] = 0 :=
      hu.eq_zero_of_perp nφ nB (by rw [dot3_vec]; ring) hOne
    have oAB : dot3 ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s]
        ![q * b, -(q * a), σ * γ * (q * s)] = 0 := by
      have : dot3 ![σ * γ * (p * a - q * b), σ * γ * (p * b + q * a), q * s]
          ![q * b, -(q * a), σ * γ * (q * s)] =
          σ * γ * q ^ 2 * (s ^ 2 - (a ^ 2 + b ^ 2)) := by rw [dot3_vec]; ring
      rw [this, hs2, sub_self, mul_zero]
    have hi : ∀ X A B : ℝ, γ * p * X = A + σ * γ * B →
        X = 1 / (γ * p) * A + σ * γ / (γ * p) * B := by
      intro X A B h
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_mul, eq_div_iff hγp, ← h]
      ring
    refine hu.eq_zero_of_plane_vec nA nB oAB hA hB nC (1 / (γ * p)) (σ * γ / (γ * p))
      (hi _ _ _ ?_) (hi _ _ _ ?_) (hi _ _ _ ?_)
    · ring
    · ring
    · linear_combination (-s) * hγq - γ ^ 2 * q * s * hσ
  have hPlus := key 1 (by norm_num)
  have hMinus := key (-1) (by norm_num)
  have n1 : dot3 ![1 * a, 1 * b, s] ![1 * a, 1 * b, s] ≠ 0 := by
    have : dot3 ![1 * a, 1 * b, s] ![1 * a, 1 * b, s] = a ^ 2 + b ^ 2 + s ^ 2 := by
      rw [dot3_vec]; ring
    rw [this]; positivity
  have n2 : dot3 ![-1 * a, -1 * b, s] ![-1 * a, -1 * b, s] ≠ 0 := by
    have : dot3 ![-1 * a, -1 * b, s] ![-1 * a, -1 * b, s] = a ^ 2 + b ^ 2 + s ^ 2 := by
      rw [dot3_vec]; ring
    rw [this]; positivity
  have o12 : dot3 ![1 * a, 1 * b, s] ![-1 * a, -1 * b, s] = 0 := by
    have : dot3 ![1 * a, 1 * b, s] ![-1 * a, -1 * b, s] = s ^ 2 - (a ^ 2 + b ^ 2) := by
      rw [dot3_vec]; ring
    rw [this, hs2, sub_self]
  have hZero : u ![a, b, 0] = 0 :=
    hu.eq_zero_of_plane_vec n1 n2 o12 hPlus hMinus nφ (1 / 2) (-1 / 2)
      (by ring) (by ring) (by ring)
  omega

/-- No value function on real triples obeys the frame rule. -/
private theorem not_isFrameRule_of_one {u : (Fin 3 → ℝ) → ℕ} (hLe : ∀ x, u x ≤ 1)
    (hOne : u ![1, 0, 0] = 1) : ¬ IsFrameRule u := by
  intro hu
  obtain ⟨γ, hγ, hγ2⟩ : ∃ γ : ℝ, 0 < γ ∧ 3 * (1 + γ ^ 2) = γ * 7 := by
    refine ⟨(7 + √13) / 6, by positivity, ?_⟩
    have h13 : √13 ^ 2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 12) * h13
  have h1 : u ![5, 2, 0] = 1 := by
    have h := hu.step hLe (a := 1) (b := 0) (p := 5) (q := 2) (γ := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hOne
    norm_num at h
    exact h
  have h2 : u ![21, 20, 0] = 1 := by
    have h := hu.step hLe (a := 5) (b := 2) (p := 5) (q := 2) (γ := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
    norm_num at h
    exact h
  have h3 : u ![87, 203, 0] = 1 := by
    have h := hu.step hLe (a := 21) (b := 20) (p := 7) (q := 3) (γ := γ) (by norm_num)
      (by norm_num) (by norm_num) hγ hγ2 h2
    norm_num at h
    exact h
  have h4 : u ![0, 1682, 0] = 1 := by
    have h := hu.step hLe (a := 87) (b := 203) (p := 7) (q := 3) (γ := γ) (by norm_num)
      (by norm_num) (by norm_num) hγ hγ2 h3
    norm_num at h
    exact h
  have h5 : u ![0, 1682, 0] = 0 :=
    hu.eq_zero_of_perp (x := ![1, 0, 0]) (by rw [dot3_vec]; norm_num)
      (by rw [dot3_vec]; norm_num) (by rw [dot3_vec]; norm_num) hOne
  omega

/-! ### Transfer to an inner-product space -/

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The normalized real combination of three vectors with coefficients `x`. -/
private noncomputable def emb3 (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (e : Fin 3 → E) (x : Fin 3 → ℝ) : E :=
  ∑ l, ((x l / √(dot3 x x) : ℝ) : 𝕜) • e l

private theorem inner_emb3 {e : Fin 3 → E} (he : Orthonormal 𝕜 e) (x y : Fin 3 → ℝ) :
    inner 𝕜 (emb3 𝕜 e x) (emb3 𝕜 e y) =
      ((dot3 x y / (√(dot3 x x) * √(dot3 y y)) : ℝ) : 𝕜) := by
  have hReal : ∑ l, x l / √(dot3 x x) * (y l / √(dot3 y y)) =
      dot3 x y / (√(dot3 x x) * √(dot3 y y)) := by
    simp only [div_mul_div_comm, ← Finset.sum_div]
    rw [Fin.sum_univ_three]
    rfl
  rw [emb3, emb3, he.inner_sum, ← hReal]
  simp only [RCLike.conj_ofReal, map_sum, map_mul]

private theorem dot3_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ dot3 x x := by
  unfold dot3
  positivity

private theorem emb3_family_orthonormal {m : ℕ} {e : Fin 3 ⊕ Fin m → E} (he : Orthonormal 𝕜 e)
    (f : Fin 3 → Fin 3 → ℝ) (hNe : ∀ i, dot3 (f i) (f i) ≠ 0)
    (hOrth : ∀ i j, i ≠ j → dot3 (f i) (f j) = 0) :
    Orthonormal 𝕜 (Sum.elim (fun i => emb3 𝕜 (e ∘ Sum.inl) (f i)) (e ∘ Sum.inr)) := by
  classical
  have hl : Orthonormal 𝕜 (e ∘ Sum.inl) := he.comp _ Sum.inl_injective
  rw [orthonormal_iff_ite] at he ⊢
  rintro (i | k) (j | l)
  · simp only [Sum.elim_inl, Sum.inl.injEq]
    rw [inner_emb3 hl]
    split_ifs with hij
    · subst hij
      rw [Real.mul_self_sqrt (dot3_self_nonneg _), div_self (hNe i), RCLike.ofReal_one]
    · rw [hOrth i j hij, zero_div, RCLike.ofReal_zero]
  · simp [emb3, sum_inner, inner_smul_left, he]
  · simp [emb3, inner_sum, inner_smul_right, he]
  · simpa using he (Sum.inr k) (Sum.inr l)

/-- **QA-12 · Kochen–Specker theorem, `dim ≥ 3`.** On a real or complex inner-product space of
finite dimension at least three there is no Kochen–Specker value assignment. -/
theorem kochen_specker_of_three_le [FiniteDimensional 𝕜 E] (hdim : 3 ≤ finrank 𝕜 E)
    (v : E → ℕ) : ¬ IsKSAssignment 𝕜 v := by
  intro hv
  obtain ⟨m, hm⟩ : ∃ m, finrank 𝕜 E = 3 + m := ⟨_, (Nat.add_sub_cancel' hdim).symm⟩
  let σ : Fin 3 ⊕ Fin m ≃ Fin (finrank 𝕜 E) := finSumFinEquiv.trans (finCongr hm.symm)
  have hcard : Fintype.card (Fin 3 ⊕ Fin m) = finrank 𝕜 E := by simp [hm]
  have he₀ : Orthonormal 𝕜 ((stdOrthonormalBasis 𝕜 E) ∘ σ) :=
    (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ σ.injective
  have hsum₀ := hv.sum_eq_one he₀ hcard
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum₀ ▸ one_ne_zero)
  let τ := Equiv.swap (Sum.inl 0 : Fin 3 ⊕ Fin m) a
  have he : Orthonormal 𝕜 ((stdOrthonormalBasis 𝕜 E) ∘ σ ∘ τ) := he₀.comp _ τ.injective
  set e := (stdOrthonormalBasis 𝕜 E) ∘ σ ∘ τ with he_def
  have hsum := hv.sum_eq_one he hcard
  rw [Fintype.sum_sum_type] at hsum
  have h0 : v (e (Sum.inl 0)) ≠ 0 := by simpa [e, τ] using ha
  have h0' : v (e (Sum.inl 0)) = 1 := by
    have := hv.1 (e (Sum.inl 0))
    omega
  have hrest : ∑ k, v (e (Sum.inr k)) = 0 := by
    have : 1 ≤ ∑ i : Fin 3, v (e (Sum.inl i)) :=
      le_trans (Nat.one_le_iff_ne_zero.2 h0)
        (Finset.single_le_sum (f := fun i => v (e (Sum.inl i))) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ 0))
    omega
  let u : (Fin 3 → ℝ) → ℕ := fun x => v (emb3 𝕜 (e ∘ Sum.inl) x)
  have huOne : u ![1, 0, 0] = 1 := by
    have : emb3 𝕜 (e ∘ Sum.inl) ![1, 0, 0] = e (Sum.inl 0) := by
      simp [emb3, dot3, Fin.sum_univ_three]
    simpa [u, this] using h0'
  refine not_isFrameRule_of_one (u := u) (fun x => hv.1 _) huOne ?_
  intro x y z hx hy hz hxy hxz hyz
  have hOrth : ∀ i j, i ≠ j →
      dot3 ((![x, y, z] : Fin 3 → Fin 3 → ℝ) i) ((![x, y, z] : Fin 3 → Fin 3 → ℝ) j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hxy
    · exact hxz
    · exact (dot3_comm y x).trans hxy
    · exact absurd rfl hij
    · exact hyz
    · exact (dot3_comm z x).trans hxz
    · exact (dot3_comm z y).trans hyz
    · exact absurd rfl hij
  have hNe : ∀ i, dot3 ((![x, y, z] : Fin 3 → Fin 3 → ℝ) i)
      ((![x, y, z] : Fin 3 → Fin 3 → ℝ) i) ≠ 0 := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have h := hv.sum_eq_one (emb3_family_orthonormal he _ hNe hOrth) hcard
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hrest, add_zero,
    Fin.sum_univ_three] at h
  exact h

/-! ### Dimensions zero, one and two -/

/-- In dimension zero the empty basis has value sum zero, so there is no assignment. -/
theorem not_isKSAssignment_of_finrank_eq_zero (hdim : finrank 𝕜 E = 0) (v : E → ℕ) :
    ¬ IsKSAssignment 𝕜 v := by
  intro hv
  have h := hv.2 ∅ ⟨by rintro ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x),
    by rintro ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)⟩ (by rw [hdim, Finset.card_empty])
  simp at h

/-- In dimension one the constant value one is an assignment. -/
theorem isKSAssignment_one_of_finrank_eq_one (hdim : finrank 𝕜 E = 1) :
    IsKSAssignment 𝕜 (fun _ : E => 1) := by
  refine ⟨fun _ => le_rfl, fun B _ hB => ?_⟩
  rw [Finset.sum_const, hB, hdim]
  rfl

/-- Scalar core of the two-dimensional assignment. For orthonormal `(a, b)`, `(c, d)` in `ℂ²` the
moduli are exchanged, and in the tie case the phase `c̄ d` is the negative of `ā b`. -/
private theorem ksTwo_scalar {a b c d : ℂ} (h1 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (h2 : ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1)
    (h12 : starRingEnd ℂ a * c + starRingEnd ℂ b * d = 0) :
    ‖c‖ = ‖b‖ ∧ ‖d‖ = ‖a‖ ∧
      (‖a‖ = ‖b‖ → starRingEnd ℂ c * d = -(starRingEnd ℂ a * b)) := by
  have hN : ‖a‖ * ‖c‖ = ‖b‖ * ‖d‖ := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_left h12)
    simpa [norm_mul, norm_neg, Complex.norm_conj] using h
  have hSq : ‖a‖ ^ 2 * ‖c‖ ^ 2 = ‖b‖ ^ 2 * ‖d‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow, hN]
  have hc2 : ‖c‖ ^ 2 = ‖b‖ ^ 2 := by
    have hb : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
    have hd : ‖d‖ ^ 2 = 1 - ‖c‖ ^ 2 := by linarith
    rw [hb, hd] at hSq
    nlinarith [hSq]
  have hd2 : ‖d‖ ^ 2 = ‖a‖ ^ 2 := by linarith
  have hc := (sq_eq_sq₀ (norm_nonneg c) (norm_nonneg b)).1 hc2
  have hd := (sq_eq_sq₀ (norm_nonneg d) (norm_nonneg a)).1 hd2
  refine ⟨hc, hd, fun hab => ?_⟩
  have ha0 : ((‖a‖ : ℂ) ^ 2) ≠ 0 := by
    have : ‖a‖ ^ 2 ≠ 0 := by
      intro h
      rw [← hab, h] at h1
      norm_num at h1
    exact_mod_cast this
  have hA : starRingEnd ℂ a * a = (‖a‖ : ℂ) ^ 2 := Complex.conj_mul' a
  have hD : starRingEnd ℂ d * d = (‖a‖ : ℂ) ^ 2 := by rw [Complex.conj_mul' d, hd]
  have hConj : a * starRingEnd ℂ c + b * starRingEnd ℂ d = 0 := by
    have h := congrArg (starRingEnd ℂ) h12
    simpa using h
  apply mul_left_cancel₀ ha0
  linear_combination (starRingEnd ℂ a * d) * hConj - (starRingEnd ℂ c * d) * hA -
    (starRingEnd ℂ a * b) * hD

/-- In dimension two an explicit assignment exists, so the bound three in
`kochen_specker_of_three_le` is sharp. -/
theorem isKSAssignment_ksTwo : IsKSAssignment ℂ ksTwo := by
  classical
  refine ⟨fun x => ?_, fun B hB hCard => ?_⟩
  · unfold ksTwo
    split_ifs <;> simp
  rw [finrank_euclideanSpace_fin] at hCard
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hCard
  have hxB : x ∈ ({x, y} : Finset (EuclideanSpace ℂ (Fin 2))) := by simp
  have hyB : y ∈ ({x, y} : Finset (EuclideanSpace ℂ (Fin 2))) := by simp
  have hx : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    have h : ‖x‖ = 1 := hB.1 ⟨x, hxB⟩
    have h' := EuclideanSpace.norm_sq_eq x
    rw [h, Fin.sum_univ_two] at h'
    linarith
  have hy : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = 1 := by
    have h : ‖y‖ = 1 := hB.1 ⟨y, hyB⟩
    have h' := EuclideanSpace.norm_sq_eq y
    rw [h, Fin.sum_univ_two] at h'
    linarith
  have hOrth : starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1 = 0 := by
    have h : inner ℂ x y = 0 :=
      hB.2 (i := ⟨x, hxB⟩) (j := ⟨y, hyB⟩) fun h => hxy (congrArg Subtype.val h)
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [RCLike.inner_apply, mul_comm] using h
  obtain ⟨h0, h1, hTie⟩ := ksTwo_scalar hx hy hOrth
  rw [Finset.sum_pair hxy]
  unfold ksTwo
  rw [h0, h1]
  rcases lt_trichotomy ‖x 0‖ ‖x 1‖ with hlt | heq | hgt
  · rw [if_neg, if_pos (Or.inl hlt)]
    rintro (h | ⟨h, -⟩)
    · exact lt_asymm h hlt
    · exact hlt.ne h
  · have hPhase := hTie heq
    have hNe : starRingEnd ℂ (x 0) * x 1 ≠ 0 := by
      intro hz
      have h := congrArg norm hz
      rw [norm_mul, Complex.norm_conj, ← heq, norm_zero] at h
      have h00 : ‖x 0‖ = 0 := mul_self_eq_zero.1 h
      rw [← heq, h00] at hx
      norm_num at hx
    rw [hPhase]
    simp only [heq, eq_self_iff_true, lt_irrefl, false_or, true_and, Complex.neg_re, Complex.neg_im]
    set w := starRingEnd ℂ (x 0) * x 1
    rcases lt_trichotomy w.re 0 with hr | hr | hr
    · rw [if_neg, if_pos (Or.inl (neg_pos.2 hr))]
      rintro (h | ⟨h, -⟩) <;> linarith
    · have hi : w.im ≠ 0 := fun hi => hNe (Complex.ext hr hi)
      rcases lt_or_gt_of_ne hi with hi | hi
      · rw [if_neg, if_pos (Or.inr ⟨neg_eq_zero.2 hr, neg_pos.2 hi⟩)]
        rintro (h | ⟨-, h⟩) <;> linarith
      · rw [if_pos (Or.inr ⟨hr, hi⟩), if_neg]
        rintro (h | ⟨-, h⟩) <;> linarith
    · rw [if_pos (Or.inl hr), if_neg]
      rintro (h | ⟨h, -⟩) <;> linarith
  · rw [if_pos (Or.inl hgt), if_neg]
    rintro (h | ⟨h, -⟩)
    · exact lt_asymm h hgt
    · exact hgt.ne h

end Coelestis.AdvancedQuantum
