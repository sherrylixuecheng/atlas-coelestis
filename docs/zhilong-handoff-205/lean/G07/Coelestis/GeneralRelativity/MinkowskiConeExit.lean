import Coelestis.GeneralRelativity.PenroseSingularity
import Mathlib.Tactic

/-!
# Chronological exit at the focusing bound: a Minkowski cone and closed regularity (GR-52)

GR-52.2 refutes the exit statement at `T = m / a` on the ordered real line. Here the same failure
occurs in Minkowski space. The ingoing radial null ray from the round sphere of radius `r₀` at
time zero reaches the tip at parameter `r₀`. The tip lies in the causal future of the sphere and
outside its chronological future. With `m = 2`, `a = 2 / r₀` and `θ s = -2 / (r₀ - s)` all
hypotheses of GR-52.1 hold and `m / a = r₀`.

If the expansion is differentiable on the closed interval `[0, T]` for a horismos segment, the
bound becomes strict and the generator has left by `T = m / a` itself.

Setting: `ℝ × E` with `E` a real normed space; the physical case is Euclidean three-space, where
`θ` is the expansion of the cone. The value of `θ` is given, not derived from a congruence.
Proof sketch: triangle inequality for the causal relations; `1/θ - s/m` is nondecreasing.
Catalogue id: GR-52. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set

/-- Points reached from the sphere of radius `r₀` at time zero with speed below one. -/
def sphereChronologicalFuture (E : Type*) [NormedAddCommGroup E] (r₀ : ℝ) : Set (ℝ × E) :=
  {p | ∃ x : E, ‖x‖ = r₀ ∧ ‖p.2 - x‖ < p.1}

/-- Points reached from the sphere of radius `r₀` at time zero with speed at most one. -/
def sphereCausalFuture (E : Type*) [NormedAddCommGroup E] (r₀ : ℝ) : Set (ℝ × E) :=
  {p | ∃ x : E, ‖x‖ = r₀ ∧ ‖p.2 - x‖ ≤ p.1}

/-- The causal relation of Minkowski space `ℝ × E`. -/
def flatCausal {E : Type*} [NormedAddCommGroup E] (p q : ℝ × E) : Prop :=
  ‖q.2 - p.2‖ ≤ q.1 - p.1

/-- The ingoing radial null ray that starts at `r₀ • n`. -/
def ingoingRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r₀ : ℝ) (n : E) (s : ℝ) :
    ℝ × E := (s, (r₀ - s) • n)

/-- A horismos segment with expansion regular on a closed interval is shorter than `m / a`. -/
theorem riccati_closed_interval_lt {θ dθ : ℝ → ℝ} {m a T : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hT : 0 ≤ T) (hInitial : θ 0 ≤ -a)
    (hDeriv : ∀ s ∈ Icc 0 T, HasDerivAt θ (dθ s) s)
    (hRiccati : ∀ s ∈ Icc 0 T, dθ s ≤ -(θ s) ^ 2 / m) : T < m / a := by
  have hCont : ContinuousOn θ (Icc 0 T) :=
    fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt
  have hAnti : AntitoneOn θ (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := dθ) (convex_Icc 0 T) hCont
    · exact fun s hs => (hDeriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have h := hRiccati s (interior_subset hs)
      have h2 : -(θ s) ^ 2 / m ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hm.le
      linarith
  have hZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hNeg (s : ℝ) (hs : s ∈ Icc 0 T) : θ s < 0 := by
    have := hAnti hZero hs hs.1
    linarith
  have hF (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun x => (θ x)⁻¹ - x / m) (-dθ s / θ s ^ 2 - 1 / m) s :=
    ((hDeriv s hs).fun_inv (hNeg s hs).ne).fun_sub ((hasDerivAt_id' s).div_const m)
  have hMono : MonotoneOn (fun x => (θ x)⁻¹ - x / m) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => -dθ s / θ s ^ 2 - 1 / m) (convex_Icc 0 T)
      (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    · exact fun s hs => (hF s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hSq : 0 < θ s ^ 2 := sq_pos_of_neg (hNeg s hs')
      have h := hRiccati s hs'
      rw [neg_div] at h
      rw [sub_nonneg, le_div_iff₀ hSq]
      calc 1 / m * θ s ^ 2 = θ s ^ 2 / m := by ring
        _ ≤ -dθ s := by linarith
  have hEnd : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have h := hMono hZero hEnd hT
  simp only [zero_div, sub_zero] at h
  have hFinal : (θ T)⁻¹ < 0 := inv_lt_zero.mpr (hNeg T hEnd)
  have hStart : -(1 / a) ≤ (θ 0)⁻¹ := by
    have h1 : (-(θ 0))⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith)
    rw [inv_neg] at h1
    rw [one_div]
    linarith
  have hBound : T / m < 1 / a := by linarith
  rw [div_lt_div_iff₀ hm ha] at hBound
  rw [lt_div_iff₀ ha]
  linarith

/-- With the expansion regular on the closed horismos segment, exit holds at `T = m / a` too. -/
theorem chronological_exit_at_bound_of_closed_regular
    {M : Type*} {I J : Set M} (causal : M → M → Prop) (γ : ℝ → M)
    (hFuture : ∀ s, 0 ≤ s → γ s ∈ J)
    (hCausal : ∀ s t, 0 ≤ s → s ≤ t → causal (γ s) (γ t))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hExpansion : ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, γ s ∈ J \ I) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -a ∧
        (∀ s ∈ Icc 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Icc 0 T, dθ s ≤ -(θ s) ^ 2 / m))
    {T : ℝ} (hLate : m / a ≤ T) : γ T ∈ I := by
  by_contra hNot
  have hT : 0 ≤ T := (div_pos hm ha).le.trans hLate
  have hSegment : ∀ s ∈ Icc 0 T, γ s ∈ J \ I := fun s hs =>
    ⟨hFuture s hs.1, fun hI => hNot (hPushUp _ hI _ (hCausal s T hs.1 hs.2))⟩
  obtain ⟨θ, dθ, hInitial, hDeriv, hRiccati⟩ := hExpansion T hT hSegment
  exact absurd (riccati_closed_interval_lt hm ha hT hInitial hDeriv hRiccati) (not_lt.mpr hLate)

private theorem ray_exits_after_tip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ : ℝ} {n : E} (hUnit : ‖n‖ = 1) (hRadius : 0 < r₀) {s : ℝ} (hs : r₀ < s) :
    ingoingRay r₀ n s ∈ sphereChronologicalFuture E r₀ := by
  refine ⟨(-r₀) • n, ?_, ?_⟩
  · rw [norm_smul, hUnit, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hRadius]
  · change ‖(r₀ - s) • n - (-r₀) • n‖ < s
    rw [← sub_smul, norm_smul, hUnit, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- The ingoing cone of a round sphere in Minkowski space satisfies the hypotheses of the
Riccati exit theorem with `m = 2` and `a = 2 / r₀`, and its tip, at `m / a = r₀`, is outside
the chronological future of the sphere. -/
theorem minkowski_cone_exit_fails_at_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ : ℝ} {n : E} (hUnit : ‖n‖ = 1) (hRadius : 0 < r₀) :
    (∀ s, 0 ≤ s → ingoingRay r₀ n s ∈ sphereCausalFuture E r₀) ∧
    (∀ s t, 0 ≤ s → s ≤ t → flatCausal (ingoingRay r₀ n s) (ingoingRay r₀ n t)) ∧
    (∀ p ∈ sphereChronologicalFuture E r₀, ∀ q, flatCausal p q →
      q ∈ sphereChronologicalFuture E r₀) ∧
    (∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, ingoingRay r₀ n s ∈
        sphereCausalFuture E r₀ \ sphereChronologicalFuture E r₀) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -(2 / r₀) ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s) ^ 2 / 2)) ∧
    2 / (2 / r₀) = r₀ ∧
    ingoingRay r₀ n r₀ ∉ sphereChronologicalFuture E r₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨r₀ • n, ?_, ?_⟩
    · rw [norm_smul, hUnit, mul_one, Real.norm_eq_abs, abs_of_pos hRadius]
    · change ‖(r₀ - s) • n - r₀ • n‖ ≤ s
      rw [← sub_smul, norm_smul, hUnit, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  · intro s t _ hst
    change ‖(r₀ - t) • n - (r₀ - s) • n‖ ≤ t - s
    rw [← sub_smul, norm_smul, hUnit, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rintro p ⟨x, hx, hp⟩ q hpq
    refine ⟨x, hx, ?_⟩
    have hTriangle : ‖q.2 - x‖ ≤ ‖q.2 - p.2‖ + ‖p.2 - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hStep : ‖q.2 - p.2‖ ≤ q.1 - p.1 := hpq
    linarith
  · intro T hT hSegment
    have hEnd : T ≤ r₀ := by
      by_contra hLate
      exact (hSegment T ⟨hT, le_rfl⟩).2
        (ray_exits_after_tip hUnit hRadius (lt_of_not_ge hLate))
    refine ⟨fun s => -2 / (r₀ - s), fun s => -2 / (r₀ - s) ^ 2, ?_, ?_, ?_⟩
    · apply le_of_eq
      simp only [sub_zero]
      ring
    · intro s hs
      have hDenom : r₀ - s ≠ 0 := (sub_pos.mpr (hs.2.trans_le hEnd)).ne'
      have h := (hasDerivAt_const s (-2 : ℝ)).fun_div ((hasDerivAt_id' s).const_sub r₀) hDenom
      refine h.congr_deriv ?_
      ring
    · intro s _
      apply le_of_eq
      simp only [div_pow]
      ring
  · field_simp
  · rintro ⟨x, hx, hp⟩
    change ‖(r₀ - r₀) • n - x‖ < r₀ at hp
    rw [sub_self, zero_smul, zero_sub, norm_neg, hx] at hp
    exact lt_irrefl _ hp

end Coelestis.GeneralRelativity
