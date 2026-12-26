import GravBootstrap.Bounds
import Mathlib.Tactic

/-!
# QF-50 · Exact range of the first three even moments of a finite gravitational spectrum

Setting: the vendored `Spectrum D` with its coefficients `g0`, `g2`, `g4`, that is, finitely
many states
with `m² ≥ 1`, even spin and weight `≥ 0`. No crossing null constraints are imposed.

`grav_moment_region_iff`: a triple `(a, b, c)` is realized if and only if either all three are
zero, or `0 < a`, `b² ≤ a c`, `0 < b`, `2 c ≤ b`, and `2 c = b` forces `a = 2 b`. So the vendored
inequalities `g2² ≤ g0 g4` and `g4 ≤ g2 / 2` are sharp and, up to that boundary face, complete.

Proof idea: with `x = 1 / (2 m⁴) ∈ (0, 1/2]` and weight `w = 2 ρ / m²` the coefficients are the
moments
of order `0, 1, 2`. For the converse use one atom at `x = 1/2` and one at
`y = (b/2 - c) / (a/2 - b)`.

Catalogue id QF-50. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open GravBootstrap

/-- A spin-zero state with `1 / (2 m⁴) = x` whose contribution to `g0` is `w`. -/
private noncomputable def momentState (x w : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 2) (hw : 0 ≤ w) :
    UVState where
  m2 := √(1 / (2 * x))
  J := 0
  rho := w * √(1 / (2 * x)) / 2
  hm2 := by
    rw [Real.one_le_sqrt, le_div_iff₀ (by positivity)]
    linarith
  hJ := Even.zero
  hrho := by positivity

private theorem momentState_values (x w : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 2) (hw : 0 ≤ w) :
    let st := momentState x w hx hx' hw
    st.rho * Spectrum.k_g0 st.m2 st.J = w ∧ st.rho * Spectrum.k_g2 st.m2 st.J = w * x ∧
      st.rho * Spectrum.k_g4 st.m2 st.J = w * x ^ 2 := by
  intro st
  have hm : 0 < √(1 / (2 * x)) := Real.sqrt_pos.2 (by positivity)
  have hm2 : √(1 / (2 * x)) ^ 2 = 1 / (2 * x) := Real.sq_sqrt (by positivity)
  have hxm : x * (2 * √(1 / (2 * x)) ^ 2) = 1 := by
    rw [hm2]
    field_simp
  change w * √(1 / (2 * x)) / 2 * (2 / √(1 / (2 * x))) = w ∧
    w * √(1 / (2 * x)) / 2 * (1 / √(1 / (2 * x)) ^ 3) = w * x ∧
    w * √(1 / (2 * x)) / 2 * (1 / (2 * √(1 / (2 * x)) ^ 5)) = w * x ^ 2
  set m := √(1 / (2 * x))
  have hxEq : x = 1 / (2 * m ^ 2) := by
    rw [eq_div_iff (by positivity)]
    exact hxm
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · rw [hxEq]
    field_simp <;> ring
  · rw [hxEq]
    field_simp <;> ring

/-- If the `x (1/2 - x)` moment of a list of states vanishes, every state with positive weight
sits at `m² = 1`, so `g0 = 2 g2` on that list. -/
private theorem list_face (l : List UVState)
    (h : (l.map fun st => st.rho * (
        Spectrum.k_g2 st.m2 st.J / 2 - Spectrum.k_g4 st.m2 st.J)).sum ≤ 0) :
    (l.map fun st => st.rho * (
        Spectrum.k_g0 st.m2 st.J - 2 * Spectrum.k_g2 st.m2 st.J)).sum = 0 := by
  have hTerm : ∀ st : UVState,
      0 ≤ st.rho * (Spectrum.k_g2 st.m2 st.J / 2 - Spectrum.k_g4 st.m2 st.J) ∧
      (st.rho * (Spectrum.k_g2 st.m2 st.J / 2 - Spectrum.k_g4 st.m2 st.J) = 0 →
        st.rho * (Spectrum.k_g0 st.m2 st.J - 2 * Spectrum.k_g2 st.m2 st.J) = 0) := by
    intro st
    have hm := st.m2_pos
    have hEq : Spectrum.k_g2 st.m2 st.J / 2 - Spectrum.k_g4 st.m2 st.J =
        (st.m2 ^ 2 - 1) / (2 * st.m2 ^ 5) := by
      simp only [Spectrum.k_g2, Spectrum.k_g4]
      field_simp <;> ring
    have hSq : 0 ≤ st.m2 ^ 2 - 1 := by nlinarith [st.hm2]
    rw [hEq]
    refine ⟨mul_nonneg st.hrho (div_nonneg hSq (by positivity)), fun h0 => ?_⟩
    rcases mul_eq_zero.1 h0 with hρ | hm0
    · rw [hρ, zero_mul]
    · have hOne : st.m2 = 1 := by
        rcases div_eq_zero_iff.1 hm0 with h1 | h1
        · nlinarith [st.hm2]
        · exact absurd h1 (by positivity)
      simp only [Spectrum.k_g0, Spectrum.k_g2, hOne]
      norm_num
  have hNonneg : ∀ t : List UVState,
      0 ≤ (t.map fun st => st.rho * (
          Spectrum.k_g2 st.m2 st.J / 2 - Spectrum.k_g4 st.m2 st.J)).sum := by
    intro t
    induction t with
    | nil => simp
    | cons st tl ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_nonneg (hTerm st).1 ih
  induction l with
  | nil => simp
  | cons st tl ih =>
    rw [List.map_cons, List.sum_cons] at h
    have h1 := (hTerm st).1
    have h2 := hNonneg tl
    rw [List.map_cons, List.sum_cons, (hTerm st).2 (by linarith), ih (by linarith), add_zero]

/-- **QF-50 · Exact moment region for `(g0, g2, g4)`.** -/
theorem grav_moment_region_iff {D : ℕ} (a b c : ℝ) :
    (∃ S : Spectrum D, S.g0 = a ∧ S.g2 = b ∧ S.g4 = c) ↔
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
        (0 < a ∧ 0 < b ∧ b ^ 2 ≤ a * c ∧ 2 * c ≤ b ∧ (2 * c = b → a = 2 * b)) := by
  constructor
  · rintro ⟨S, rfl, rfl, rfl⟩
    have hHankel := S.g2_sq_le_g0_mul_g4
    have hHalf := S.g4_le_half_g2
    have h0 : 0 ≤ S.g0 := S.spectralAvg_nonneg _ fun m hm J _ => by
      have : 0 < m := by linarith
      simp only [Spectrum.k_g0]
      positivity
    have h2 := S.g2_nonneg
    have h4 := S.g4_nonneg
    have hFace : 2 * S.g4 = S.g2 → S.g0 = 2 * S.g2 := by
      intro hEq
      have hLow : S.spectralAvg (fun m J => Spectrum.k_g2 m J / 2 - Spectrum.k_g4 m J) ≤ 0 := by
        rw [Spectrum.spectralAvg_sub S (fun m J => Spectrum.k_g2 m J / 2) Spectrum.k_g4]
        have hHalfAvg : S.spectralAvg (fun m J => Spectrum.k_g2 m J / 2) = 1 / 2 * S.g2 := by
          rw [Spectrum.g2, ← Spectrum.spectralAvg_smul]
          apply Spectrum.spectralAvg_congr
          intro m _ J _
          ring
        rw [hHalfAvg]
        change 1 / 2 * S.g2 - S.g4 ≤ 0
        linarith
      have hTop := list_face S.states hLow
      have hSplit : S.spectralAvg (fun m J => Spectrum.k_g0 m J - 2 * Spectrum.k_g2 m J) =
          S.g0 - 2 * S.g2 := by
        rw [Spectrum.spectralAvg_sub S Spectrum.k_g0 (fun m J => 2 * Spectrum.k_g2 m J),
          Spectrum.spectralAvg_smul]
        rfl
      have : S.g0 - 2 * S.g2 = 0 := hSplit.symm.trans hTop
      linarith
    rcases h2.eq_or_lt with hz | hpos
    · left
      have hc : S.g4 = 0 := by linarith
      exact ⟨by rw [hFace (by linarith)]; linarith, hz.symm, hc⟩
    · right
      have ha : 0 < S.g0 := by
        rcases h0.eq_or_lt with h | h
        · rw [← h, zero_mul] at hHankel
          nlinarith [pow_pos hpos 2]
        · exact h
      exact ⟨ha, hpos, hHankel, by linarith, hFace⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨ha, hb, hHankel, hHalf, hFace⟩)
    · refine ⟨⟨[]⟩, ?_, ?_, ?_⟩ <;>
        simp [Spectrum.g0, Spectrum.g2, Spectrum.g4, Spectrum.spectralAvg]
    · rcases hHalf.eq_or_lt with hEq | hLt
      · -- a single atom at `x = 1/2`
        have haEq := hFace hEq
        obtain ⟨v0, v2, v4⟩ := momentState_values (1 / 2) a (by norm_num) le_rfl ha.le
        refine ⟨⟨[momentState (1 / 2) a (by norm_num) le_rfl ha.le]⟩, ?_, ?_, ?_⟩
        · simp only [Spectrum.g0, Spectrum.spectralAvg, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, v0, add_zero]
        · simp only [Spectrum.g2, Spectrum.spectralAvg, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, v2, add_zero]
          linarith
        · simp only [Spectrum.g4, Spectrum.spectralAvg, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, v4, add_zero]
          linarith
      · -- atoms at `y` and `1/2`
        have hc : 0 < c := by
          by_contra h
          nlinarith [pow_pos hb 2, mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 h)]
        have hGap : 0 < b / 2 - c := by linarith
        have hDen : 0 < a / 2 - b := by
          by_contra h
          have h' : a ≤ 2 * b := by linarith [not_lt.1 h]
          nlinarith [mul_le_mul_of_nonneg_right h' hc.le, mul_pos hb hGap]
        set y := (b / 2 - c) / (a / 2 - b) with hy
        have hyPos : 0 < y := div_pos hGap hDen
        have hyMul : y * (a / 2 - b) = b / 2 - c := div_mul_cancel₀ _ hDen.ne'
        have hyHalf : y < 1 / 2 := by
          rw [hy, div_lt_iff₀ hDen]
          by_contra hNot
          have hLe : a / 4 + c ≤ b := by linarith [not_lt.1 hNot]
          have hSum : 0 ≤ a / 4 + c := by positivity
          have hSq : (a / 4 + c) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hSum hLe 2
          have hZero : (a / 4 - c) ^ 2 ≤ 0 := by nlinarith
          have hac : a / 4 - c = 0 := (pow_eq_zero_iff two_ne_zero).1
            (le_antisymm hZero (sq_nonneg _))
          have ha4 : a = 4 * c := by linarith
          rw [ha4] at hHankel
          have hWide : 0 < b + 2 * c := by positivity
          nlinarith [mul_pos (sub_pos.2 hLt) hWide]
        have hRoom : 0 < 1 / 2 - y := by linarith
        set p := (a / 2 - b) / (1 / 2 - y) with hp
        have hpPos : 0 < p := div_pos hDen hRoom
        have hpMul : p * (1 / 2 - y) = a / 2 - b := div_mul_cancel₀ _ hRoom.ne'
        have hq : 0 ≤ a - p := by
          have h1 : (a - p) * (1 / 2 - y) = b - a * y := by linear_combination -hpMul
          have h2 : 0 ≤ (b - a * y) * (a / 2 - b) := by
            have : (b - a * y) * (a / 2 - b) = a * c - b ^ 2 := by linear_combination (-a) * hyMul
            rw [this]
            linarith
          have h3 : 0 ≤ b - a * y := nonneg_of_mul_nonneg_left h2 hDen
          rw [← h1] at h3
          exact nonneg_of_mul_nonneg_left h3 hRoom
        obtain ⟨v0, v2, v4⟩ := momentState_values y p hyPos hyHalf.le hpPos.le
        obtain ⟨u0, u2, u4⟩ := momentState_values (1 / 2) (a - p) (by norm_num) le_rfl hq
        refine ⟨⟨[momentState y p hyPos hyHalf.le hpPos.le,
          momentState (1 / 2) (a - p) (by norm_num) le_rfl hq]⟩, ?_, ?_, ?_⟩
        · simp only [Spectrum.g0, Spectrum.spectralAvg, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, v0, u0]
          ring
        · simp only [Spectrum.g2, Spectrum.spectralAvg, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, v2, u2]
          linear_combination -hpMul
        · simp only [Spectrum.g4, Spectrum.spectralAvg, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, v4, u4]
          linear_combination (-(y + 1 / 2)) * hpMul - hyMul

end Coelestis.QuantumFieldTheory
