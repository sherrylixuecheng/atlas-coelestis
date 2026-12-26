import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import ChemPaperLib.Electrochemistry.Marcus

/-!
# OR-05 · Where the Bell–Evans–Polanyi barrier is monotone

**Theory.** `marcusBarrier λ ΔE = (λ + ΔE)²/(4λ)` is the energy of the crossing of two equal
parabolas above the reactant minimum.

**Results.** For `λ > 0` and `x < y` the barrier grows from `x` to `y` exactly when
`x + y > -2λ` (`marcusBarrier_lt_iff`), so it is strictly increasing on `[c, ∞)` exactly when
`-λ ≤ c` (`marcusBarrier_strictMonoOn_iff`) and not on the whole line (`bep_not_strictMono`).
The failure belongs to the diabatic crossing. For the highest point of the lower curve
`min (R x) (P x + d)` along any path set `S`, a shift of the product curve changes the barrier
monotonically and with slope between 0 and 1 (`envelope_barrier_bounds`), for arbitrary shapes.

**Proof sketch.** Factor the difference of squares; compare the minimum pointwise.

**Not covered.** Electronic coupling, tunnelling, several dimensions.
Catalogue id: OR-05 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus

/-- Exact comparison of two diabatic barriers. -/
theorem marcusBarrier_lt_iff {lam x y : ℝ} (hlam : 0 < lam) (hxy : x < y) :
    marcusBarrier lam x < marcusBarrier lam y ↔ -(2 * lam) < x + y := by
  have hDiff : marcusBarrier lam y - marcusBarrier lam x =
      (y - x) / (4 * lam) * (2 * lam + (x + y)) := by
    unfold marcusBarrier
    ring
  have hPos : 0 < (y - x) / (4 * lam) := div_pos (sub_pos.mpr hxy) (by positivity)
  constructor
  · intro h
    have h1 : 0 < (y - x) / (4 * lam) * (2 * lam + (x + y)) := by linarith
    have h2 := (mul_pos_iff_of_pos_left hPos).mp h1
    linarith
  · intro h
    have h1 := mul_pos hPos (show 0 < 2 * lam + (x + y) by linarith)
    linarith

/-- The barrier increases on `[c, ∞)` exactly when `c` is not below `-λ`. -/
theorem marcusBarrier_strictMonoOn_iff {lam c : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (marcusBarrier lam) (Set.Ici c) ↔ -lam ≤ c := by
  constructor
  · intro h
    by_contra hc
    have hc' : c < -lam := not_le.mp hc
    have h1 := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc'.le) hc'
    have h2 := (marcusBarrier_lt_iff hlam hc').mp h1
    linarith
  · intro hc x hx y hy hxy
    have hx' : c ≤ x := hx
    exact (marcusBarrier_lt_iff hlam hxy).mpr (by linarith)

/-- For `λ = 1` the barrier is `1/4` at `ΔE = -2` and `0` at `ΔE = -1`. -/
theorem bep_not_strictMono :
    marcusBarrier 1 (-2) = 1 / 4 ∧ marcusBarrier 1 (-1) = 0 ∧ ¬ Monotone (marcusBarrier 1) := by
  have h2 : marcusBarrier 1 (-2) = 1 / 4 := by norm_num [marcusBarrier]
  have h1 : marcusBarrier 1 (-1) = 0 := by norm_num [marcusBarrier]
  refine ⟨h2, h1, fun h => ?_⟩
  have h3 := h (show (-2 : ℝ) ≤ -1 by norm_num)
  rw [h1, h2] at h3
  norm_num at h3

/-- Bell–Evans–Polanyi bounds for the lower envelope of arbitrary curves: raising the product
curve by `d₂ - d₁ ≥ 0` raises the highest point of the lower curve by between `0` and
`d₂ - d₁`. -/
theorem envelope_barrier_bounds {X : Type*} {S : Set X} {R P : X → ℝ} {d₁ d₂ b₁ b₂ : ℝ}
    (hd : d₁ ≤ d₂) (h₁ : IsLUB ((fun x => min (R x) (P x + d₁)) '' S) b₁)
    (h₂ : IsLUB ((fun x => min (R x) (P x + d₂)) '' S) b₂) :
    b₁ ≤ b₂ ∧ b₂ ≤ b₁ + (d₂ - d₁) := by
  constructor
  · refine h₁.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h : min (R x) (P x + d₂) ≤ b₂ := h₂.1 ⟨x, hx, rfl⟩
    exact le_trans (min_le_min le_rfl (by linarith)) h
  · refine h₂.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h : min (R x) (P x + d₁) ≤ b₁ := h₁.1 ⟨x, hx, rfl⟩
    show min (R x) (P x + d₂) ≤ b₁ + (d₂ - d₁)
    rcases min_cases (R x) (P x + d₁) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at h
      exact le_trans (min_le_left _ _) (by linarith)
    · rw [hm] at h
      exact le_trans (min_le_right _ _) (by linarith)

end Coelestis.Organic
