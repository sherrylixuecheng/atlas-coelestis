import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# RT-06 · Variational transition-state theory bound from trajectory crossings

**Theory.** Transition-state theory (Wigner 1938; Horiuti 1938) estimates the reaction rate by the
one-way flux of trajectories crossing a dividing surface from the reactant to the product side.
Every reactive trajectory crosses the surface forward at least once, so the one-way flux counts
every reactive trajectory at least once and the TST rate bounds the exact rate from above, for
every dividing surface. Equality holds exactly when no reactive trajectory recrosses and no
non-reactive trajectory crosses. The best bound is the smallest one over all surfaces (variational
TST, Keck 1967).

**Setting (version).** Discrete time, one reaction coordinate, a finite weighted ensemble.
A trajectory is a finite sequence `x 0, …, x T` of reals (`x : ℕ → ℝ`, length `T`; values beyond
`T` are ignored). A dividing surface is a threshold `s`; the product side of `s` is `s ≤ y`. A step
`i < T` is a forward crossing of `s` if `x i < s ≤ x (i+1)` and a backward crossing if
`x (i+1) < s ≤ x i`. With region boundaries `a ≤ b`, a trajectory is reactive if it starts in the
reactant region (`x 0 < a`) and ends in the product region (`b < x T`); admissible surfaces are
`s ∈ [a, b]`. The ensemble is a finite type `ι` of trajectories `X i` with lengths `T i` and
nonnegative weights `w i` (explicit hypothesis `hW`). The exact rate numerator is the reactive
weight `∑ w i [i reactive]`; the TST rate numerator through `s` is the forward-crossing flux
`∑ w i · #forward_i(s)`.

**Results (all derived; no rate inequality is assumed).**
* `crossings_telescope`: `#forward − #backward = [s ≤ x T] − [s ≤ x 0]` for any trajectory.
* `reactive_forward_eq`, `one_le_forwardCrossings_of_reactive`: a reactive trajectory has
  `#forward(s) = #backward(s) + 1 ≥ 1` for every `s ∈ [a, b]`.
* `reactiveFlux_le_tstFlux`: the TST upper bound `k ≤ k_TST(s)` for every `s ∈ [a, b]`.
* `reactiveFlux_eq_tstFlux_iff`: equality iff every positive-weight trajectory crosses forward
  exactly once if reactive and never if not; `reactiveFlux_eq_tstFlux_iff_of_start`: when all
  trajectories start in the reactant region, equality iff no positive-weight trajectory crosses
  backward and every positive-weight trajectory with a forward crossing is reactive.
* `reactiveFlux_le_iInf_tstFlux`: the variational bound `k ≤ ⨅ s ∈ [a, b], k_TST(s)`.
* `tstFlux_range_finite`, `exists_variational_surface`: `k_TST` takes finitely many values, so the
  infimum over `[a, b]` is attained at some surface `s*`, which still bounds `k`.

**Proof sketch.** Per step, `[fwd] − [bwd] = side(x (i+1)) − side(x i)`; summing telescopes.
Reactivity fixes the two end sides. Termwise `w i [reactive] ≤ w i · #forward` and summation give
the bound; equality of a sum of termwise inequalities holds iff every term is equal. Forward counts
are bounded by the lengths, so the flux factors through a finite set of count vectors.

**Not covered.** Continuous-time or phase-space dynamics and the equilibrium (Boltzmann) weighting
that turns the one-way flux into a free-energy expression; multidimensional or curved dividing
surfaces; the free-energy form `C exp(−βW(s))` of the one-dimensional TST rate; quantum
(tunnelling) violations; microcanonical VTST; transmission-coefficient corrections; normalization
by the reactant population.

Catalogue id: RT-06. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Finset

/-- Side indicator of the dividing surface `s`: `1` on the product side `s ≤ y`, `0` on the
reactant side `y < s`. -/
noncomputable def productSide (s y : ℝ) : ℤ := if s ≤ y then 1 else 0

/-- Number of forward crossings of the surface `s` by the trajectory `x 0, …, x T`: steps `i < T`
with `x i < s ≤ x (i+1)`. -/
noncomputable def forwardCrossings (x : ℕ → ℝ) (T : ℕ) (s : ℝ) : ℕ :=
  ((range T).filter (fun i => x i < s ∧ s ≤ x (i + 1))).card

/-- Number of backward crossings of the surface `s` by the trajectory `x 0, …, x T`: steps `i < T`
with `x (i+1) < s ≤ x i`. -/
noncomputable def backwardCrossings (x : ℕ → ℝ) (T : ℕ) (s : ℝ) : ℕ :=
  ((range T).filter (fun i => s ≤ x i ∧ x (i + 1) < s)).card

/-- A trajectory `x 0, …, x T` is reactive for the region boundaries `a ≤ b` if it starts in the
reactant region `x 0 < a` and ends in the product region `b < x T`. -/
abbrev IsReactive (a b : ℝ) (x : ℕ → ℝ) (T : ℕ) : Prop := x 0 < a ∧ b < x T

/-- Exact rate numerator of a finite weighted ensemble: the total weight of reactive
trajectories. -/
noncomputable def reactiveFlux {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) : ℝ :=
  ∑ i, if IsReactive a b (X i) (T i) then w i else 0

/-- TST rate numerator through the surface `s`: the weighted one-way forward-crossing flux. -/
noncomputable def tstFlux {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → ℕ → ℝ) (T : ι → ℕ)
    (s : ℝ) : ℝ :=
  ∑ i, w i * (forwardCrossings (X i) (T i) s : ℝ)

/-- Telescoping identity: forward minus backward crossings equals the change of side between the
end points. -/
theorem crossings_telescope (x : ℕ → ℝ) (T : ℕ) (s : ℝ) :
    (forwardCrossings x T s : ℤ) - backwardCrossings x T s =
      productSide s (x T) - productSide s (x 0) := by
  unfold forwardCrossings backwardCrossings
  rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib,
    ← sum_range_sub (fun i => productSide s (x i))]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [productSide, ← not_le]
  by_cases h0 : s ≤ x i <;> by_cases h1 : s ≤ x (i + 1) <;> simp [h0, h1]

/-- A reactive trajectory crosses every admissible surface forward exactly once more than
backward. -/
theorem reactive_forward_eq (a b s : ℝ) (x : ℕ → ℝ) (T : ℕ) (hReact : IsReactive a b x T)
    (hsa : a ≤ s) (hsb : s ≤ b) :
    forwardCrossings x T s = backwardCrossings x T s + 1 := by
  have hTel := crossings_telescope x T s
  have hEnd : productSide s (x T) = 1 := by
    unfold productSide; rw [ite_eq_left (by linarith [hReact.2])]
  have hStart : productSide s (x 0) = 0 := by
    unfold productSide; rw [ite_eq_right (not_le.mpr (by linarith [hReact.1]))]
  rw [hEnd, hStart] at hTel
  omega

/-- A reactive trajectory crosses every admissible surface forward at least once. -/
theorem one_le_forwardCrossings_of_reactive (a b s : ℝ) (x : ℕ → ℝ) (T : ℕ)
    (hReact : IsReactive a b x T) (hsa : a ≤ s) (hsb : s ≤ b) :
    1 ≤ forwardCrossings x T s := by
  rw [reactive_forward_eq a b s x T hReact hsa hsb]
  omega

private lemma reactive_term_le (a b s : ℝ) (x : ℕ → ℝ) (T : ℕ) (wi : ℝ) (hW : 0 ≤ wi)
    (hsa : a ≤ s) (hsb : s ≤ b) :
    (if IsReactive a b x T then wi else 0) ≤ wi * (forwardCrossings x T s : ℝ) := by
  split_ifs with hR
  · have hOne : (1 : ℝ) ≤ forwardCrossings x T s := by
      exact_mod_cast one_le_forwardCrossings_of_reactive a b s x T hR hsa hsb
    calc wi = wi * 1 := (mul_one wi).symm
      _ ≤ wi * (forwardCrossings x T s : ℝ) := mul_le_mul_of_nonneg_left hOne hW
  · exact mul_nonneg hW (Nat.cast_nonneg _)

/-- TST upper bound: for nonnegative weights, the reactive weight is at most the one-way
forward-crossing flux through every admissible surface. -/
theorem reactiveFlux_le_tstFlux {ι : Type*} [Fintype ι] (a b s : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hsa : a ≤ s) (hsb : s ≤ b) :
    reactiveFlux a b w X T ≤ tstFlux w X T s :=
  sum_le_sum (fun i _ => reactive_term_le a b s (X i) (T i) (w i) (hW i) hsa hsb)

/-- Equality in the TST bound holds iff every positive-weight trajectory crosses `s` forward
exactly once if it is reactive and not at all if it is not. -/
theorem reactiveFlux_eq_tstFlux_iff {ι : Type*} [Fintype ι] (a b s : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hsa : a ≤ s) (hsb : s ≤ b) :
    reactiveFlux a b w X T = tstFlux w X T s ↔
      ∀ i, 0 < w i →
        forwardCrossings (X i) (T i) s = if IsReactive a b (X i) (T i) then 1 else 0 := by
  unfold reactiveFlux tstFlux
  rw [sum_eq_sum_iff_of_le (fun i _ => reactive_term_le a b s (X i) (T i) (w i) (hW i) hsa hsb)]
  simp only [mem_univ, true_implies]
  refine forall_congr' (fun i => ?_)
  rcases (hW i).eq_or_lt with hZero | hPos
  · rw [← hZero]; simp
  · constructor
    · intro hEq _
      split_ifs at hEq ⊢ with hR
      · have hOne : (forwardCrossings (X i) (T i) s : ℝ) = 1 :=
          mul_left_cancel₀ hPos.ne' (hEq.symm.trans (mul_one _).symm)
        exact_mod_cast hOne
      · have hNil : (forwardCrossings (X i) (T i) s : ℝ) = 0 :=
          (mul_eq_zero.mp hEq.symm).resolve_left hPos.ne'
        exact_mod_cast hNil
    · intro hF
      have hCount := hF hPos
      split_ifs at hCount ⊢ with hR <;> rw [hCount] <;> simp

/-- When every trajectory starts in the reactant region, equality in the TST bound holds iff no
positive-weight trajectory crosses `s` backward (no recrossing) and every positive-weight
trajectory that crosses `s` forward is reactive. -/
theorem reactiveFlux_eq_tstFlux_iff_of_start {ι : Type*} [Fintype ι] (a b s : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hsa : a ≤ s) (hsb : s ≤ b)
    (hStart : ∀ i, X i 0 < a) :
    reactiveFlux a b w X T = tstFlux w X T s ↔
      ∀ i, 0 < w i → backwardCrossings (X i) (T i) s = 0 ∧
        (0 < forwardCrossings (X i) (T i) s → IsReactive a b (X i) (T i)) := by
  rw [reactiveFlux_eq_tstFlux_iff a b s w X T hW hsa hsb]
  refine forall_congr' (fun i => imp_congr_right (fun _ => ?_))
  have hTel := crossings_telescope (X i) (T i) s
  have hStartSide : productSide s (X i 0) = 0 := by
    unfold productSide; rw [ite_eq_right (not_le.mpr (by linarith [hStart i]))]
  rw [hStartSide] at hTel
  by_cases hR : IsReactive a b (X i) (T i)
  · have hEnd : productSide s (X i (T i)) = 1 := by
      unfold productSide; rw [ite_eq_left (by linarith [hR.2])]
    rw [hEnd] at hTel
    rw [ite_eq_left hR]
    constructor
    · intro hOne; exact ⟨by omega, fun _ => hR⟩
    · intro hNo; omega
  · have hSide : productSide s (X i (T i)) = 0 ∨ productSide s (X i (T i)) = 1 := by
      unfold productSide; split_ifs <;> simp
    generalize productSide s (X i (T i)) = p at hTel hSide
    rw [ite_eq_right hR]
    constructor
    · intro hNil; exact ⟨by omega, fun hPosF => absurd hNil (by omega)⟩
    · intro hNo; by_contra hNe; exact hR (hNo.2 (by omega))

/-- Variational TST bound: the reactive weight is at most the infimum of the TST flux over all
admissible surfaces. -/
theorem reactiveFlux_le_iInf_tstFlux {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hab : a ≤ b) :
    reactiveFlux a b w X T ≤ ⨅ s : Set.Icc a b, tstFlux w X T s := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  exact le_ciInf (fun s => reactiveFlux_le_tstFlux a b s w X T hW s.2.1 s.2.2)

/-- The TST flux takes only finitely many values as the surface varies. -/
theorem tstFlux_range_finite {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → ℕ → ℝ)
    (T : ι → ℕ) : (Set.range (tstFlux w X T)).Finite := by
  classical
  let g : (ι → ℕ) → ℝ := fun n => ∑ i, w i * (n i : ℝ)
  refine ((Fintype.piFinset fun i => range (T i + 1)).finite_toSet.image g).subset ?_
  rintro _ ⟨s, rfl⟩
  refine ⟨fun i => forwardCrossings (X i) (T i) s, ?_, rfl⟩
  rw [mem_coe, Fintype.mem_piFinset]
  intro i
  rw [mem_range, Nat.lt_succ_iff]
  exact (card_filter_le _ _).trans_eq (card_range _)

/-- The variational infimum is attained: some admissible surface `s*` minimizes the TST flux over
`[a, b]`, its flux equals the infimum, and it bounds the reactive weight. -/
theorem exists_variational_surface {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hab : a ≤ b) :
    ∃ sStar ∈ Set.Icc a b,
      (∀ s ∈ Set.Icc a b, tstFlux w X T sStar ≤ tstFlux w X T s) ∧
      tstFlux w X T sStar = (⨅ s : Set.Icc a b, tstFlux w X T s) ∧
      reactiveFlux a b w X T ≤ tstFlux w X T sStar := by
  have hFin : (tstFlux w X T '' Set.Icc a b).Finite :=
    (tstFlux_range_finite w X T).subset (Set.image_subset_range _ _)
  have hNe : (tstFlux w X T '' Set.Icc a b).Nonempty := ⟨_, a, ⟨le_rfl, hab⟩, rfl⟩
  obtain ⟨_, ⟨sStar, hMem, rfl⟩, hMin⟩ := Set.exists_min_image _ id hFin hNe
  have hMin' : ∀ s ∈ Set.Icc a b, tstFlux w X T sStar ≤ tstFlux w X T s :=
    fun s hs => hMin _ ⟨s, hs, rfl⟩
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have hBdd : BddBelow (Set.range fun s : Set.Icc a b => tstFlux w X T s) :=
    ⟨tstFlux w X T sStar, by rintro _ ⟨s, rfl⟩; exact hMin' s s.2⟩
  refine ⟨sStar, hMem, hMin', ?_, reactiveFlux_le_tstFlux a b sStar w X T hW hMem.1 hMem.2⟩
  exact le_antisymm (le_ciInf fun s => hMin' s s.2) (ciInf_le hBdd ⟨sStar, hMem⟩)

end Coelestis.RateTheory
