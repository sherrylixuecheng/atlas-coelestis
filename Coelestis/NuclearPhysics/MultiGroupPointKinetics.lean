import Englib.Resources.Nuclear.PointKinetics

import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic

/-!
# NP-15 · General solution of point kinetics with finitely many delayed groups

Point kinetics at constant reactivity `ρ` with groups `i : ι`, generation time `Λ > 0`, fractions
`β_i ≥ 0`, decay constants `λ_i > 0` and total fraction `β = Σ β_i`:
`n' = ((ρ − β)/Λ) n + Σ λ_i C_i`, `C_i' = (β_i/Λ) n − λ_i C_i`.
Suppose the inhour equation `inhour ω = ρ` has `|ι| + 1` distinct real roots, none equal to a pole
`−λ_i`. Then every solution on `ℝ` is a combination of the corresponding exponential modes.

Assumptions: constant reactivity, the roots supplied as an injective family indexed by `Option ι`.
Their existence for distinct `λ_i` and `β_i > 0` follows from the intermediate value theorem and
is not proved here. Not covered: feedback, sources, repeated decay constants.

Proof sketch: for a root `ω` the combination `n + Σ λ_i C_i/(ω + λ_i)` has derivative `ω` times
itself. The rows of these combinations and the columns of mode vectors are biorthogonal with
positive diagonal, so the two square matrices are inverse to each other up to that diagonal.

Catalogue id: NP-15. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Englib.Nuclear Matrix

variable {ι : Type} [Fintype ι]

/-- The left mode functional evolves by a single exponential. -/
theorem delayed_left_mode_hasDerivAt (D : Delayed ι) {ρ ω : ℝ} (hRoot : D.inhour ω = ρ)
    (hPole : ∀ i, ω + D.decay i ≠ 0) (n : ℝ → ℝ) (C : ι → ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - D.total) / D.Λ * n t + ∑ i, D.decay i * C i t) t)
    (hC : ∀ i t, HasDerivAt (C i) (D.β i / D.Λ * n t - D.decay i * C i t) t) (t : ℝ) :
    HasDerivAt (fun s => n s + ∑ i, D.decay i / (ω + D.decay i) * C i s)
      (ω * (n t + ∑ i, D.decay i / (ω + D.decay i) * C i t)) t := by
  have hBalance : (ρ - D.total) / D.Λ +
      ∑ i, (D.decay i / (ω + D.decay i)) * (D.β i / D.Λ) = ω := by
    rw [← hRoot, Delayed.inhour, Delayed.total, add_sub_assoc, ← Finset.sum_sub_distrib,
      add_div, mul_div_cancel_left₀ _ D.Λ_pos.ne', Finset.sum_div,
      add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero]
    · ring
    · intro i hi
      field_simp [hPole i, D.Λ_pos.ne']
      <;> ring
  have hSum := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    (hC i t).const_mul (D.decay i / (ω + D.decay i))
  have hDer := (hn t).add hSum
  rw [show (n + ∑ i, fun y => D.decay i / (ω + D.decay i) * C i y) =
      (fun s => n s + ∑ i, D.decay i / (ω + D.decay i) * C i s) by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]] at hDer
  refine hDer.congr_deriv ?_
  calc
    _ = ((ρ - D.total) / D.Λ) * n t +
        ((∑ i, (D.decay i / (ω + D.decay i)) * (D.β i / D.Λ) * n t) +
        ∑ i, ω * (D.decay i / (ω + D.decay i) * C i t)) := by
      rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [hPole i, D.Λ_pos.ne']
      <;> ring
    _ = _ := by
      rw [← add_assoc, ← Finset.sum_mul, ← add_mul, hBalance, mul_add, Finset.mul_sum]

/-- Biorthogonality of left and right mode vectors at two distinct inhour roots. -/
theorem delayed_modes_biorthogonal (D : Delayed ι) {ω ω' : ℝ} (hSame : D.inhour ω = D.inhour ω')
    (hNe : ω ≠ ω') (hPole : ∀ i, ω + D.decay i ≠ 0) (hPole' : ∀ i, ω' + D.decay i ≠ 0) :
    1 + ∑ i, D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i))) = 0 := by
  unfold Delayed.inhour at hSame
  have hEq : (ω - ω') * D.Λ *
      (1 + ∑ i, D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i)))) =
      (D.Λ * ω + ∑ i, D.β i * (ω / (ω + D.decay i))) -
        (D.Λ * ω' + ∑ i, D.β i * (ω' / (ω' + D.decay i))) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring,
      ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      field_simp [D.Λ_pos.ne', hPole i, hPole' i]
      <;> ring
  have hZero : _ = (0 : ℝ) := hEq.trans (sub_eq_zero.mpr hSame)
  exact (mul_eq_zero.mp hZero).resolve_left (mul_ne_zero (sub_ne_zero.mpr hNe) D.Λ_pos.ne')

/-- Every solution is a combination of the inhour modes when a full set of simple roots is given. -/
theorem delayed_general_solution [DecidableEq ι] (D : Delayed ι) {ρ : ℝ} (ω : Option ι → ℝ)
    (hInj : Function.Injective ω) (hRoot : ∀ a, D.inhour (ω a) = ρ)
    (hPole : ∀ a i, ω a + D.decay i ≠ 0) (n : ℝ → ℝ) (C : ι → ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - D.total) / D.Λ * n t + ∑ i, D.decay i * C i t) t)
    (hC : ∀ i t, HasDerivAt (C i) (D.β i / D.Λ * n t - D.decay i * C i t) t) :
    ∃ A : Option ι → ℝ, ∀ t, n t = ∑ a, A a * Real.exp (ω a * t) ∧
      ∀ i, C i t = ∑ a, A a * (D.β i / (D.Λ * (ω a + D.decay i))) * Real.exp (ω a * t) := by
  let L : Matrix (Option ι) (Option ι) ℝ := fun a i =>
    i.elim 1 (fun j => D.decay j / (ω a + D.decay j))
  let R : Matrix (Option ι) (Option ι) ℝ := fun i a =>
    i.elim 1 (fun j => D.β j / (D.Λ * (ω a + D.decay j)))
  let g (a : Option ι) : ℝ := 1 + ∑ i, D.decay i / (ω a + D.decay i) *
    (D.β i / (D.Λ * (ω a + D.decay i)))
  have hg (a : Option ι) : 0 < g a := by
    apply add_pos_of_pos_of_nonneg zero_lt_one
    apply Finset.sum_nonneg
    intro i hi
    rw [show D.decay i / (ω a + D.decay i) * (D.β i / (D.Λ * (ω a + D.decay i))) =
        D.decay i * D.β i / (D.Λ * (ω a + D.decay i)^2) by
      field_simp [D.Λ_pos.ne', hPole a i] <;> ring]
    exact div_nonneg (mul_nonneg (D.decay_pos i).le (D.β_nonneg i))
      (mul_nonneg D.Λ_pos.le (sq_nonneg _))
  have hLR : L * R = Matrix.diagonal g := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_option, L, R, Option.elim, one_mul]
    by_cases h : a = b
    · subst b
      simp [g]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact delayed_modes_biorthogonal D ((hRoot a).trans (hRoot b).symm)
        (fun h' => h (hInj h')) (hPole a) (hPole b)
  let W := Matrix.diagonal (fun a => (g a)⁻¹) * L
  have hWR : W * R = 1 := by
    dsimp [W]
    rw [mul_assoc, hLR, Matrix.diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (hg _).ne', Matrix.diagonal_one]
  have hRW : R * W = 1 := mul_eq_one_comm.mp hWR
  let state (t : ℝ) (i : Option ι) := i.elim (n t) (fun j => C j t)
  let F (a : Option ι) (t : ℝ) := n t + ∑ i, D.decay i / (ω a + D.decay i) * C i t
  have hMode (a : Option ι) (t : ℝ) : F a t = F a 0 * Real.exp (ω a * t) := by
    let H (s : ℝ) := F a s * Real.exp (-(ω a * s))
    have hH (s : ℝ) : HasDerivAt H 0 s := by
      have hx := delayed_left_mode_hasDerivAt D (hRoot a) (hPole a) n C hn hC s
      have hy := (((hasDerivAt_id s).const_mul (ω a)).neg).exp
      convert hx.mul hy using 1
      · rfl
      · change (0 : ℝ) = _
        simp only [id_eq]
        ring
    have hConst := is_const_of_deriv_eq_zero (fun s => (hH s).differentiableAt)
      (fun s => (hH s).deriv) t 0
    change F a t * Real.exp (-(ω a * t)) = F a 0 * Real.exp (-(ω a * 0)) at hConst
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv] at hConst
    exact (div_eq_iff (Real.exp_pos _).ne').mp hConst
  let A (a : Option ι) := F a 0 / g a
  have hW (t : ℝ) : W *ᵥ state t = fun a => A a * Real.exp (ω a * t) := by
    funext a
    dsimp [W]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, state, L, Option.elim, one_mul]
    change (g a)⁻¹ * F a t = _
    rw [hMode]
    simp only [A, div_eq_mul_inv]
    ring
  have hState (t : ℝ) : state t = R *ᵥ (fun a => A a * Real.exp (ω a * t)) := by
    rw [← hW, Matrix.mulVec_mulVec, hRW, Matrix.one_mulVec]
  refine ⟨A, fun t => ⟨?_, fun i => ?_⟩⟩
  · have h := congrFun (hState t) none
    simpa only [state, R, Matrix.mulVec, dotProduct, Option.elim, one_mul] using h
  · have h := congrFun (hState t) (some i)
    simpa only [state, R, Matrix.mulVec, dotProduct, Option.elim, mul_assoc, mul_left_comm] using h

/-- Two groups with the same decay constant `lam` and fraction `β`: `n = 0`,
`C₁ = e^{-lam t}`, `C₂ = -e^{-lam t}` solves the kinetics equations at every reactivity. Every
inhour mode has unit `n` component, so no combination of inhour modes with distinct rates equals
this solution. The decay constants must therefore be distinct for modal completeness. -/
theorem repeated_decay_silent_mode (Λ β lam ρ : ℝ) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((ρ - (β + β)) / Λ * 0 +
        (lam * Real.exp (-lam * t) + lam * -Real.exp (-lam * t))) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
        (β / Λ * 0 - lam * Real.exp (-lam * t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-lam * s))
        (β / Λ * 0 - lam * -Real.exp (-lam * t)) t) ∧
      ∀ t : ℝ, Real.exp (-lam * t) ≠ 0 := by
  have dExp (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    convert ((hasDerivAt_id t).const_mul (-lam)).exp using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => (Real.exp_pos _).ne'⟩
  · simpa using hasDerivAt_const t (0 : ℝ)
  · convert dExp t using 1
    ring
  · convert (dExp t).neg using 1
    ring

end Coelestis.NuclearPhysics
