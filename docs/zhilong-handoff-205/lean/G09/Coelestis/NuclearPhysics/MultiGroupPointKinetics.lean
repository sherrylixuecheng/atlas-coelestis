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

Catalogue id: NP-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Englib.Nuclear

variable {ι : Type} [Fintype ι]

private theorem exponential_mode_unique (ω : ℝ) (u : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (ω * u t) t) (t : ℝ) : u t = u 0 * Real.exp (ω * t) := by
  have hv : ∀ s, HasDerivAt (fun y => u y * Real.exp (-(ω * y))) 0 s := by
    intro s
    have he : HasDerivAt (fun y => Real.exp (-(ω * y))) (Real.exp (-(ω * s)) * -(ω * 1)) s :=
      ((hasDerivAt_id' (x := s)).const_mul ω).fun_neg.exp
    exact ((hu s).fun_mul he).congr_deriv (by ring)
  have hdiff : Differentiable ℝ (fun y => u y * Real.exp (-(ω * y))) :=
    fun s => (hv s).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun s => (hv s).deriv) t 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [Real.exp_neg, mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at hconst
  exact hconst

/-- The left mode functional evolves by a single exponential. -/
theorem delayed_left_mode_hasDerivAt (D : Delayed ι) {ρ ω : ℝ} (hRoot : D.inhour ω = ρ)
    (hPole : ∀ i, ω + D.decay i ≠ 0) (n : ℝ → ℝ) (C : ι → ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - D.total) / D.Λ * n t + ∑ i, D.decay i * C i t) t)
    (hC : ∀ i t, HasDerivAt (C i) (D.β i / D.Λ * n t - D.decay i * C i t) t) (t : ℝ) :
    HasDerivAt (fun s => n s + ∑ i, D.decay i / (ω + D.decay i) * C i s)
      (ω * (n t + ∑ i, D.decay i / (ω + D.decay i) * C i t)) t := by
  have hΛ := D.Λ_pos.ne'
  have hSum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hC i t).const_mul (D.decay i / (ω + D.decay i)))
  refine ((hn t).fun_add hSum).congr_deriv ?_
  have hTerm : ∀ i, D.decay i / (ω + D.decay i) * (D.β i / D.Λ * n t - D.decay i * C i t) =
      (D.β i - D.β i * (ω / (ω + D.decay i))) / D.Λ * n t +
        (ω * (D.decay i / (ω + D.decay i) * C i t) - D.decay i * C i t) := by
    intro i
    have h := hPole i
    field_simp
    ring
  have hBalance : (ρ - D.total) / D.Λ +
      ∑ i, (D.β i - D.β i * (ω / (ω + D.decay i))) / D.Λ = ω := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hRoot]
    unfold Delayed.inhour Delayed.total
    field_simp
    ring
  simp only [hTerm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination (n t) * hBalance

/-- Biorthogonality of left and right mode vectors at two distinct inhour roots. -/
theorem delayed_modes_biorthogonal (D : Delayed ι) {ω ω' : ℝ} (hSame : D.inhour ω = D.inhour ω')
    (hNe : ω ≠ ω') (hPole : ∀ i, ω + D.decay i ≠ 0) (hPole' : ∀ i, ω' + D.decay i ≠ 0) :
    1 + ∑ i, D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i))) = 0 := by
  have hΛ := D.Λ_pos.ne'
  have hTerm : ∀ i, D.β i * (ω / (ω + D.decay i)) - D.β i * (ω' / (ω' + D.decay i)) =
      (ω - ω') * D.Λ * (D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i)))) := by
    intro i
    have h := hPole i
    have h' := hPole' i
    field_simp
    ring
  have hDiff : (ω - ω') * D.Λ *
      (1 + ∑ i, D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i)))) = 0 := by
    have hSum : (∑ i, D.β i * (ω / (ω + D.decay i))) - ∑ i, D.β i * (ω' / (ω' + D.decay i)) =
        (ω - ω') * D.Λ *
          ∑ i, D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hTerm i
    unfold Delayed.inhour at hSame
    linear_combination hSame - hSum
  exact (mul_eq_zero.mp hDiff).resolve_left (mul_ne_zero (sub_ne_zero.mpr hNe) hΛ)

/-- Every solution is a combination of the inhour modes when a full set of simple roots is given. -/
theorem delayed_general_solution [DecidableEq ι] (D : Delayed ι) {ρ : ℝ} (ω : Option ι → ℝ)
    (hInj : Function.Injective ω) (hRoot : ∀ a, D.inhour (ω a) = ρ)
    (hPole : ∀ a i, ω a + D.decay i ≠ 0) (n : ℝ → ℝ) (C : ι → ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - D.total) / D.Λ * n t + ∑ i, D.decay i * C i t) t)
    (hC : ∀ i t, HasDerivAt (C i) (D.β i / D.Λ * n t - D.decay i * C i t) t) :
    ∃ A : Option ι → ℝ, ∀ t, n t = ∑ a, A a * Real.exp (ω a * t) ∧
      ∀ i, C i t = ∑ a, A a * (D.β i / (D.Λ * (ω a + D.decay i))) * Real.exp (ω a * t) := by
  let L : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun a s =>
    Option.elim s 1 (fun i => D.decay i / (ω a + D.decay i))
  let M : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun s a =>
    Option.elim s 1 (fun i => D.β i / (D.Λ * (ω a + D.decay i)))
  let N : Option ι → ℝ := fun a =>
    1 + ∑ i, D.decay i / (ω a + D.decay i) * (D.β i / (D.Λ * (ω a + D.decay i)))
  let y : ℝ → Option ι → ℝ := fun t s => Option.elim s (n t) (fun i => C i t)
  have hN : ∀ a, N a ≠ 0 := by
    intro a
    have hNonneg : 0 ≤ ∑ i, D.decay i / (ω a + D.decay i) *
        (D.β i / (D.Λ * (ω a + D.decay i))) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hEq : D.decay i / (ω a + D.decay i) * (D.β i / (D.Λ * (ω a + D.decay i))) =
          D.decay i * D.β i / (D.Λ * (ω a + D.decay i) ^ 2) := by
        rw [div_mul_div_comm]
        congr 1
        ring
      rw [hEq]
      exact div_nonneg (mul_nonneg (D.decay_pos i).le (D.β_nonneg i))
        (mul_nonneg D.Λ_pos.le (sq_nonneg _))
    exact (add_pos_of_pos_of_nonneg one_pos hNonneg).ne'
  have hLM : L * M = Matrix.diagonal N := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_option]
    change 1 * 1 + ∑ i, D.decay i / (ω a + D.decay i) * (D.β i / (D.Λ * (ω b + D.decay i))) = _
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, one_mul]
    · rw [Matrix.diagonal_apply_ne _ hab, one_mul]
      exact delayed_modes_biorthogonal D ((hRoot a).trans (hRoot b).symm)
        (fun h => hab (hInj h)) (hPole a) (hPole b)
  have hRight : L * (M * Matrix.diagonal (fun a => (N a)⁻¹)) = 1 := by
    rw [← Matrix.mul_assoc, hLM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hN a)
  have hLeft : M * Matrix.diagonal (fun a => (N a)⁻¹) * L = 1 := mul_eq_one_comm.mp hRight
  have hMode : ∀ a t, (n t + ∑ i, D.decay i / (ω a + D.decay i) * C i t) =
      (n 0 + ∑ i, D.decay i / (ω a + D.decay i) * C i 0) * Real.exp (ω a * t) := fun a t =>
    exponential_mode_unique (ω a) (fun s => n s + ∑ i, D.decay i / (ω a + D.decay i) * C i s)
      (delayed_left_mode_hasDerivAt D (hRoot a) (hPole a) n C hn hC) t
  let A : Option ι → ℝ := fun a =>
    (N a)⁻¹ * (n 0 + ∑ i, D.decay i / (ω a + D.decay i) * C i 0)
  have hState : ∀ t s, y t s = ∑ a, M s a * (A a * Real.exp (ω a * t)) := by
    intro t s
    have hVec : Matrix.mulVec L (y t) = fun a =>
        n t + ∑ i, D.decay i / (ω a + D.decay i) * C i t := by
      funext a
      change ∑ s', L a s' * y t s' = _
      rw [Fintype.sum_option]
      change 1 * n t + ∑ i, D.decay i / (ω a + D.decay i) * C i t = _
      rw [one_mul]
    have hInv : y t = Matrix.mulVec (M * Matrix.diagonal (fun a => (N a)⁻¹))
        (Matrix.mulVec L (y t)) := by
      rw [Matrix.mulVec_mulVec, hLeft, Matrix.one_mulVec]
    rw [hVec] at hInv
    have hAt := congrFun hInv s
    rw [hAt]
    change ∑ a, (M * Matrix.diagonal (fun a => (N a)⁻¹)) s a *
      (n t + ∑ i, D.decay i / (ω a + D.decay i) * C i t) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, hMode a t]
    change M s a * (N a)⁻¹ * _ = M s a * ((N a)⁻¹ * _ * Real.exp (ω a * t))
    ring
  refine ⟨A, fun t => ⟨?_, fun i => ?_⟩⟩
  · have h := hState t none
    change n t = ∑ a, 1 * (A a * Real.exp (ω a * t)) at h
    simpa only [one_mul] using h
  · have h := hState t (some i)
    change C i t = ∑ a, D.β i / (D.Λ * (ω a + D.decay i)) * (A a * Real.exp (ω a * t)) at h
    rw [h]
    exact Finset.sum_congr rfl fun a _ => by ring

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
  have hExp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
      (Real.exp (-lam * t) * (-lam * 1)) t := fun t => ((hasDerivAt_id' t).const_mul (-lam)).exp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => (Real.exp_pos _).ne'⟩
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  · exact (hExp t).congr_deriv (by ring)
  · exact (hExp t).fun_neg.congr_deriv (by ring)

end Coelestis.NuclearPhysics
