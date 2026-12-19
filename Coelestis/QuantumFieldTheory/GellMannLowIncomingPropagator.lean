import Mathlib

/-!
# QF-31 · Incoming Gell-Mann–Low propagator from the switched dynamics

Units with ħ = 1. Let `H₀` and `V` be bounded operators on a complex Hilbert space `E`,
with `H₀` self-adjoint. Finite-dimensional spaces, where `E →L[ℂ] E` is the matrix algebra, are
included. The interaction picture is `V_I(t) = exp (i t H₀) V exp (-i t H₀)`. The interaction is
switched on as `g exp (-ε |t|)` with `ε > 0`. The propagator `U(t, t₀)` solves
`i ∂ₜ U = g exp (-ε |t|) V_I(t) U` with `U(t₀, t₀) = 1`.

**Goal 1.** The propagator exists on `t₀ ≤ t ≤ 0` (`switchedPropagator_exists`).
It has an incoming limit `U(t, -∞) = lim_{t₀ → -∞} U(t, t₀)` for `t ≤ 0`, with an
explicit error bound (`switchedPropagator_incoming`). The error is at most
`exp (K e^{ε t}) (exp (K e^{ε t₀}) - 1)` with `K = |g| ‖V‖ / ε`. The limit solves the same equation.
The abstract versions hold in any complete normed real algebra for a continuous generator `A`
with `‖A t‖ ≤ M exp (ε t)`:
- existence on compact intervals, by chaining Picard–Lindelöf steps (`forwardPropagator_exists`);
- uniqueness (`linearSolution_eqOn`);
- a Grönwall estimate in the time variable `s = exp (ε t)` (`norm_le_of_switched_deriv_bound`);
- the incoming limit (`incomingPropagator_limit`).

**Goal 2.** Let `S_g = U_{ε,g}(0, -∞)` for coupling `g > 0`, and let `H₀ Φ₀ = E₀ Φ₀`. Then
`g ↦ S_g Φ₀` is differentiable and `i ε g ∂_g (S_g Φ₀) = (H₀ + g V - E₀) S_g Φ₀`
(`gellMannLow_incoming_identity`). The proof uses the shift `τ = log g / ε`. This shift turns coupling `g`
at time `t` into coupling `1` at time `t + τ`. So `S_g = e^{-i H₀ τ} U₁(τ, -∞) e^{i H₀ τ}`, where `U₁`
is the unit-coupling propagator of the ramp `exp (ε t)`. At `g = 1` this is the exact switching
identity that the endpoint theorem QF-137 takes as an input.

Not covered:
- nondegeneracy of `Φ₀` and the limit `ε → 0` of the overlap-normalized state;
- control of the scaled `g`-derivative of that state;
- identification of the limit with the interacting ground state;
- unbounded Hamiltonians and field-theoretic versions.

Catalogue: QF-31.
-/

set_option autoImplicit false

open Filter Set NormedSpace
open scoped Topology NNReal

namespace Coelestis.QuantumFieldTheory

section Abstract

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- `U` solves `dU/dt = A t * U` on `[t₀, T]` with `U t₀ = 1`; one-sided derivatives at the ends. -/
def IsForwardPropagator (A : ℝ → B) (t₀ T : ℝ) (U : ℝ → B) : Prop :=
  U t₀ = 1 ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt U (A t * U t) (Icc t₀ T) t

private lemma step_exists (A : ℝ → B) (hA : Continuous A) (M : ℝ≥0) {c d : ℝ} (hcd : c ≤ d)
    (hM : ∀ t ∈ Icc c d, ‖A t‖ ≤ M) (hlen : (M : ℝ) * (d - c) ≤ 1 / 2) (X : B) :
    ∃ β : ℝ → B, β c = X ∧ ∀ t ∈ Icc c d, HasDerivWithinAt β (A t * β t) (Icc c d) t := by
  have hPL : IsPicardLindelof (fun t x => A t * x) (⟨c, left_mem_Icc.2 hcd⟩ : Icc c d) X
      (‖X‖₊ + 1) 0 (M * (2 * ‖X‖₊ + 1)) M := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x hx => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
    · exact (hA.mul continuous_const).continuousOn
    · have hx' : ‖x‖ ≤ 2 * ‖X‖ + 1 := by
        have := norm_le_norm_add_norm_sub' x X
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        push_cast at hx
        linarith
      calc ‖A t * x‖ ≤ ‖A t‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ M * (2 * ‖X‖ + 1) := mul_le_mul (hM t ht) hx' (norm_nonneg _) M.2
        _ = _ := by push_cast; ring
    · push_cast
      simp only [sub_self, sub_zero, max_eq_left (sub_nonneg.2 hcd)]
      nlinarith [norm_nonneg X, M.2]
  obtain ⟨β, h0, hβ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨β, h0, hβ⟩

/-- A linear equation with continuous generator has a propagator on every compact interval. -/
theorem forwardPropagator_exists (A : ℝ → B) (hA : Continuous A) {t₀ T : ℝ} (hT : t₀ ≤ T) :
    ∃ U : ℝ → B, IsForwardPropagator A t₀ T U := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.norm.continuousOn (s := Icc t₀ T))
  set M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hM : ∀ t ∈ Icc t₀ T, ‖A t‖ ≤ M := fun t ht => by
    have := hC t ht; simp only [norm_norm] at this; exact this.trans (le_max_left _ _)
  set h : ℝ := 1 / (2 * (M + 1)) with hh
  have hpos : 0 < h := by positivity
  have hMh : (M : ℝ) * h ≤ 1 / 2 := by
    rw [hh, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [M.2]
  have key : ∀ n : ℕ, ∃ α : ℝ → B, α t₀ = 1 ∧ ∀ t ∈ Icc t₀ (min (t₀ + n * h) T),
      HasDerivWithinAt α (A t * α t) (Icc t₀ (min (t₀ + n * h) T)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨β, hβ0, hβ⟩ := step_exists A hA M (le_refl t₀)
        (fun t ht => hM t ⟨ht.1, ht.2.trans hT⟩) (by simp) 1
      have : min (t₀ + ((0 : ℕ) : ℝ) * h) T = t₀ := by simp [min_eq_left hT]
      rw [this]
      exact ⟨β, hβ0, hβ⟩
    | succ n ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set c := min (t₀ + n * h) T
      set d := min (t₀ + (n + 1 : ℕ) * h) T
      have hac : t₀ ≤ c := le_min (by nlinarith [n.cast_nonneg (α := ℝ)]) hT
      have hcd : c ≤ d := min_le_min_right _ (by push_cast; nlinarith)
      have hlen : d - c ≤ h := by
        simp only [c, d]; push_cast
        rcases le_total (t₀ + n * h) T with h1 | h1
        · rw [min_eq_left h1]; have := min_le_left (t₀ + (n + 1) * h) T; linarith
        · rw [min_eq_right h1, min_eq_right (by nlinarith)]; simpa using hpos.le
      obtain ⟨β, hβ0, hβ⟩ := step_exists A hA M hcd
        (fun t ht => hM t ⟨hac.trans ht.1, ht.2.trans (min_le_right _ _)⟩)
        ((mul_le_mul_of_nonneg_left hlen M.2).trans hMh) (α c)
      refine ⟨fun t => if t ≤ c then α t else β t, by simp [hac, hα0], fun t ht => ?_⟩
      rw [← Icc_union_Icc_eq_Icc hac hcd]
      have hEqα : ∀ s ∈ Icc t₀ c, (fun t => if t ≤ c then α t else β t) s = α s :=
        fun s hs => by simp [hs.2]
      have hEqβ : ∀ s ∈ Icc c d, (fun t => if t ≤ c then α t else β t) s = β s := fun s hs => by
        by_cases hsc : s ≤ c
        · have : s = c := le_antisymm hsc hs.1
          simp [this, hβ0]
        · simp [hsc]
      apply HasDerivWithinAt.union
      · by_cases htc : t ≤ c
        · rw [hEqα t ⟨ht.1, htc⟩]
          exact (hα t ⟨ht.1, htc⟩).congr_of_mem hEqα ⟨ht.1, htc⟩
        · refine HasFDerivWithinAt.of_notMem_closure ?_
          rw [closure_Icc]; exact fun h' => htc h'.2
      · by_cases htc : c ≤ t
        · rw [hEqβ t ⟨htc, ht.2⟩]
          exact (hβ t ⟨htc, ht.2⟩).congr_of_mem hEqβ ⟨htc, ht.2⟩
        · refine HasFDerivWithinAt.of_notMem_closure ?_
          rw [closure_Icc]; exact fun h' => htc h'.1
  obtain ⟨n, hn⟩ := exists_nat_ge ((T - t₀) / h)
  have hmin : min (t₀ + n * h) T = T := by
    apply min_eq_right
    have := (div_le_iff₀ hpos).1 hn
    linarith
  obtain ⟨α, hα0, hα⟩ := key n
  rw [hmin] at hα
  exact ⟨α, hα0, hα⟩

omit [CompleteSpace B] in
private lemma continuousOn_of_deriv {A : ℝ → B} {t₀ T : ℝ} {U : ℝ → B}
    (hU : ∀ t ∈ Icc t₀ T, HasDerivWithinAt U (A t * U t) (Icc t₀ T) t) :
    ContinuousOn U (Icc t₀ T) := fun t ht => (hU t ht).continuousWithinAt

omit [CompleteSpace B] in
/-- Two solutions of the same linear equation on `[t₀, T]` with equal initial value agree. -/
theorem linearSolution_eqOn (A : ℝ → B) (hA : Continuous A) {t₀ T : ℝ} {U V : ℝ → B}
    (hU : ∀ t ∈ Icc t₀ T, HasDerivWithinAt U (A t * U t) (Icc t₀ T) t)
    (hV : ∀ t ∈ Icc t₀ T, HasDerivWithinAt V (A t * V t) (Icc t₀ T) t)
    (hInit : U t₀ = V t₀) : EqOn U V (Icc t₀ T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.norm.continuousOn (s := Icc t₀ T))
  set M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hM : ∀ t ∈ Icc t₀ T, ‖A t‖ ≤ M := fun t ht => by
    have := hC t ht; simp only [norm_norm] at this; exact this.trans (le_max_left _ _)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t x => A t * x) (s := fun _ => univ)
    (K := M) (fun t ht => ?_) (continuousOn_of_deriv hU)
    (fun t ht => (hU t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => trivial) (continuousOn_of_deriv hV)
    (fun t ht => (hV t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => trivial) hInit
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (norm_nonneg _))

end Abstract

section Gronwall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Grönwall bound for a coefficient decaying like `exp (ε t)`: the logarithmic time change
`s = exp (ε t)` turns it into a constant coefficient `M / ε`. -/
theorem norm_le_of_switched_deriv_bound {W W' : ℝ → F} {ε M c a b : ℝ} (hε : 0 < ε)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (W' t) (Icc a b) t)
    (hBound : ∀ t ∈ Icc a b, ‖W' t‖ ≤ M * Real.exp (ε * t) * (‖W t‖ + c)) :
    ∀ t ∈ Icc a b, ‖W t‖ ≤
      (‖W a‖ + c) * Real.exp (M / ε * (Real.exp (ε * t) - Real.exp (ε * a))) - c := by
  set sa := Real.exp (ε * a)
  set sb := Real.exp (ε * b)
  set φ : ℝ → ℝ := fun s => Real.log s / ε
  have hφexp (t : ℝ) : φ (Real.exp (ε * t)) = t := by
    simp only [φ, Real.log_exp]; field_simp
  have hexpφ {s : ℝ} (hs : 0 < s) : Real.exp (ε * φ s) = s := by
    simp only [φ]; rw [mul_div_cancel₀ _ hε.ne', Real.exp_log hs]
  have hsa : 0 < sa := Real.exp_pos _
  have hmaps : MapsTo φ (Icc sa sb) (Icc a b) := fun s hs => by
    have hs0 : 0 < s := hsa.trans_le hs.1
    constructor
    · rw [le_div_iff₀ hε, mul_comm, ← Real.log_exp (ε * a)]
      exact Real.log_le_log hsa hs.1
    · rw [div_le_iff₀ hε, mul_comm, ← Real.log_exp (ε * b)]
      exact Real.log_le_log hs0 hs.2
  have hφcont : ContinuousOn φ (Icc sa sb) := fun s hs =>
    ((Real.continuousAt_log (hsa.trans_le hs.1).ne').div_const ε).continuousWithinAt
  set f : ℝ → F := W ∘ φ
  set f' : ℝ → F := fun s => (s⁻¹ / ε) • W' (φ s)
  have hfc : ContinuousOn f (Icc sa sb) :=
    ContinuousOn.comp (fun t ht => (hW t ht).continuousWithinAt) hφcont hmaps
  have hfd : ∀ s ∈ Ico sa sb, HasDerivWithinAt f (f' s) (Ici s) s := by
    intro s hs
    have hs0 : 0 < s := hsa.trans_le hs.1
    have hφs : φ s ∈ Ico a b := by
      refine ⟨(hmaps (Ico_subset_Icc_self hs)).1, ?_⟩
      rw [div_lt_iff₀ hε, mul_comm, ← Real.log_exp (ε * b)]
      exact Real.log_lt_log hs0 hs.2
    have hWd := (hW (φ s) (Ico_subset_Icc_self hφs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hφs)
    have hφd : HasDerivWithinAt φ (s⁻¹ / ε) (Ici s) s :=
      ((Real.hasDerivAt_log hs0.ne').div_const ε).hasDerivWithinAt
    refine hWd.scomp s hφd fun y hy => ?_
    simp only [mem_Ici] at hy ⊢
    exact div_le_div_of_nonneg_right (Real.log_le_log hs0 hy) hε.le
  have hfb : ∀ s ∈ Ico sa sb, ‖f' s‖ ≤ M / ε * ‖f s‖ + M / ε * c := by
    intro s hs
    have hs0 : 0 < s := hsa.trans_le hs.1
    have hb := hBound (φ s) (hmaps (Ico_subset_Icc_self hs))
    rw [hexpφ hs0] at hb
    simp only [f', f, Function.comp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (inv_pos.2 hs0) hε)]
    calc s⁻¹ / ε * ‖W' (φ s)‖ ≤ s⁻¹ / ε * (M * s * (‖W (φ s)‖ + c)) :=
          mul_le_mul_of_nonneg_left hb (div_pos (inv_pos.2 hs0) hε).le
      _ = M / ε * ‖W (φ s)‖ + M / ε * c := by field_simp
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hfc hfd le_rfl hfb
  intro t ht
  have hts : Real.exp (ε * t) ∈ Icc sa sb :=
    ⟨Real.exp_le_exp.2 (by nlinarith [ht.1]), Real.exp_le_exp.2 (by nlinarith [ht.2])⟩
  have h1 := hgr _ hts
  simp only [f, Function.comp, hφexp] at h1
  rw [show φ sa = a from hφexp a] at h1
  refine h1.trans (le_of_eq ?_)
  by_cases hK : M / ε = 0
  · rw [hK, gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 hK, mul_div_cancel_left₀ c hK]; ring

end Gronwall
section Incoming

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- **Incoming limit.** If the generator obeys `‖A t‖ ≤ M exp (ε t)` up to the horizon `T`, the
propagators `U(t, t₀)` from `t₀` have a limit `U(t, -∞)` as `t₀ → -∞`, with an explicit error
bound. The limit composes with the finite propagators and solves the same equation. -/
theorem incomingPropagator_limit (A : ℝ → B) (hA : Continuous A) {ε M T : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hBound : ∀ t ≤ T, ‖A t‖ ≤ M * Real.exp (ε * t))
    (U : ℝ → ℝ → B) (hU : ∀ t₀ ≤ T, IsForwardPropagator A t₀ T (fun t => U t t₀)) :
    ∃ Uinf : ℝ → B,
      (∀ t ≤ T, Tendsto (fun t₀ => U t t₀) atBot (𝓝 (Uinf t))) ∧
      (∀ t₀ t, t₀ ≤ t → t ≤ T → ‖Uinf t - U t t₀‖ ≤
        Real.exp (M / ε * Real.exp (ε * t)) * (Real.exp (M / ε * Real.exp (ε * t₀)) - 1)) ∧
      (∀ t₀ t, t₀ ≤ t → t ≤ T → Uinf t = U t t₀ * Uinf t₀) ∧
      (∀ t ≤ T, HasDerivWithinAt Uinf (A t * Uinf t) (Iic T) t) := by
  set K := M / ε with hKdef
  have hK : 0 ≤ K := div_nonneg hM hε.le
  set bnd : ℝ → ℝ → ℝ := fun t t₀ =>
    Real.exp (K * Real.exp (ε * t)) * (Real.exp (K * Real.exp (ε * t₀)) - 1)
  -- Grönwall bounds for a single propagator
  have hNorm : ∀ t₀ t, t₀ ≤ t → t ≤ T →
      ‖U t t₀‖ ≤ Real.exp (K * (Real.exp (ε * t) - Real.exp (ε * t₀))) := by
    intro t₀ t h0 h1
    have hP := hU t₀ (h0.trans h1)
    have := norm_le_of_switched_deriv_bound (W := fun s => U s t₀) (c := 0) hε hP.2
      (fun s hs => by
        rw [add_zero]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hBound s hs.2) (norm_nonneg _))) t ⟨h0, h1⟩
    simpa [hP.1] using this
  have hNearOne : ∀ t₁ t, t₁ ≤ t → t ≤ T →
      ‖U t t₁ - 1‖ ≤ Real.exp (K * (Real.exp (ε * t) - Real.exp (ε * t₁))) - 1 := by
    intro t₁ t h0 h1
    have hP := hU t₁ (h0.trans h1)
    have := norm_le_of_switched_deriv_bound (W := fun s => U s t₁ - 1) (c := 1) hε
      (fun s hs => (hP.2 s hs).sub_const 1)
      (fun s hs => by
        show ‖A s * U s t₁‖ ≤ _
        have hU1 : ‖U s t₁‖ ≤ ‖U s t₁ - 1‖ + 1 := by
          simpa using norm_add_le (U s t₁ - 1) 1
        calc ‖A s * U s t₁‖ ≤ ‖A s‖ * ‖U s t₁‖ := norm_mul_le _ _
          _ ≤ ‖A s‖ * (‖U s t₁ - 1‖ + 1) := mul_le_mul_of_nonneg_left hU1 (norm_nonneg _)
          _ ≤ M * Real.exp (ε * s) * (‖U s t₁ - 1‖ + 1) :=
              mul_le_mul_of_nonneg_right (hBound s hs.2) (by positivity)) t ⟨h0, h1⟩
    simpa [hP.1] using this
  -- composition of finite propagators
  have hCocycle : ∀ t₁ t₀ t, t₁ ≤ t₀ → t₀ ≤ t → t ≤ T → U t t₁ = U t t₀ * U t₀ t₁ := by
    intro t₁ t₀ t h10 h0 h1
    have hP0 := hU t₀ (h0.trans h1)
    have hP1 := hU t₁ ((h10.trans h0).trans h1)
    refine linearSolution_eqOn A hA (U := fun s => U s t₁) (V := fun s => U s t₀ * U t₀ t₁)
      (fun s hs => (hP1.2 s ⟨h10.trans hs.1, hs.2⟩).mono (Icc_subset_Icc_left h10))
      (fun s hs => by simpa [mul_assoc] using (hP0.2 s hs).mul_const (U t₀ t₁))
      (by simp [hP0.1]) ⟨h0, h1⟩
  have hDiff : ∀ t₁ t₀ t, t₁ ≤ t₀ → t₀ ≤ t → t ≤ T → ‖U t t₁ - U t t₀‖ ≤ bnd t t₀ := by
    intro t₁ t₀ t h10 h0 h1
    rw [hCocycle t₁ t₀ t h10 h0 h1, ← mul_sub_one]
    have e0 : 0 ≤ Real.exp (ε * t₀) := (Real.exp_pos _).le
    have e1 : 0 ≤ Real.exp (ε * t₁) := (Real.exp_pos _).le
    have hmono : Real.exp (ε * t₁) ≤ Real.exp (ε * t₀) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hA1 : Real.exp (K * (Real.exp (ε * t) - Real.exp (ε * t₀))) ≤
        Real.exp (K * Real.exp (ε * t)) := Real.exp_le_exp.2 (by nlinarith)
    have hA2 : Real.exp (K * (Real.exp (ε * t₀) - Real.exp (ε * t₁))) - 1 ≤
        Real.exp (K * Real.exp (ε * t₀)) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.2 (by nlinarith)) 1
    have hA3 : 0 ≤ Real.exp (K * Real.exp (ε * t₀)) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (by positivity))
    calc ‖U t t₀ * (U t₀ t₁ - 1)‖ ≤ ‖U t t₀‖ * ‖U t₀ t₁ - 1‖ := norm_mul_le _ _
      _ ≤ Real.exp (K * Real.exp (ε * t)) * (Real.exp (K * Real.exp (ε * t₀)) - 1) :=
          mul_le_mul ((hNorm t₀ t h0 h1).trans hA1)
            ((hNearOne t₁ t₀ h10 (h0.trans h1)).trans hA2) (norm_nonneg _) (Real.exp_pos _).le
  have hBndLim : ∀ t, Tendsto (fun t₀ => bnd t t₀) atBot (𝓝 0) := by
    intro t
    have h1 : Tendsto (fun t₀ : ℝ => Real.exp (ε * t₀)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)
    have h2 : Tendsto (fun t₀ : ℝ => Real.exp (K * Real.exp (ε * t₀)) - 1) atBot (𝓝 0) := by
      have h1' : Tendsto (fun t₀ : ℝ => K * Real.exp (ε * t₀)) atBot (𝓝 0) := by
        simpa using h1.const_mul K
      have := ((Real.continuous_exp.tendsto 0).comp h1').sub_const 1
      simpa using this
    simpa using h2.const_mul (Real.exp (K * Real.exp (ε * t)))
  -- existence of the limit
  have hExists : ∀ t ≤ T, ∃ L, Tendsto (fun t₀ => U t t₀) atBot (𝓝 L) := by
    intro t ht
    set u : ℝ → B := fun x => U t (-x)
    have hCauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff']
      intro δ hδ
      obtain ⟨N, hN⟩ := (eventually_atBot.1
        ((hBndLim t).eventually (gt_mem_nhds hδ))).imp fun N h => h
      refine ⟨max (-N) (-t), fun n hn => ?_⟩
      have hNt : -max (-N) (-t) ≤ t := neg_le.2 (le_max_right _ _)
      rw [dist_eq_norm]
      exact (hDiff (-n) (-max (-N) (-t)) t (neg_le_neg hn) hNt ht).trans_lt
        (hN _ (neg_le.2 (le_max_left _ _)))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨L, ?_⟩
    have := hL.comp tendsto_neg_atBot_atTop
    simpa [u, Function.comp_def] using this
  set Uinf : ℝ → B := fun t => limUnder atBot (fun t₀ => U t t₀)
  have hLim : ∀ t ≤ T, Tendsto (fun t₀ => U t t₀) atBot (𝓝 (Uinf t)) :=
    fun t ht => tendsto_nhds_limUnder (hExists t ht)
  have hCo : ∀ t₀ t, t₀ ≤ t → t ≤ T → Uinf t = U t t₀ * Uinf t₀ := by
    intro t₀ t h0 h1
    refine tendsto_nhds_unique (hLim t h1) ?_
    refine ((hLim t₀ (h0.trans h1)).const_mul (U t t₀)).congr' ?_
    filter_upwards [eventually_le_atBot t₀] with t₁ h10
    exact (hCocycle t₁ t₀ t h10 h0 h1).symm
  refine ⟨Uinf, hLim, fun t₀ t h0 h1 => ?_, hCo, fun t ht => ?_⟩
  · refine le_of_tendsto ((hLim t h1).sub_const (U t t₀)).norm ?_
    filter_upwards [eventually_le_atBot t₀] with t₁ h10
    exact hDiff t₁ t₀ t h10 h0 h1
  · have hP := hU (t - 1) (by linarith)
    have hd := ((hP.2 t ⟨by linarith, ht⟩).mul_const (Uinf (t - 1))).mono_of_mem_nhdsWithin
      (by
        have := inter_mem_nhdsWithin (Iic T) (Ici_mem_nhds (show t - 1 < t by linarith))
        rwa [Iic_inter_Ici] at this)
    rw [mul_assoc, ← hCo (t - 1) t (by linarith) ht] at hd
    refine hd.congr_of_eventuallyEq ?_ (hCo (t - 1) t (by linarith) ht)
    filter_upwards [inter_mem_nhdsWithin (Iic T) (Ioi_mem_nhds (show t - 1 < t by linarith))]
      with s hs
    exact hCo (t - 1) s hs.2.le hs.1

end Incoming

section Concrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Free evolution `exp (i t H₀)`. -/
noncomputable def freeEvolution (H₀ : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (t • (Complex.I • H₀))

/-- Interaction picture `V_I(t) = exp (i t H₀) V exp (-i t H₀)`. -/
noncomputable def interactionPicture (H₀ V : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  freeEvolution H₀ t * V * freeEvolution H₀ (-t)

/-- Generator of `i ∂ₜ U = g exp (-ε |t|) V_I(t) U`, written as `∂ₜ U = A(t) U`. -/
noncomputable def switchedGenerator (H₀ V : E →L[ℂ] E) (ε g t : ℝ) : E →L[ℂ] E :=
  (-(Complex.I * ((g * Real.exp (-(ε * |t|)) : ℝ) : ℂ))) • interactionPicture H₀ V t

/-- Unit-coupling exponential ramp `exp (ε t)` on the whole line (auxiliary). -/
private noncomputable def rampGenerator (H₀ V : E →L[ℂ] E) (ε t : ℝ) : E →L[ℂ] E :=
  (-(Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) • interactionPicture H₀ V t

private lemma freeEvolution_add (H₀ : E →L[ℂ] E) (a b : ℝ) :
    freeEvolution H₀ (a + b) = freeEvolution H₀ a * freeEvolution H₀ b := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold freeEvolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left a).smul_right b)

private lemma freeEvolution_zero (H₀ : E →L[ℂ] E) : freeEvolution H₀ 0 = 1 := by
  simp [freeEvolution]

private lemma freeEvolution_neg_mul (H₀ : E →L[ℂ] E) (a : ℝ) :
    freeEvolution H₀ (-a) * freeEvolution H₀ a = 1 := by
  rw [← freeEvolution_add, neg_add_cancel, freeEvolution_zero]

private lemma freeEvolution_continuous (H₀ : E →L[ℂ] E) : Continuous (freeEvolution H₀) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma freeEvolution_hasDerivAt (H₀ : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (freeEvolution H₀) (freeEvolution H₀ t * (Complex.I • H₀)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H₀) t

private lemma commute_freeEvolution (H₀ : E →L[ℂ] E) (t : ℝ) :
    Commute (Complex.I • H₀) (freeEvolution H₀ t) :=
  ((Commute.refl _).smul_right t).exp_right

private lemma norm_freeEvolution [Nontrivial E] (H₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    ‖freeEvolution H₀ t‖ = 1 := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine CStarRing.norm_of_mem_unitary (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_)
  rw [skewAdjoint.mem_iff, star_smul, star_smul, hH₀.star_eq]; simp

private lemma norm_interactionPicture_le [Nontrivial E] (H₀ V : E →L[ℂ] E)
    (hH₀ : IsSelfAdjoint H₀) (t : ℝ) : ‖interactionPicture H₀ V t‖ ≤ ‖V‖ := by
  unfold interactionPicture
  calc ‖freeEvolution H₀ t * V * freeEvolution H₀ (-t)‖
      ≤ ‖freeEvolution H₀ t‖ * ‖V‖ * ‖freeEvolution H₀ (-t)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖V‖ := by rw [norm_freeEvolution H₀ hH₀, norm_freeEvolution H₀ hH₀]; ring

private lemma interactionPicture_continuous (H₀ V : E →L[ℂ] E) :
    Continuous (interactionPicture H₀ V) :=
  ((freeEvolution_continuous H₀).mul continuous_const).mul
    ((freeEvolution_continuous H₀).comp continuous_neg)

private lemma switchedGenerator_continuous (H₀ V : E →L[ℂ] E) (ε g : ℝ) :
    Continuous (switchedGenerator H₀ V ε g) := by
  unfold switchedGenerator
  have : Continuous fun t : ℝ => (-(Complex.I * ((g * Real.exp (-(ε * |t|)) : ℝ) : ℂ))) := by
    fun_prop
  exact this.smul (interactionPicture_continuous H₀ V)

private lemma rampGenerator_continuous (H₀ V : E →L[ℂ] E) (ε : ℝ) :
    Continuous (rampGenerator H₀ V ε) := by
  unfold rampGenerator
  have : Continuous fun t : ℝ => (-(Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) := by
    fun_prop
  exact this.smul (interactionPicture_continuous H₀ V)

private lemma norm_switchedGenerator_le [Nontrivial E] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (ε g t : ℝ) (ht : t ≤ 0) :
    ‖switchedGenerator H₀ V ε g t‖ ≤ |g| * ‖V‖ * Real.exp (ε * t) := by
  unfold switchedGenerator
  rw [abs_of_nonpos ht, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp,
    show -(ε * -t) = ε * t by ring]
  calc |g| * Real.exp (ε * t) * ‖interactionPicture H₀ V t‖
      ≤ |g| * Real.exp (ε * t) * ‖V‖ :=
        mul_le_mul_of_nonneg_left (norm_interactionPicture_le H₀ V hH₀ t) (by positivity)
    _ = _ := by ring

private lemma norm_rampGenerator_le [Nontrivial E] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (ε t : ℝ) : ‖rampGenerator H₀ V ε t‖ ≤ ‖V‖ * Real.exp (ε * t) := by
  unfold rampGenerator
  rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp, mul_comm ‖V‖]
  exact mul_le_mul_of_nonneg_left (norm_interactionPicture_le H₀ V hH₀ t) (by positivity)

/-- **Goal 1, existence.** The switched interaction-picture propagator `U(t, t₀)` exists
on `t₀ ≤ t ≤ 0`. -/
theorem switchedPropagator_exists (H₀ V : E →L[ℂ] E) (ε g : ℝ) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    ∃ U : ℝ → E →L[ℂ] E, IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 U :=
  forwardPropagator_exists _ (switchedGenerator_continuous H₀ V ε g) ht₀

/-- **Goal 1, incoming limit.** For self-adjoint `H₀`, `U(t, t₀)` converges as `t₀ → -∞` for
every `t ≤ 0`, with error at most `exp (K e^{ε t}) (exp (K e^{ε t₀}) - 1)` where
`K = |g| ‖V‖ / ε`, and the limit `U(t, -∞)` solves the same equation. -/
theorem switchedPropagator_incoming [Nontrivial E] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ) (U : ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ t₀ ≤ 0, IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U t t₀)) :
    ∃ Uinf : ℝ → E →L[ℂ] E,
      (∀ t ≤ 0, Tendsto (fun t₀ => U t t₀) atBot (𝓝 (Uinf t))) ∧
      (∀ t₀ t, t₀ ≤ t → t ≤ 0 → ‖Uinf t - U t t₀‖ ≤
        Real.exp (|g| * ‖V‖ / ε * Real.exp (ε * t)) *
          (Real.exp (|g| * ‖V‖ / ε * Real.exp (ε * t₀)) - 1)) ∧
      (∀ t ≤ 0, HasDerivWithinAt Uinf (switchedGenerator H₀ V ε g t * Uinf t) (Iic 0) t) := by
  obtain ⟨Uinf, h1, h2, -, h4⟩ := incomingPropagator_limit _
    (switchedGenerator_continuous H₀ V ε g) hε (by positivity)
    (fun t ht => norm_switchedGenerator_le H₀ V hH₀ ε g t ht) U hU
  exact ⟨Uinf, h1, h2, h4⟩

private lemma freeEvolution_neg_mul_ramp (H₀ V : E →L[ℂ] E) {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g)
    {t : ℝ} (ht : t ≤ 0) :
    freeEvolution H₀ (-(Real.log g / ε)) * rampGenerator H₀ V ε (t + Real.log g / ε) =
      switchedGenerator H₀ V ε g t * freeEvolution H₀ (-(Real.log g / ε)) := by
  set τ := Real.log g / ε
  have hexp : Real.exp (ε * (t + τ)) = g * Real.exp (-(ε * |t|)) := by
    rw [abs_of_nonpos ht, mul_add, Real.exp_add, show ε * τ = Real.log g by
      simp only [τ]; field_simp, Real.exp_log hg, show -(ε * -t) = ε * t by ring, mul_comm]
  unfold rampGenerator switchedGenerator interactionPicture
  rw [hexp, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [show t + τ = τ + t by ring, freeEvolution_add, show -(τ + t) = -t + -τ by ring,
    freeEvolution_add]
  calc freeEvolution H₀ (-τ) * (freeEvolution H₀ τ * freeEvolution H₀ t * V *
        (freeEvolution H₀ (-t) * freeEvolution H₀ (-τ)))
      = (freeEvolution H₀ (-τ) * freeEvolution H₀ τ) *
          (freeEvolution H₀ t * V * freeEvolution H₀ (-t)) * freeEvolution H₀ (-τ) := by
        noncomm_ring
    _ = _ := by rw [freeEvolution_neg_mul, one_mul]

/-- Conjugating a unit-coupling ramp propagator by the free evolution over the time shift
`τ = log g / ε` gives a coupling-`g` switched propagator. -/
private lemma translated_propagator (H₀ V : E →L[ℂ] E) {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g)
    {t₀ T : ℝ} (hτT : Real.log g / ε ≤ T) {W : ℝ → E →L[ℂ] E}
    (hW : IsForwardPropagator (rampGenerator H₀ V ε) (t₀ + Real.log g / ε) T W) :
    IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t =>
      freeEvolution H₀ (-(Real.log g / ε)) * W (t + Real.log g / ε) *
        freeEvolution H₀ (Real.log g / ε)) := by
  set τ := Real.log g / ε
  refine ⟨by simp [hW.1, freeEvolution_neg_mul], fun t ht => ?_⟩
  have hWt := hW.2 (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshift : HasDerivWithinAt (fun t => W (t + τ))
      (rampGenerator H₀ V ε (t + τ) * W (t + τ)) (Icc t₀ 0) t := by
    have hmaps : MapsTo (fun s : ℝ => s + τ) (Icc t₀ 0) (Icc (t₀ + τ) T) :=
      fun s hs => ⟨by have := hs.1; simp only; linarith, by have := hs.2; simp only; linarith⟩
    have hid : HasDerivWithinAt (fun s : ℝ => s + τ) 1 (Icc t₀ 0) t :=
      ((hasDerivAt_id' t).add_const τ).hasDerivWithinAt
    have := hWt.hasFDerivWithinAt.comp_hasDerivWithinAt t hid hmaps
    simpa [Function.comp_def] using this
  have h := (hshift.const_mul (freeEvolution H₀ (-τ))).mul_const (freeEvolution H₀ τ)
  convert h using 1
  rw [← mul_assoc (freeEvolution H₀ (-τ)), freeEvolution_neg_mul_ramp H₀ V hε hg ht.2]
  noncomm_ring

/-- **Goal 2: the incoming Gell-Mann–Low identity.** With `S_g = U_{ε,g}(0, -∞)` the incoming
switched propagator at coupling `g > 0`, and `H₀ Φ₀ = E₀ Φ₀`,
`(H₀ + g V - E₀) S_g Φ₀ = i ε g ∂_g (S_g Φ₀)`. -/
theorem gellMannLow_incoming_identity [Nontrivial E] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (Φ₀ : E) (E₀ : ℂ) (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀) {ε : ℝ} (hε : 0 < ε)
    (U : ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U g t t₀)) :
    ∃ S : ℝ → E →L[ℂ] E,
      (∀ g, 0 < g → Tendsto (fun t₀ => U g 0 t₀) atBot (𝓝 (S g))) ∧
      ∀ g, 0 < g → ∃ d : E, HasDerivAt (fun g' => S g' Φ₀) d g ∧
        (Complex.I * ((ε * g : ℝ) : ℂ)) • d =
          H₀ (S g Φ₀) + (g : ℂ) • V (S g Φ₀) - E₀ • S g Φ₀ := by
  have hLim : ∀ g, 0 < g → ∃ L, Tendsto (fun t₀ => U g 0 t₀) atBot (𝓝 L) := fun g hg => by
    obtain ⟨Uinf, h1, -⟩ := switchedPropagator_incoming H₀ V hH₀ hε g (U g) (hU g hg)
    exact ⟨Uinf 0, h1 0 le_rfl⟩
  set S : ℝ → E →L[ℂ] E := fun g => limUnder atBot (fun t₀ => U g 0 t₀)
  have hS : ∀ g, 0 < g → Tendsto (fun t₀ => U g 0 t₀) atBot (𝓝 (S g)) :=
    fun g hg => tendsto_nhds_limUnder (hLim g hg)
  refine ⟨S, hS, fun g hg => ?_⟩
  set τf : ℝ → ℝ := fun g' => Real.log g' / ε
  set T : ℝ := |τf g| + 1
  have hτT : τf g < T := by have := le_abs_self (τf g); simp only [T]; linarith
  -- an auxiliary unit-coupling ramp family up to the horizon `T`
  have hex : ∀ s₀ : ℝ, ∃ W : ℝ → E →L[ℂ] E,
      s₀ ≤ T → IsForwardPropagator (rampGenerator H₀ V ε) s₀ T W := fun s₀ => by
    by_cases h : s₀ ≤ T
    · obtain ⟨W, hW⟩ := forwardPropagator_exists _ (rampGenerator_continuous H₀ V ε) h
      exact ⟨W, fun _ => hW⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose W hW using hex
  obtain ⟨Winf, hWlim, -, -, hWd⟩ := incomingPropagator_limit _
    (rampGenerator_continuous H₀ V ε) hε (norm_nonneg V)
    (fun t _ => norm_rampGenerator_le H₀ V hH₀ ε t) (fun t s₀ => W s₀ t) hW
  set X : ℝ → E →L[ℂ] E := fun τ => freeEvolution H₀ (-τ) * Winf τ * freeEvolution H₀ τ
  -- representation of the incoming state through the translated ramp
  have hRep : ∀ g', 0 < g' → τf g' < T → S g' = X (τf g') := by
    intro g' hg' hτ'
    have hEq : ∀ t₀ ≤ 0, U g' 0 t₀ =
        freeEvolution H₀ (-τf g') * W (t₀ + τf g') (τf g') * freeEvolution H₀ (τf g') := by
      intro t₀ ht₀
      have hP := translated_propagator H₀ V hε hg' hτ'.le (hW (t₀ + τf g') (by linarith))
      have h1 := (hU g' hg' t₀ ht₀).1
      have h2 := hP.1
      have := linearSolution_eqOn _ (switchedGenerator_continuous H₀ V ε g') (hU g' hg' t₀ ht₀).2
        hP.2 (h1.trans h2.symm) ⟨ht₀, le_rfl⟩
      simpa [τf] using this
    refine tendsto_nhds_unique (hS g' hg') ?_
    have hshift : Tendsto (fun t₀ => t₀ + τf g') atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
    have := ((hWlim (τf g') hτ'.le).comp hshift).const_mul (freeEvolution H₀ (-τf g'))
    refine (this.mul_const (freeEvolution H₀ (τf g'))).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t₀ ht₀
    exact (hEq t₀ ht₀).symm
  -- derivative of the translated representation
  set τ := τf g
  have hWd' : HasDerivAt Winf (rampGenerator H₀ V ε τ * Winf τ) τ :=
    (hWd τ hτT.le).hasDerivAt (Iic_mem_nhds hτT)
  have hNeg : HasDerivAt (fun s => freeEvolution H₀ (-s))
      (-(freeEvolution H₀ (-τ) * (Complex.I • H₀))) τ := by
    have := (freeEvolution_hasDerivAt H₀ (-τ)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_neg τ)
    simpa [Function.comp_def] using this
  have hX : HasDerivAt X
      ((-(freeEvolution H₀ (-τ) * (Complex.I • H₀)) * Winf τ +
          freeEvolution H₀ (-τ) * (rampGenerator H₀ V ε τ * Winf τ)) * freeEvolution H₀ τ +
        freeEvolution H₀ (-τ) * Winf τ * (freeEvolution H₀ τ * (Complex.I • H₀))) τ :=
    (hNeg.mul hWd').mul (freeEvolution_hasDerivAt H₀ τ)
  have hD : (-(freeEvolution H₀ (-τ) * (Complex.I • H₀)) * Winf τ +
          freeEvolution H₀ (-τ) * (rampGenerator H₀ V ε τ * Winf τ)) * freeEvolution H₀ τ +
        freeEvolution H₀ (-τ) * Winf τ * (freeEvolution H₀ τ * (Complex.I • H₀)) =
      -((Complex.I • H₀) * X τ) + (-(Complex.I * (g : ℂ))) • (V * X τ) +
        X τ * (Complex.I • H₀) := by
    have hk := freeEvolution_neg_mul_ramp H₀ V hε hg (le_refl (0 : ℝ))
    rw [zero_add] at hk
    have hc := (commute_freeEvolution H₀ (-τ)).eq
    have hsg : switchedGenerator H₀ V ε g 0 = (-(Complex.I * (g : ℂ))) • V := by
      simp [switchedGenerator, interactionPicture, freeEvolution_zero]
    simp only [X]
    rw [← hc, show freeEvolution H₀ (-τ) * (rampGenerator H₀ V ε τ * Winf τ) =
      (freeEvolution H₀ (-τ) * rampGenerator H₀ V ε τ) * Winf τ by noncomm_ring, hk, hsg]
    simp only [smul_mul_assoc, mul_assoc, neg_mul, add_mul]
    rfl
  let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E Φ₀).restrictScalars ℝ
  have hXΦ := ev.hasFDerivAt.comp_hasDerivAt τ hX
  rw [hD] at hXΦ
  have hτd : HasDerivAt τf (g⁻¹ / ε) g := (Real.hasDerivAt_log hg.ne').div_const ε
  have hcomp := hXΦ.hasFDerivAt.comp_hasDerivAt g hτd
  simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] at hcomp
  refine ⟨_, hcomp.congr_of_eventuallyEq ?_, ?_⟩
  · have hcont : ContinuousAt τf g :=
      (Real.continuousAt_log hg.ne').div_const ε
    filter_upwards [Ioi_mem_nhds hg, hcont.eventually (Iio_mem_nhds hτT)] with g' hg' hτ'
    simp [ev, hRep g' hg' hτ']
  · rw [hRep g hg hτT]
    simp only [ev, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply, hΦ₀, map_smul]
    rw [← Complex.coe_smul]
    change _ = H₀ (X τ Φ₀) + (g : ℂ) • V (X τ Φ₀) - E₀ • X τ Φ₀
    have hg0 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    match_scalars
    all_goals field_simp [hg0, hε0]
    all_goals simp only [Complex.I_sq]
    all_goals ring


end Concrete


end Coelestis.QuantumFieldTheory
