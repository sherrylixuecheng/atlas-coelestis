import Mathlib

/-!
# GR-27 · Later cuts of complete generators under a uniform time slope

A time function along an affinely parametrized complete generator with
time derivative bounded below by a strictly positive constant hits
every later cut once. Applying this generator by generator gives an
injective transport to the later level when distinct generators are
disjoint. This covers a smooth family with the stated global slope and
disjointness assumptions. General event-horizon regularity, completeness
and the area Jacobian are additional geometric inputs.
-/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

/-- The positive slope gives a quantitative upper bound on the hitting parameter. -/
theorem null_cut_later_hitting_parameter (T : ℝ → ℝ) (c s b : ℝ)
    (hT : Differentiable ℝ T) (hc : 0 < c) (hSlope : ∀ t, c ≤ deriv T t)
    (hb : T s ≤ b) :
    ∃! t : ℝ, t ∈ Icc s (s + (b - T s) / c) ∧ T t = b := by
  let g : ℝ → ℝ := fun t => T t - c * t
  have hg (t : ℝ) : HasDerivAt g (deriv T t - c) t := by
    have h := (hT t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul c)
    rw [mul_one] at h
    exact h
  have hMono : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hg t).differentiableAt) (fun t => by rw [(hg t).deriv]; exact sub_nonneg.mpr (hSlope t))
  have hStrict : StrictMono T := strictMono_of_deriv_pos (fun t => hc.trans_le (hSlope t))
  let u := s + (b - T s) / c
  have hsu : s ≤ u := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hb) hc.le)
  have hEnd : b ≤ T u := by
    have h := hMono hsu
    change T s - c * s ≤ T u - c * u at h
    have hShift : c * u = c * s + (b - T s) := by
      dsimp only [u]
      field_simp [hc.ne'] <;> ring
    linarith
  obtain ⟨t, ht, hEq⟩ := intermediate_value_Icc hsu hT.continuous.continuousOn
    (show b ∈ Icc (T s) (T u) from ⟨hb, hEnd⟩)
  exact ⟨t, ⟨ht, hEq⟩, fun r hr => hStrict.injective (hr.2.trans hEq.symm)⟩

/-- Disjoint complete generators define an injective map from old labels into a later cut. -/
theorem null_cut_injective_transport {L X : Type*} (γ : L → ℝ → X) (τ : X → ℝ)
    (c a b : ℝ) (start : L → ℝ) (hc : 0 < c) (hab : a ≤ b)
    (hFirst : ∀ x, τ (γ x (start x)) = a)
    (hDifferentiable : ∀ x, Differentiable ℝ (τ ∘ γ x))
    (hSlope : ∀ x t, c ≤ deriv (τ ∘ γ x) t)
    (hDisjoint : ∀ x y s t, γ x s = γ y t → x = y) :
    ∃ hit : L → ℝ, (∀ x, start x ≤ hit x ∧ τ (γ x (hit x)) = b) ∧
      Function.Injective (fun x => γ x (hit x)) := by
  have hHit (x : L) : ∃ t, start x ≤ t ∧ τ (γ x t) = b := by
    obtain ⟨t, ht, _⟩ := null_cut_later_hitting_parameter (τ ∘ γ x) c (start x) b
      (hDifferentiable x) hc (hSlope x) (by simpa only [Function.comp_apply, hFirst] using hab)
    exact ⟨t, ht.1.1, ht.2⟩
  choose hit hhit using hHit
  refine ⟨hit, hhit, ?_⟩
  intro x y h
  exact hDisjoint x y (hit x) (hit y) h

end Coelestis.GeneralRelativity
