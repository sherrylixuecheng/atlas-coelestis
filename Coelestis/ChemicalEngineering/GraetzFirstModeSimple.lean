import Mathlib
import Coelestis.ChemicalEngineering.GraetzFirstModeUnique

/-!
# CE-10 · Simplicity of the positive first Graetz mode

Theory. The radial Graetz eigenproblem for fully developed Hagen–Poiseuille flow in a
circular tube with uniform wall temperature: `(r R')' = −q r (1 − r²) R` on `(0,1)`,
regular at the axis and with `R(1) = 0`. `graetz_first_mode_unique` (CE-17) shows that at
most one `q` admits a mode with `R > 0` on `(0,1)`. This file adds that the positive mode
itself is unique up to a positive factor: any two positive modes `(q₁, R₁, J₁)` and
`(q₂, R₂, J₂)` satisfy `q₁ = q₂` and `R₂ = c R₁`, `J₂ = c J₁` on `[0,1]` for one `c > 0`.
Conversely a positive multiple of a positive mode is again a positive mode.

Setting and assumptions. Dimensionless radius `r ∈ [0,1]`. A positive mode is
`IsGraetzPositiveMode q R J` from CE-17: `R` and the flux `J = r R'` are continuous on `ℝ`,
`J(0) = 0`, `R(1) = 0`, `R > 0` on `(0,1)`, and on `(0,1)` both `R' = J / r` and
`J' = −q r (1 − r²) R`. The proportionality is claimed on the closed interval `[0,1]` only;
outside it the functions are unconstrained.

Proof sketch. With equal `q` the Lagrange identity gives `W = R₁ J₂ − R₂ J₁` zero
derivative on `(0,1)`; `W` is continuous and `W(1) = 0`, so by the mean value theorem
`W ≡ 0` on `[0,1]`. On `(0,1)`, `(R₂ / R₁)' = (R₁ R₂' − R₂ R₁') / R₁² = W / (r R₁²) = 0`,
so `R₂ / R₁` equals a constant `c`, positive because both profiles are. Differentiating
`R₂ = c R₁` on the open interval gives `J₂ / r = c J₁ / r`, hence `J₂ = c J₁` on `(0,1)`.
Both identities extend to `[0,1]` by continuity, since `[0,1]` is the closure of `(0,1)`.
For different `q`, CE-17 first equalizes the eigenvalues.

Catalogue ids: CE-10 (Graetz problem), extending CE-17 (uniqueness of the first eigenvalue).

Not covered: modes of arbitrary sign (simplicity in the full Sturm–Liouville sense), the
higher modes and their ordering, completeness of the eigenfunctions, the series solution of
the full Graetz problem in the axial variable, and the limiting Nusselt number.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ChemicalEngineering

/-- A positive multiple of a positive Graetz mode is again a positive Graetz mode. -/
theorem graetz_positive_mode_smul (q c : ℝ) (R J : ℝ → ℝ) (hc : 0 < c)
    (h : IsGraetzPositiveMode q R J) :
    IsGraetzPositiveMode q (fun r => c * R r) (fun r => c * J r) := by
  obtain ⟨hRc, hJc, hJ0, hR1, hpos, hd⟩ := h
  refine ⟨by fun_prop, by fun_prop, by simp [hJ0], by simp [hR1],
    fun r hr => mul_pos hc (hpos r hr), fun r hr => ⟨?_, ?_⟩⟩
  · convert ((hd r hr).1.const_mul c) using 1
    ring
  · convert ((hd r hr).2.const_mul c) using 1
    ring

/-- Wronskian identity for two positive modes with the same eigenvalue:
`R₁ J₂ − R₂ J₁ = 0` on `[0,1]`. -/
theorem graetz_positive_mode_wronskian_zero (q : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q R₁ J₁) (h₂ : IsGraetzPositiveMode q R₂ J₂) :
    ∀ r ∈ Icc (0 : ℝ) 1, R₁ r * J₂ r - R₂ r * J₁ r = 0 := by
  obtain ⟨hR₁c, hJ₁c, -, hR₁1, -, hd₁⟩ := h₁
  obtain ⟨hR₂c, hJ₂c, -, hR₂1, -, hd₂⟩ := h₂
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · subst hx1
    simp [hR₁1, hR₂1]
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun y => R₁ y * J₂ y - R₂ y * J₁ y) (fun _ => (0 : ℝ)) hx1 (by fun_prop)
    (fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
      have := graetz_lagrange_identity q q t R₁ J₁ R₂ J₂
        (hd₁ t ht').1 (hd₁ t ht').2 (hd₂ t ht').1 (hd₂ t ht').2
      simpa using this)
  have hne : (1 : ℝ) - x ≠ 0 := by linarith
  simp only [hR₁1, hR₂1, zero_mul, sub_zero] at hslope
  field_simp at hslope
  linarith

/-- Simplicity of the positive first Graetz mode at a fixed eigenvalue: two positive
modes with the same `q` are proportional on `[0,1]` with a positive constant, both in
the profile and in the flux. -/
theorem graetz_first_mode_simple_of_eq (q : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q R₁ J₁) (h₂ : IsGraetzPositiveMode q R₂ J₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0 : ℝ) 1, R₂ r = c * R₁ r ∧ J₂ r = c * J₁ r := by
  have hW := graetz_positive_mode_wronskian_zero q R₁ J₁ R₂ J₂ h₁ h₂
  obtain ⟨hR₁c, hJ₁c, -, -, hp₁, hd₁⟩ := h₁
  obtain ⟨hR₂c, hJ₂c, -, -, hp₂, hd₂⟩ := h₂
  -- the quotient `R₂ / R₁` has zero derivative on `(0,1)`
  have hq' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => R₂ y / R₁ y) 0 t := by
    intro t ht
    have hR₁t : R₁ t ≠ 0 := (hp₁ t ht).ne'
    have ht0 : t ≠ 0 := ht.1.ne'
    have h := (hd₂ t ht).1.div (hd₁ t ht).1 hR₁t
    convert h using 1
    have hw := hW t (Ioo_subset_Icc_self ht)
    field_simp
    linear_combination -hw
  have hconst : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x < y →
      R₂ y / R₁ y = R₂ x / R₁ x := by
    intro x hx y hy hxy
    have hcont : ContinuousOn (fun z => R₂ z / R₁ z) (Icc x y) :=
      hR₂c.continuousOn.div hR₁c.continuousOn (fun z hz =>
        (hp₁ z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).ne')
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun z => R₂ z / R₁ z) (fun _ => (0 : ℝ)) hxy hcont
      (fun t ht => hq' t ⟨lt_trans hx.1 ht.1, lt_trans ht.2 hy.2⟩)
    have hne : y - x ≠ 0 := by linarith
    field_simp at hslope
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set c := R₂ (1 / 2) / R₁ (1 / 2) with hc_def
  have hc : 0 < c := div_pos (hp₂ _ hhalf) (hp₁ _ hhalf)
  have hRo : EqOn R₂ (fun r => c * R₁ r) (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx' : R₂ x / R₁ x = c := by
      rcases lt_trichotomy x (1 / 2) with h | h | h
      · exact (hconst x hx _ hhalf h).symm
      · rw [h]
      · exact hconst _ hhalf x hx h
    have := (hp₁ x hx).ne'
    simp only
    rw [← hx']
    field_simp
  have hJo : EqOn J₂ (fun r => c * J₁ r) (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hev : (fun r => c * R₁ r) =ᶠ[nhds x] R₂ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy => (hRo hy).symm)
    have h1 : HasDerivAt R₂ (c * (J₁ x / x)) x :=
      ((hd₁ x hx).1.const_mul c).congr_of_eventuallyEq hev.symm
    have h2 := (hd₂ x hx).1.unique h1
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only
    field_simp at h2
    linarith
  have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
  have hR := hRo.of_subset_closure hR₂c.continuousOn (by fun_prop) Ioo_subset_Icc_self hcl
  have hJ := hJo.of_subset_closure hJ₂c.continuousOn (by fun_prop) Ioo_subset_Icc_self hcl
  exact ⟨c, hc, fun r hr => ⟨hR hr, hJ hr⟩⟩

/-- Simplicity of the positive first Graetz mode: any two positive modes, a priori with
different eigenvalues, have the same eigenvalue and are positive multiples of each other
on `[0,1]`, in the profile and in the flux. -/
theorem graetz_first_mode_simple (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    q₁ = q₂ ∧ ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0 : ℝ) 1, R₂ r = c * R₁ r ∧ J₂ r = c * J₁ r := by
  have hq := graetz_first_mode_unique q₁ q₂ R₁ J₁ R₂ J₂ h₁ h₂
  subst hq
  exact ⟨rfl, graetz_first_mode_simple_of_eq q₁ R₁ J₁ R₂ J₂ h₁ h₂⟩

end Coelestis.ChemicalEngineering
