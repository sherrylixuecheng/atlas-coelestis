import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality
import Coelestis.ChemicalEngineering.GraetzRayleighTrial
import Coelestis.ChemicalEngineering.GraetzNusseltEnclosure

/-!
# CE-26 · Scope-closed finite radial Graetz mode: energy identity and `4 < λ ≤ 8` (part of CE-10)

The tube radius is normalized to `1`.  A single radial mode `R` has regular-axis
flux `J(0)=0`, zero wall value `R(1)=0`, and satisfies `J = r R'`,
`J' = -λ r (1-r²) R` on the closed radial interval; `λ` enters the radial equation
linearly.

Assumptions, all explicit hypotheses: continuity of `R` and `R'`, the radial equation and
boundary conditions; the variational (minimum) principle `hVar` — `λ ∫ r(1-r²) φ² ≤ ∫ r φ'²`
for every continuously differentiable trial with `φ(1)=0`, i.e. `λ` is the lowest
eigenvalue; and positivity `R > 0` on `(0,1)` (no interior node).

Proof sketch.
* Energy identity: `graetz_radial_energy` (CE-10).
* `λ ≤ 8`: instantiate `hVar` with `φ = 1 - r²`, `φ' = -2r`; the integrals are `1/8` and `1`
  (`graetz_polynomial_trial_integrals`).
* `4 < λ`: `(J(1-r²) + 2r²R)' = -λ r(1-r²)² R + 4 r R`, and the bracket vanishes at both
  ends, so `λ ∫ r(1-r²)² R = 4 ∫ r R`.  For `R > 0` on `(0,1)`,
  `0 < ∫ r(1-r²)² R` and `∫ r R - ∫ r(1-r²)² R = ∫ r(2r² - r⁴) R > 0`, hence `λ > 4`.

The physical first value is about `7.313`.  Not covered: existence of the first
eigenfunction, the variational principle itself (assumed), spectral completeness, an axial
inlet expansion, the full Graetz/Lévêque solution, or a Nusselt limit.
-/

set_option autoImplicit false

open Set

namespace Coelestis.ChemicalEngineering

theorem graetz_finite_radial_scope_closed (R dR J : ℝ → ℝ) (lam : ℝ)
    (hR : Continuous R) (hdR : Continuous dR)
    (hRd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hJ : ∀ r ∈ Set.uIcc (0 : ℝ) 1, J r = r * dR r)
    (hJd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J (-lam * graetzRadialWeight r * R r) r)
    (hJ₀ : J 0 = 0) (hR₁ : R 1 = 0)
    (hVar : ∀ φ dφ : ℝ → ℝ, Continuous φ → Continuous dφ →
      (∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (dφ r) r) → φ 1 = 0 →
      lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (φ r) ^ 2) ≤
        ∫ r in (0 : ℝ)..1, r * (dφ r) ^ 2)
    (hPos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < R r) :
    (∫ r in (0 : ℝ)..1, r * (dR r)^2) =
        lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2) ∧
      4 < lam ∧ lam ≤ 8 := by
  refine ⟨graetz_radial_energy R dR J lam hR hdR hRd hJ hJd hJ₀ hR₁, ?_, ?_⟩
  · -- Test the radial equation against the trial `1 - r²`.
    have hDiff (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun x => J x * (1 - x ^ 2) + 2 * x ^ 2 * R x)
          (-lam * (r * (1 - r ^ 2) ^ 2 * R r) + 4 * (r * R r)) r := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r := by
        simpa using ((hasDerivAt_id' r).pow 2).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * r)) r := by
        simpa using ((hasDerivAt_id' r).pow 2).const_mul 2
      apply (((hJd r hr).mul h1).add (h2.mul (hRd r hr))).congr_deriv
      rw [hJ r hr]
      unfold graetzRadialWeight
      ring
    have hA : Continuous (fun r : ℝ => r * (1 - r ^ 2) ^ 2 * R r) := by fun_prop
    have hB : Continuous (fun r : ℝ => r * R r) := by fun_prop
    have hA' : Continuous (fun r : ℝ => -lam * (r * (1 - r ^ 2) ^ 2 * R r)) := by fun_prop
    have hB' : Continuous (fun r : ℝ => 4 * (r * R r)) := by fun_prop
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff
      ((hA'.add hB').intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (hA'.intervalIntegrable 0 1) (hB'.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hInt
    simp only [hR₁, hJ₀] at hInt
    norm_num at hInt
    -- hInt : -lam * A + 4 * B = 0
    have hApos : 0 < ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) ^ 2 * R r := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hA.intervalIntegrable 0 1)
        (fun r hr => ?_) one_pos
      have h0 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      exact mul_pos (mul_pos hr.1 (pow_pos h0 2)) (hPos r hr)
    have hDpos : 0 < ∫ r in (0 : ℝ)..1, (r * R r - r * (1 - r ^ 2) ^ 2 * R r) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hB.sub hA).intervalIntegrable 0 1) (fun r hr => ?_) one_pos
      have hR' := hPos r hr
      have hr0 := hr.1
      have hr1 := hr.2
      have hpoly : 0 < r * (2 * r ^ 2 - r ^ 4) := by
        have h2 : 0 < 2 - r ^ 2 := by nlinarith
        have : 2 * r ^ 2 - r ^ 4 = r ^ 2 * (2 - r ^ 2) := by ring
        rw [this]
        positivity
      have : r * R r - r * (1 - r ^ 2) ^ 2 * R r = r * (2 * r ^ 2 - r ^ 4) * R r := by ring
      rw [this]
      positivity
    rw [intervalIntegral.integral_sub (hB.intervalIntegrable 0 1)
      (hA.intervalIntegrable 0 1)] at hDpos
    nlinarith
  · have h : lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) ≤
        ∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2 :=
      hVar (fun r => 1 - r ^ 2) (fun r => -2 * r) (by fun_prop) (by fun_prop)
        (fun r _ => by simpa using ((hasDerivAt_id' r).pow 2).const_sub 1) (by norm_num)
    rw [graetz_polynomial_trial_integrals.1, graetz_polynomial_trial_integrals.2] at h
    linarith

end Coelestis.ChemicalEngineering

/-!
## CE-26 · Finite radial Graetz mode: energy identity and `4 < λ ≤ 8` without the variational principle

**Theory.** The first radial Graetz eigenvalue of laminar tube flow with a constant wall
temperature (`λ₀ ≈ 7.313` in the normalization below).

**Setting.** Tube radius `1`. A radial mode `R` with continuous `R` and `R'`, flux `J = r R'`
on `[0, 1]`, `J' = −λ r (1 − r²) R` there, `J(0) = 0`, `R(1) = 0`, and `R > 0` on `(0, 1)`.

**What changes against CE-26.1 (`graetz_finite_radial_scope_closed`).** That theorem assumes the
Rayleigh minimum principle `hVar` (that `λ` is the lowest eigenvalue) and instantiates it at
`1 − r²` to get `λ ≤ 8`. Here `hVar` is dropped. Positivity of the mode alone forces
`7.313 < λ < 7.314` by the polynomial comparison certificates of CE-19
(`graetz_nusselt_enclosure`), which gives `4 < λ ≤ 8`. The energy identity is CE-10's
`graetz_radial_energy`, unchanged.

**Proof sketch.** Replace `J` by the globally continuous `r ↦ r R'(r)`, which agrees with `J` on
`[0, 1]` and therefore has the same derivative on `(0, 1)`; there `R' = J/r`. Apply
`graetz_nusselt_enclosure` with `q = λ`.

Not covered: existence of the mode (see `graetz_positive_mode_exists`), higher modes, the axial
problem and the Nusselt limit.

Catalogue id: CE-26 (uses CE-10, CE-19). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- **CE-26 without the variational principle.** A positive regular radial Graetz mode has the
energy identity and its separation constant satisfies `4 < λ ≤ 8`. -/
theorem graetz_finite_radial_bounds_of_positive_mode (R dR J : ℝ → ℝ) (lam : ℝ)
    (hR : Continuous R) (hdR : Continuous dR)
    (hRd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hJ : ∀ r ∈ Set.uIcc (0 : ℝ) 1, J r = r * dR r)
    (hJd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J (-lam * graetzRadialWeight r * R r) r)
    (hJ₀ : J 0 = 0) (hR₁ : R 1 = 0)
    (hPos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < R r) :
    (∫ r in (0 : ℝ)..1, r * (dR r)^2) =
        lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2) ∧
      4 < lam ∧ lam ≤ 8 := by
  have hMem : ∀ r ∈ Ioo (0 : ℝ) 1, r ∈ uIcc (0 : ℝ) 1 := fun r hr => by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hr
  have he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R ((r * dR r) / r) r ∧
      HasDerivAt (fun s => s * dR s) (-lam * graetzRadialWeight r * R r) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    refine ⟨?_, ?_⟩
    · have hCancel : r * dR r / r = dR r := by field_simp
      rw [hCancel]
      exact hRd r (hMem r hr)
    · refine (hJd r (hMem r hr)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact (hJ s (hMem s hs)).symm
  obtain ⟨hLower, hUpper⟩ := graetz_nusselt_enclosure R (fun s => s * dR s) lam hR
    (continuous_id.mul hdR) (by simp) hR₁ hPos he
  norm_num at hLower hUpper
  exact ⟨graetz_radial_energy R dR J lam hR hdR hRd hJ hJd hJ₀ hR₁, by linarith, by linarith⟩

end Coelestis.ChemicalEngineering
