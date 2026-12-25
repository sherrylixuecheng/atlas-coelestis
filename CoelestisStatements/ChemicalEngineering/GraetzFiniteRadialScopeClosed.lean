import CoelestisStatements.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-26 · Scope-closed finite radial Graetz mode: energy identity and `4 < λ ≤ 8` (part of CE-10)

The tube radius is normalized to `1`.  A single radial mode `R` has regular-axis
flux `J(0)=0`, zero wall value `R(1)=0`, and satisfies
`J = r R'`, `J' = -λ r (1-r²) R` on the closed radial interval.  Here `λ` enters the
radial equation linearly (it is the eigenvalue itself, not its square).

Assumptions, all explicit hypotheses:
* continuity of `R` and `R'`, the radial equation and the two boundary conditions;
* the variational (minimum) principle `hVar`: for every continuously differentiable
  trial `φ` with `φ(1)=0`, `λ ∫₀¹ r(1-r²) φ² ≤ ∫₀¹ r φ'²`.  This says that `λ` is at most
  the infimum of the Rayleigh quotient over wall-vanishing trials, i.e. that `λ` is the
  lowest Graetz eigenvalue;
* positivity of the mode in the open interior, `R > 0` on `(0,1)` (the first mode has no
  interior node).

Conclusions: the radial energy identity `∫ r R'² = λ ∫ r(1-r²) R²`; the upper bound
`λ ≤ 8` from the trial `1 - r²` in `hVar` (energy `1`, weighted norm `1/8`); and the lower
bound `4 < λ`, which uses the radial equation: testing it against `1 - r²` gives
`λ ∫ r(1-r²)² R = 4 ∫ r R`, and `0 < ∫ r(1-r²)² R < ∫ r R` for a positive mode.  The
physical first value is about `7.313`.

Not covered: existence of the first eigenfunction, the variational principle itself
(assumed, not derived), spectral completeness, an axial inlet expansion, the full
Graetz/Lévêque solution, or a Nusselt limit.
-/

set_option autoImplicit false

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
  sorry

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
  sorry

end Coelestis.ChemicalEngineering
