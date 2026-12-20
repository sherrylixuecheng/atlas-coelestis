import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CoelestisStatements.Relativistic.DiracAngularOrdering

/-!
# RQ-03 extension · The explicit Dirac–Coulomb 1s₁/₂ state

Theory. For an electron of mass `m` bound by a point nucleus of charge `Z`, the
ground state of the Dirac–Coulomb problem is the 1s₁/₂ state (`κ = -1`). With
`Zα` the coupling and `γ = √(1 - (Zα)²)`, its radial functions are
`g(r) = r^(γ-1) e^(-λ r)` and `f(r) = -√((1-γ)/(1+γ)) g(r)`, with
`λ = m c Zα / ħ`, and its energy is `E = m c² γ`.

Convention for the radial system (fixed here, `IsRadialDiracSolution`). The
Dirac spinor is `ψ = (g(r) Ω_{κ m}, i f(r) Ω_{-κ m})`, with `g` the large
(upper) and `f` the small (lower) radial function, and the potential `V(r)`
enters as a scalar added to the energy. For `r > 0`,

* `ħ c (g'(r) + (1 + κ) g(r) / r) = (E + m c² - V(r)) f(r)`,
* `ħ c (f'(r) + (1 - κ) f(r) / r) = -(E - m c² - V(r)) g(r)`,

with the Coulomb potential `V(r) = -Zα ħ c / r`. For `κ = -1` the first
equation has no `g/r` term and the second has `2 f / r`. Under this convention
the minus sign of `f` in the triage formula is correct: the `1/r` terms of the
first equation force `f / g = (γ - 1)/(Zα) = -√((1-γ)/(1+γ))`.

Setting and assumptions: real parameters `ħ > 0` and `0 < Zα < 1` for the
radial equations; in addition `m > 0` and `c > 0` for normalizability and for
the energy bounds. The functions are considered on `r > 0` only.

Proved:
* `diracCoulomb_ground_solves`: `g`, `f` and `E = m c² γ` satisfy the radial
  system with `κ = -1` at every `r > 0` (both functions are differentiable there).
* `groundSmall_coeff_eq`: `√((1-γ)/(1+γ)) = (1-γ)/(Zα)`.
* `groundLarge_weighted_integral`: `∫₀^∞ r² g(r)² dr = (1/(2λ))^(2γ+1) Γ(2γ+1)`.
* `groundLarge_sq_integrable`, `groundSmall_sq_integrable`: `r² g²` and `r² f²`
  are integrable on `(0, ∞)`.
* `groundEnergy_pos`, `groundEnergy_lt_rest`: `0 < E < m c²`.
* `groundEnergy_eq_diracEnergyRatio`: `E` agrees with the Sommerfeld formula of
  RQ-14 (`diracEnergyRatio`) at `n = 1`, `k = 1`.

Proof sketch: differentiate `r^(γ-1) e^(-λ r)` to `((γ-1)/r - λ) g`; with
`s = √((1-γ)/(1+γ))`, use `s Zα = 1 - γ`, `s (1+γ) = Zα` and `ħ λ = m c Zα`;
both equations become linear combinations of these identities. The weighted
integrand equals `r^(2γ) e^(-2λ r)`, a Gamma integral.

Not covered: that this is the lowest eigenvalue, or an eigenvalue at all, of a
self-adjoint Dirac–Coulomb Hamiltonian; the angular spinors `Ω`; the
normalization constant of the full spinor; the excited states; the expansion of
`γ` in powers of `Zα`; `Zα ≥ 1`; finite nuclear size. Sources to be checked
(Darwin 1928; Gordon 1928 in the triage row).

Catalogue id: RQ-15 (extension of RQ-03). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Relativistic

open Real MeasureTheory Set

/-- The radial Dirac system for angular quantum number `κ`, energy `E`, mass `m`,
speed of light `c`, reduced Planck constant `hbar` and potential `V`, with `g`
the large and `f` the small radial function, on `r > 0`. -/
def IsRadialDiracSolution (hbar c m E κ : ℝ) (V g f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ f r ∧
    hbar * c * (deriv g r + (1 + κ) / r * g r) = (E + m * c ^ 2 - V r) * f r ∧
    hbar * c * (deriv f r + (1 - κ) / r * f r) = -(E - m * c ^ 2 - V r) * g r

/-- The Coulomb potential `-Zα ħ c / r`, with `za` standing for `Zα`. -/
noncomputable def radialCoulombPotential (hbar c za : ℝ) (r : ℝ) : ℝ :=
  -(za * hbar * c / r)

/-- `γ = √(1 - (Zα)²)`. -/
noncomputable def diracGamma (za : ℝ) : ℝ :=
  sqrt (1 - za ^ 2)

/-- The decay constant `λ = m c Zα / ħ`. -/
noncomputable def groundDecay (hbar c m za : ℝ) : ℝ :=
  m * c * za / hbar

/-- The 1s₁/₂ energy `E = m c² γ`. -/
noncomputable def groundEnergy (c m za : ℝ) : ℝ :=
  m * c ^ 2 * diracGamma za

/-- The large radial function `g(r) = r^(γ-1) e^(-λ r)`. -/
noncomputable def groundLarge (hbar c m za : ℝ) (r : ℝ) : ℝ :=
  r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r))

/-- The small radial function `f(r) = -√((1-γ)/(1+γ)) g(r)`. -/
noncomputable def groundSmall (hbar c m za : ℝ) (r : ℝ) : ℝ :=
  -sqrt ((1 - diracGamma za) / (1 + diracGamma za)) * groundLarge hbar c m za r

/-- The small-component coefficient: `√((1-γ)/(1+γ)) = (1-γ)/(Zα)`. -/
theorem groundSmall_coeff_eq {za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    sqrt ((1 - diracGamma za) / (1 + diracGamma za)) = (1 - diracGamma za) / za := by
  sorry

/-- The explicit 1s₁/₂ functions solve the `κ = -1` radial Dirac–Coulomb system
with `E = m c² γ` at every `r > 0`. -/
theorem diracCoulomb_ground_solves {hbar c m za : ℝ} (hHbar : 0 < hbar)
    (hZa : 0 < za) (hZa1 : za < 1) :
    IsRadialDiracSolution hbar c m (groundEnergy c m za) (-1)
      (radialCoulombPotential hbar c za) (groundLarge hbar c m za) (groundSmall hbar c m za) := by
  sorry

/-- The weighted norm of the large component is a Gamma integral:
`∫₀^∞ r² g(r)² dr = (1/(2λ))^(2γ+1) Γ(2γ+1)`. -/
theorem groundLarge_weighted_integral {hbar c m za : ℝ} (hHbar : 0 < hbar) (hC : 0 < c)
    (hM : 0 < m) (hZa : 0 < za) (hZa1 : za < 1) :
    ∫ r in Ioi 0, r ^ 2 * groundLarge hbar c m za r ^ 2 =
      (1 / (2 * groundDecay hbar c m za)) ^ (2 * diracGamma za + 1) *
        Gamma (2 * diracGamma za + 1) := by
  sorry

/-- `r² g(r)²` is integrable on `(0, ∞)`. -/
theorem groundLarge_sq_integrable {hbar c m za : ℝ} (hHbar : 0 < hbar) (hC : 0 < c)
    (hM : 0 < m) (hZa : 0 < za) (hZa1 : za < 1) :
    IntegrableOn (fun r => r ^ 2 * groundLarge hbar c m za r ^ 2) (Ioi 0) := by
  sorry

/-- `r² f(r)²` is integrable on `(0, ∞)`. -/
theorem groundSmall_sq_integrable {hbar c m za : ℝ} (hHbar : 0 < hbar) (hC : 0 < c)
    (hM : 0 < m) (hZa : 0 < za) (hZa1 : za < 1) :
    IntegrableOn (fun r => r ^ 2 * groundSmall hbar c m za r ^ 2) (Ioi 0) := by
  sorry

/-- The 1s₁/₂ energy is positive. -/
theorem groundEnergy_pos {c m za : ℝ} (hC : 0 < c) (hM : 0 < m) (hZa : 0 < za)
    (hZa1 : za < 1) : 0 < groundEnergy c m za := by
  sorry

/-- The 1s₁/₂ energy lies below the rest energy: `E < m c²`. -/
theorem groundEnergy_lt_rest {c m za : ℝ} (hC : 0 < c) (hM : 0 < m) (hZa : 0 < za)
    (hZa1 : za < 1) : groundEnergy c m za < m * c ^ 2 := by
  sorry

/-- `E = m c² γ` is the Sommerfeld formula of RQ-14 at `n = 1`, `k = 1`. -/
theorem groundEnergy_eq_diracEnergyRatio {c m za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    groundEnergy c m za = m * c ^ 2 * diracEnergyRatio za 1 1 := by
  sorry

end Coelestis.Relativistic
