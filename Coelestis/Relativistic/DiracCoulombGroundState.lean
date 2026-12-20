import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Coelestis.Relativistic.DiracAngularOrdering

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

private lemma za_sq_eq {za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    za ^ 2 = 1 - diracGamma za ^ 2 := by
  unfold diracGamma
  rw [sq_sqrt (by nlinarith)]
  ring

private lemma diracGamma_pos {za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    0 < diracGamma za :=
  sqrt_pos.mpr (by nlinarith)

private lemma diracGamma_lt_one {za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    diracGamma za < 1 := by
  have hza2 := za_sq_eq hZa hZa1
  have hγ := diracGamma_pos hZa hZa1
  nlinarith [pow_pos hZa 2]

/-- The small-component coefficient: `√((1-γ)/(1+γ)) = (1-γ)/(Zα)`. -/
theorem groundSmall_coeff_eq {za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    sqrt ((1 - diracGamma za) / (1 + diracGamma za)) = (1 - diracGamma za) / za := by
  have hza2 := za_sq_eq hZa hZa1
  have hγ := diracGamma_pos hZa hZa1
  have hγ1 := diracGamma_lt_one hZa hZa1
  have h : (1 - diracGamma za) / (1 + diracGamma za) = ((1 - diracGamma za) / za) ^ 2 := by
    rw [div_pow, div_eq_div_iff (ne_of_gt (by linarith)) (pow_pos hZa 2).ne']
    linear_combination (1 - diracGamma za) * hza2
  rw [h, sqrt_sq (div_nonneg (by linarith) hZa.le)]

/-- Derivative of the large radial function at `r > 0`. -/
private lemma groundLarge_hasDerivAt (hbar c m za : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (groundLarge hbar c m za)
      (((diracGamma za - 1) * r⁻¹ - groundDecay hbar c m za) *
        (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)))) r := by
  have hPow : HasDerivAt (fun x : ℝ => x ^ (diracGamma za - 1))
      ((diracGamma za - 1) * r ^ (diracGamma za - 1 - 1)) r :=
    hasDerivAt_rpow_const (Or.inl hr.ne')
  have hExp : HasDerivAt (fun x : ℝ => exp (-(groundDecay hbar c m za * x)))
      (exp (-(groundDecay hbar c m za * r)) * -(groundDecay hbar c m za * 1)) r :=
    ((hasDerivAt_id r).const_mul (groundDecay hbar c m za)).neg.exp
  have hMul : HasDerivAt (fun x : ℝ =>
      x ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * x)))
      ((diracGamma za - 1) * r ^ (diracGamma za - 1 - 1) *
          exp (-(groundDecay hbar c m za * r)) +
        r ^ (diracGamma za - 1) *
          (exp (-(groundDecay hbar c m za * r)) * -(groundDecay hbar c m za * 1))) r :=
    hPow.mul hExp
  refine hMul.congr_deriv ?_
  rw [rpow_sub_one hr.ne' (diracGamma za - 1)]
  ring

/-- The explicit 1s₁/₂ functions solve the `κ = -1` radial Dirac–Coulomb system
with `E = m c² γ` at every `r > 0`. -/
theorem diracCoulomb_ground_solves {hbar c m za : ℝ} (hHbar : 0 < hbar)
    (hZa : 0 < za) (hZa1 : za < 1) :
    IsRadialDiracSolution hbar c m (groundEnergy c m za) (-1)
      (radialCoulombPotential hbar c za) (groundLarge hbar c m za) (groundSmall hbar c m za) := by
  have hza2 := za_sq_eq hZa hZa1
  have hγ := diracGamma_pos hZa hZa1
  have hsval := groundSmall_coeff_eq hZa hZa1
  have hs1 : sqrt ((1 - diracGamma za) / (1 + diracGamma za)) * za = 1 - diracGamma za := by
    rw [hsval, div_mul_cancel₀ _ hZa.ne']
  have hs2 : sqrt ((1 - diracGamma za) / (1 + diracGamma za)) * (1 + diracGamma za) = za := by
    rw [hsval, div_mul_eq_mul_div, div_eq_iff hZa.ne']
    linear_combination -hza2
  have hDecay : hbar * groundDecay hbar c m za = m * c * za := by
    unfold groundDecay
    exact mul_div_cancel₀ _ hHbar.ne'
  intro r hr
  have hG := groundLarge_hasDerivAt hbar c m za hr
  have hF : HasDerivAt (groundSmall hbar c m za)
      (-sqrt ((1 - diracGamma za) / (1 + diracGamma za)) *
        (((diracGamma za - 1) * r⁻¹ - groundDecay hbar c m za) *
          (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r))))) r :=
    hG.const_mul _
  refine ⟨hG.differentiableAt, hF.differentiableAt, ?_, ?_⟩
  · rw [hG.deriv]
    simp only [groundSmall, groundLarge, groundEnergy, radialCoulombPotential]
    linear_combination
      (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)) * hbar * c * r⁻¹) * hs1 -
      (c * (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)))) * hDecay +
      (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)) * m * c ^ 2) * hs2
  · rw [hF.deriv]
    simp only [groundSmall, groundLarge, groundEnergy, radialCoulombPotential]
    linear_combination
      (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)) * m * c ^ 2) * hs1 +
      (c * sqrt ((1 - diracGamma za) / (1 + diracGamma za)) *
        (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)))) * hDecay -
      (r ^ (diracGamma za - 1) * exp (-(groundDecay hbar c m za * r)) * hbar * c * r⁻¹) * hs2

/-- The weighted norm of the large component is a Gamma integral:
`∫₀^∞ r² g(r)² dr = (1/(2λ))^(2γ+1) Γ(2γ+1)`. -/
theorem groundLarge_weighted_integral {hbar c m za : ℝ} (hHbar : 0 < hbar) (hC : 0 < c)
    (hM : 0 < m) (hZa : 0 < za) (hZa1 : za < 1) :
    ∫ r in Ioi 0, r ^ 2 * groundLarge hbar c m za r ^ 2 =
      (1 / (2 * groundDecay hbar c m za)) ^ (2 * diracGamma za + 1) *
        Gamma (2 * diracGamma za + 1) := by
  have hγ := diracGamma_pos hZa hZa1
  have hDecay : 0 < groundDecay hbar c m za := by
    unfold groundDecay
    positivity
  rw [← integral_rpow_mul_exp_neg_mul_Ioi (a := 2 * diracGamma za + 1)
    (r := 2 * groundDecay hbar c m za) (by linarith) (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have htPos : 0 < t := ht
  have hPowT : t ^ (2 * diracGamma za + 1 - 1) =
      t ^ (diracGamma za - 1) * t ^ (diracGamma za - 1) * t ^ (2 : ℝ) := by
    rw [← rpow_add htPos, ← rpow_add htPos]
    congr 1
    ring
  have hExpT : exp (-(2 * groundDecay hbar c m za * t)) =
      exp (-(groundDecay hbar c m za * t)) * exp (-(groundDecay hbar c m za * t)) := by
    rw [← exp_add]
    congr 1
    ring
  simp only [groundLarge]
  rw [hPowT, hExpT, rpow_two]
  ring

/-- `r² g(r)²` is integrable on `(0, ∞)`. -/
theorem groundLarge_sq_integrable {hbar c m za : ℝ} (hHbar : 0 < hbar) (hC : 0 < c)
    (hM : 0 < m) (hZa : 0 < za) (hZa1 : za < 1) :
    IntegrableOn (fun r => r ^ 2 * groundLarge hbar c m za r ^ 2) (Ioi 0) := by
  have hγ := diracGamma_pos hZa hZa1
  have hDecay : 0 < groundDecay hbar c m za := by
    unfold groundDecay
    positivity
  refine Integrable.of_integral_ne_zero ?_
  rw [groundLarge_weighted_integral hHbar hC hM hZa hZa1]
  exact (mul_pos (rpow_pos_of_pos (one_div_pos.mpr (by linarith)) _)
    (Gamma_pos_of_pos (by linarith))).ne'

/-- `r² f(r)²` is integrable on `(0, ∞)`. -/
theorem groundSmall_sq_integrable {hbar c m za : ℝ} (hHbar : 0 < hbar) (hC : 0 < c)
    (hM : 0 < m) (hZa : 0 < za) (hZa1 : za < 1) :
    IntegrableOn (fun r => r ^ 2 * groundSmall hbar c m za r ^ 2) (Ioi 0) := by
  have hEq : (fun r => r ^ 2 * groundSmall hbar c m za r ^ 2) = fun r =>
      sqrt ((1 - diracGamma za) / (1 + diracGamma za)) ^ 2 *
        (r ^ 2 * groundLarge hbar c m za r ^ 2) := by
    funext r
    simp only [groundSmall]
    ring
  rw [hEq]
  exact Integrable.const_mul (groundLarge_sq_integrable hHbar hC hM hZa hZa1) _

/-- The 1s₁/₂ energy is positive. -/
theorem groundEnergy_pos {c m za : ℝ} (hC : 0 < c) (hM : 0 < m) (hZa : 0 < za)
    (hZa1 : za < 1) : 0 < groundEnergy c m za := by
  unfold groundEnergy
  exact mul_pos (mul_pos hM (pow_pos hC 2)) (diracGamma_pos hZa hZa1)

/-- The 1s₁/₂ energy lies below the rest energy: `E < m c²`. -/
theorem groundEnergy_lt_rest {c m za : ℝ} (hC : 0 < c) (hM : 0 < m) (hZa : 0 < za)
    (hZa1 : za < 1) : groundEnergy c m za < m * c ^ 2 := by
  unfold groundEnergy
  exact mul_lt_of_lt_one_right (mul_pos hM (pow_pos hC 2)) (diracGamma_lt_one hZa hZa1)

/-- `E = m c² γ` is the Sommerfeld formula of RQ-14 at `n = 1`, `k = 1`. -/
theorem groundEnergy_eq_diracEnergyRatio {c m za : ℝ} (hZa : 0 < za) (hZa1 : za < 1) :
    groundEnergy c m za = m * c ^ 2 * diracEnergyRatio za 1 1 := by
  have h1 : 0 < 1 - za ^ 2 := by nlinarith
  have hq2 : sqrt (1 - za ^ 2) ^ 2 = 1 - za ^ 2 := sq_sqrt h1.le
  have hne : sqrt (1 / (1 - za ^ 2)) ≠ 0 := (sqrt_pos.mpr (one_div_pos.mpr h1)).ne'
  unfold groundEnergy diracEnergyRatio diracGamma
  congr 1
  rw [one_pow, sub_self, zero_add, div_pow, hq2, one_add_div h1.ne',
    show (1 : ℝ) - za ^ 2 + za ^ 2 = 1 by ring, eq_div_iff hne, ← sqrt_mul h1.le,
    mul_one_div_cancel h1.ne', sqrt_one]

end Coelestis.Relativistic
