import ChemPaperLib.Kinetics.CollisionTheory
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# SF-10 · Hertz–Knudsen impingement flux and sticking-coefficient adsorption rate (statement)

**Theory.** In an ideal gas of molecules of mass `m` at temperature `T` and number density `n`,
the velocities follow the isotropic Maxwell–Boltzmann density
`f(v) = (m / 2π k T)^{3/2} exp(-m |v|² / 2 k T)` on `ℝ³`. The number of molecules striking unit
area of a wall (normal `z`) per unit time is the flux of the velocity distribution through the
wall, `Z = n ∫_{v_z > 0} v_z f(v) d³v`. The integral factorizes into two Gaussian normalizations
and the one-dimensional half-range moment
`∫₀^∞ v_z √(m / 2π k T) e^{-m v_z² / 2 k T} dv_z = √(k T / 2π m)`, so `Z = n √(k T / 2π m)`.
With the mean speed `⟨|v|⟩ = ∫ |v| f(v) d³v = √(8 k T / π m)` this is `Z = n ⟨|v|⟩ / 4`, and with
the ideal-gas law `p = n k T` it is the Hertz–Knudsen flux `Z = p / √(2π m k T)`.
A fraction `s` (sticking coefficient) of the impinging molecules adsorbs, so the adsorption rate
per unit area is `s Z`; for non-dissociative adsorption on a single site, `s = s₀ (1 - θ)` at
coverage `θ`. For evaporation, the evaporation flux at temperature `T` balances the condensation
flux `α Z(p_sat)` of the saturated vapour (`α` the evaporation / condensation coefficient), so the
net evaporation flux into a vapour at pressure `p` is `α (p_sat - p) / √(2π m k T)`.

**Setting and assumptions.**
* Velocities are points of `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; the wall normal is
  the third coordinate `v 2`. `maxwellDensity m k T` is the Maxwell–Boltzmann density written with
  `‖v‖²`; `impingementFlux n m k T` is `n ∫_{v 2 > 0} v 2 · f(v) d³v` and `meanSpeed m k T` is
  `∫ ‖v‖ f(v) d³v`. All results assume `m, k, T > 0`.
* SF-10.3 reuses FormalChem's `meanRelativeSpeed k T m` (the first speed moment of the
  Maxwell–Boltzmann speed weight `v² e^{-m v² / 2 k T}` over its zeroth moment, with the reduced
  mass replaced by `m`) and its closed form `√(8 k T / π m)`; our three-dimensional mean speed is
  shown to equal it by integrating in spherical shells.
* SF-10.5 takes the ideal-gas law `p = n k T` as a hypothesis.
* SF-10.6: the sticking coefficient is the Langmuir form `s₀ (1 - θ)` (non-dissociative,
  single-site); the bounds need `0 ≤ s₀ ≤ 1`, `0 ≤ θ ≤ 1`, `n ≥ 0`.
* SF-10.7 takes as hypotheses the ideal-gas law for the vapour and for the saturated vapour, and
  detailed balance at saturation: the evaporation flux `J_evap` equals `α Z(n_sat)`. The
  condensation flux is `α Z(n)`.

**Not covered.** Gas-phase collisions near the surface (Knudsen layer), precursor-mediated
adsorption, dissociative or multi-site sticking (`s₀ (1 - θ)²` and similar), temperature
dependence of `s₀` and `α`, a temperature jump between surface and gas, non-ideal gases and
quantum statistics, flowing (non-isotropic) gases; the physical derivation of detailed balance
(assumed).

**Proof sketch.** The map `EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)` preserves volume, and the
density is a product of three one-dimensional Gaussians, so `integral_fintype_prod_eq_prod` turns
the normalization and the wall flux into products of `integral_gaussian` and the half-range moment
`integral_rpow_mul_exp_neg_mul_rpow`. For the mean speed, `integral_fun_norm_addHaar` writes both
`∫ f = 1` and `∫ ‖v‖ f` as the same shell constant times FormalChem's `speedMoment0` and
`speedMoment1`; their ratio is `meanRelativeSpeed`. The rest is algebra with square roots.

Catalogue id SF-10 (propositions SF-10.1 to SF-10.7).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Surface/HertzKnudsen.lean` under the same names.
-/

namespace Coelestis.Surface

open MeasureTheory Real

noncomputable section

/-- Molecular velocity space `ℝ³` (Euclidean norm, Lebesgue measure). -/
abbrev VelocitySpace := EuclideanSpace ℝ (Fin 3)

/-- Isotropic Maxwell–Boltzmann velocity density `(m / 2π k T)^{3/2} exp(-m ‖v‖² / 2 k T)`. -/
def maxwellDensity (m k T : ℝ) (v : VelocitySpace) : ℝ :=
  √(m / (2 * π * k * T)) ^ 3 * exp (-(m * ‖v‖ ^ 2) / (2 * k * T))

/-- One-dimensional Maxwell–Boltzmann density of a velocity component,
`√(m / 2π k T) exp(-m u² / 2 k T)`. -/
def maxwellDensity1 (m k T u : ℝ) : ℝ :=
  √(m / (2 * π * k * T)) * exp (-(m * u ^ 2) / (2 * k * T))

/-- Number of molecules striking unit wall area per unit time, `n ∫_{v_z > 0} v_z f(v) d³v`, for a
wall with normal along the third velocity coordinate. -/
def impingementFlux (n m k T : ℝ) : ℝ :=
  n * ∫ v in {v : VelocitySpace | 0 < v 2}, v 2 * maxwellDensity m k T v

/-- Mean molecular speed `⟨‖v‖⟩ = ∫ ‖v‖ f(v) d³v`. -/
def meanSpeed (m k T : ℝ) : ℝ := ∫ v : VelocitySpace, ‖v‖ * maxwellDensity m k T v

/-- Sticking coefficient for non-dissociative single-site (Langmuir) adsorption at coverage `θ`. -/
def langmuirSticking (s₀ θ : ℝ) : ℝ := s₀ * (1 - θ)

/-- Adsorption rate per unit area: sticking coefficient times impingement flux. -/
def adsorptionRate (s Z : ℝ) : ℝ := s * Z

/-- **Normalization of the Maxwell–Boltzmann density** (SF-10.1): `∫ f(v) d³v = 1`. -/
theorem integral_maxwellDensity {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    ∫ v, maxwellDensity m k T v = 1 := by
  sorry

/-- **Wall impingement flux from the Maxwell–Boltzmann distribution** (SF-10.2):
`n ∫_{v_z > 0} v_z f(v) d³v = n √(k T / 2π m)`. -/
theorem impingementFlux_eq {n m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    impingementFlux n m k T = n * √(k * T / (2 * π * m)) := by
  sorry

/-- **Maxwell–Boltzmann mean speed** (SF-10.3): `∫ ‖v‖ f(v) d³v = √(8 k T / π m)`. -/
theorem meanSpeed_eq {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    meanSpeed m k T = √(8 * k * T / (π * m)) := by
  sorry

/-- **Impingement flux is a quarter of density times mean speed** (SF-10.4): `Z = n ⟨‖v‖⟩ / 4`. -/
theorem impingementFlux_eq_quarter_meanSpeed {n m k T : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) :
    impingementFlux n m k T = n * meanSpeed m k T / 4 := by
  sorry

/-- **Hertz–Knudsen impingement flux** (SF-10.5): with the ideal-gas law `p = n k T`,
`Z = p / √(2π m k T)`. -/
theorem impingementFlux_eq_pressure {n m k T p : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T)
    (hIdeal : p = n * k * T) :
    impingementFlux n m k T = p / √(2 * π * m * k * T) := by
  sorry

/-- **Adsorption rate with a Langmuir sticking coefficient** (SF-10.6): for non-dissociative
single-site adsorption the rate is `s₀ (1 - θ) p / √(2π m k T)`, and for `0 ≤ s₀ ≤ 1`, `0 ≤ θ ≤ 1`
it lies between `0` and the impingement flux. -/
theorem adsorptionRate_langmuir {n m k T p s₀ θ : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T)
    (hIdeal : p = n * k * T) (hn : 0 ≤ n) (hs₀ : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    adsorptionRate (langmuirSticking s₀ θ) (impingementFlux n m k T) =
        s₀ * (1 - θ) * p / √(2 * π * m * k * T) ∧
      0 ≤ adsorptionRate (langmuirSticking s₀ θ) (impingementFlux n m k T) ∧
      adsorptionRate (langmuirSticking s₀ θ) (impingementFlux n m k T) ≤ impingementFlux n m k T := by
  sorry

/-- **Net Hertz–Knudsen evaporation flux** (SF-10.7): if the evaporation flux balances the
condensation flux `α Z(n_sat)` of the saturated vapour (detailed balance) and both vapours are
ideal gases, the net flux `J_evap - α Z(n)` is `α (p_sat - p) / √(2π m k T)`. -/
theorem hertzKnudsen_netFlux {n nSat m k T p pSat α Jevap : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) (hIdeal : p = n * k * T) (hIdealSat : pSat = nSat * k * T)
    (hBalance : Jevap = α * impingementFlux nSat m k T) :
    Jevap - α * impingementFlux n m k T = α * (pSat - p) / √(2 * π * m * k * T) := by
  sorry

end

end Coelestis.Surface
