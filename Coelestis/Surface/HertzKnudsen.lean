import ChemPaperLib.Kinetics.CollisionTheory
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# SF-10 · Hertz–Knudsen impingement flux and sticking-coefficient adsorption rate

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

private lemma maxwellDensity_toLp (m k T : ℝ) (x : Fin 3 → ℝ) :
    maxwellDensity m k T (WithLp.toLp 2 x) = ∏ i, maxwellDensity1 m k T (x i) := by
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : VelocitySpace)
  simp only [maxwellDensity, maxwellDensity1, h, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [show -(m * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / (2 * k * T) =
      -(m * x 0 ^ 2) / (2 * k * T) + -(m * x 1 ^ 2) / (2 * k * T) +
        -(m * x 2 ^ 2) / (2 * k * T) by ring, exp_add, exp_add]
  ring

private lemma integral_maxwellDensity1 {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    ∫ u, maxwellDensity1 m k T u = 1 := by
  have he (u : ℝ) : -(m * u ^ 2) / (2 * k * T) = -(m / (2 * k * T)) * u ^ 2 := by ring
  simp only [maxwellDensity1, he, integral_const_mul, integral_gaussian]
  rw [← sqrt_mul (by positivity),
    show m / (2 * π * k * T) * (π / (m / (2 * k * T))) = 1 by field_simp]
  simp

/-- The one-dimensional half-range moment
`∫₀^∞ u √(m / 2π k T) e^{-m u² / 2 k T} du = √(k T / 2π m)`. -/
private lemma integral_Ioi_mul_maxwellDensity1 {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    ∫ u in Set.Ioi (0 : ℝ), u * maxwellDensity1 m k T u = √(k * T / (2 * π * m)) := by
  have hb : 0 < m / (2 * k * T) := by positivity
  have he (u : ℝ) : u * maxwellDensity1 m k T u =
      √(m / (2 * π * k * T)) * (u ^ (1 : ℝ) * exp (-(m / (2 * k * T)) * u ^ (2 : ℝ))) := by
    simp only [maxwellDensity1, rpow_one, rpow_two]
    ring_nf
  simp only [he, integral_const_mul]
  rw [integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) hb]
  norm_num
  rw [rpow_neg_one, show (m / (2 * k * T))⁻¹ * (1 / 2) = √((k * T / m) ^ 2) by
      rw [sqrt_sq (by positivity)]; field_simp, ← sqrt_mul (by positivity)]
  congr 1
  field_simp

private lemma integral_velocitySpace (f : VelocitySpace → ℝ) :
    ∫ v : VelocitySpace, f v = ∫ x : Fin 3 → ℝ, f (WithLp.toLp 2 x) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.integral_comp' f).symm

/-- **Normalization of the Maxwell–Boltzmann density** (SF-10.1): `∫ f(v) d³v = 1`. -/
theorem integral_maxwellDensity {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    ∫ v, maxwellDensity m k T v = 1 := by
  rw [integral_velocitySpace]
  simp only [maxwellDensity_toLp]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ => maxwellDensity1 m k T)]
  simp [integral_maxwellDensity1 hm hk hT]

/-- **Wall impingement flux from the Maxwell–Boltzmann distribution** (SF-10.2):
`n ∫_{v_z > 0} v_z f(v) d³v = n √(k T / 2π m)`. -/
theorem impingementFlux_eq {n m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    impingementFlux n m k T = n * √(k * T / (2 * π * m)) := by
  have hs : MeasurableSet {v : VelocitySpace | 0 < v 2} :=
    measurableSet_lt measurable_const ((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable)
  let F : Fin 3 → ℝ → ℝ := fun i =>
    if i = 2 then (Set.Ioi 0).indicator (fun u => u * maxwellDensity1 m k T u)
    else maxwellDensity1 m k T
  have hpt (x : Fin 3 → ℝ) :
      {v : VelocitySpace | 0 < v 2}.indicator (fun v => v 2 * maxwellDensity m k T v)
        (WithLp.toLp 2 x) = ∏ i, F i (x i) := by
    by_cases hx : 0 < x 2
    · simp [Fin.prod_univ_three, F, maxwellDensity_toLp, hx]
      exact (by intro a b c y; ring : ∀ a b c y : ℝ, y * (a * b * c) = a * b * (y * c)) _ _ _ _
    · simp [Fin.prod_univ_three, F, hx]
  rw [impingementFlux, ← integral_indicator hs, integral_velocitySpace]
  simp only [hpt]
  rw [volume_pi, integral_fintype_prod_eq_prod F]
  simp only [Fin.prod_univ_three, F]
  simp [integral_maxwellDensity1 hm hk hT, integral_indicator measurableSet_Ioi,
    integral_Ioi_mul_maxwellDensity1 hm hk hT]

open ChemPaperLib.Kinetics.CollisionTheory in
/-- The three-dimensional mean speed is FormalChem's Maxwell–Boltzmann mean speed (ratio of speed
moments) with mass `m`. -/
private lemma meanSpeed_eq_meanRelativeSpeed {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    meanSpeed m k T = meanRelativeSpeed k T m := by
  set C := √(m / (2 * π * k * T)) ^ 3
  have hrad := integral_fun_norm_addHaar (volume : Measure VelocitySpace)
    (fun r => C * exp (-(m * r ^ 2) / (2 * k * T)))
  have hrad1 := integral_fun_norm_addHaar (volume : Measure VelocitySpace)
    (fun r => r * (C * exp (-(m * r ^ 2) / (2 * k * T))))
  have hdim : Module.finrank ℝ VelocitySpace = 3 := by simp
  simp only [hdim, smul_eq_mul] at hrad hrad1
  have h0 : (∫ v, maxwellDensity m k T v) =
      3 * ((volume : Measure VelocitySpace).real (Metric.ball 0 1) * C) * speedMoment0 k T m := by
    rw [show (fun v => maxwellDensity m k T v) =
      fun v => C * exp (-(m * ‖v‖ ^ 2) / (2 * k * T)) from rfl, hrad, speedMoment0]
    unfold relativeSpeedWeight
    rw [show (fun y : ℝ => y ^ (3 - 1) * (C * exp (-(m * y ^ 2) / (2 * k * T)))) =
      fun y => C * (y ^ 2 * exp (-(m * y ^ 2) / (2 * k * T))) by funext y; ring_nf,
      integral_const_mul]
    ring
  have h1 : meanSpeed m k T =
      3 * ((volume : Measure VelocitySpace).real (Metric.ball 0 1) * C) * speedMoment1 k T m := by
    rw [meanSpeed, show (fun v => ‖v‖ * maxwellDensity m k T v) =
      fun v => ‖v‖ * (C * exp (-(m * ‖v‖ ^ 2) / (2 * k * T))) from rfl, hrad1, speedMoment1]
    unfold relativeSpeedWeight
    rw [show (fun y : ℝ => y ^ (3 - 1) * (y * (C * exp (-(m * y ^ 2) / (2 * k * T))))) =
      fun y => C * (y * (y ^ 2 * exp (-(m * y ^ 2) / (2 * k * T)))) by funext y; ring_nf,
      integral_const_mul]
    ring
  rw [integral_maxwellDensity hm hk hT] at h0
  have hne : speedMoment0 k T m ≠ 0 := by
    intro h
    rw [h, mul_zero] at h0
    exact one_ne_zero h0
  rw [meanRelativeSpeed, h1, eq_div_iff hne]
  linear_combination (-speedMoment1 k T m) * h0

/-- **Maxwell–Boltzmann mean speed** (SF-10.3): `∫ ‖v‖ f(v) d³v = √(8 k T / π m)`. -/
theorem meanSpeed_eq {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    meanSpeed m k T = √(8 * k * T / (π * m)) := by
  rw [meanSpeed_eq_meanRelativeSpeed hm hk hT,
    ChemPaperLib.Kinetics.CollisionTheory.meanRelativeSpeed_eq_closedForm hk hT hm]

/-- **Impingement flux is a quarter of density times mean speed** (SF-10.4): `Z = n ⟨‖v‖⟩ / 4`. -/
theorem impingementFlux_eq_quarter_meanSpeed {n m k T : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) :
    impingementFlux n m k T = n * meanSpeed m k T / 4 := by
  rw [impingementFlux_eq hm hk hT, meanSpeed_eq hm hk hT,
    show 8 * k * T / (π * m) = 4 ^ 2 * (k * T / (2 * π * m)) by field_simp; ring,
    sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  ring

/-- **Hertz–Knudsen impingement flux** (SF-10.5): with the ideal-gas law `p = n k T`,
`Z = p / √(2π m k T)`. -/
theorem impingementFlux_eq_pressure {n m k T p : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T)
    (hIdeal : p = n * k * T) :
    impingementFlux n m k T = p / √(2 * π * m * k * T) := by
  have hs : 0 < √(2 * π * m * k * T) := sqrt_pos.2 (by positivity)
  rw [impingementFlux_eq hm hk hT, hIdeal, eq_div_iff hs.ne', mul_assoc, ← sqrt_mul (by positivity),
    show k * T / (2 * π * m) * (2 * π * m * k * T) = (k * T) ^ 2 by field_simp,
    sqrt_sq (by positivity)]
  ring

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
  have hZ : 0 ≤ impingementFlux n m k T := by
    rw [impingementFlux_eq hm hk hT]
    positivity
  have hs : 0 ≤ langmuirSticking s₀ θ := mul_nonneg hs₀ (by linarith)
  have hs1 : langmuirSticking s₀ θ ≤ 1 := by
    unfold langmuirSticking
    nlinarith
  refine ⟨?_, mul_nonneg hs hZ, ?_⟩
  · rw [adsorptionRate, langmuirSticking, impingementFlux_eq_pressure hm hk hT hIdeal]
    ring
  · unfold adsorptionRate
    nlinarith

/-- **Net Hertz–Knudsen evaporation flux** (SF-10.7): if the evaporation flux balances the
condensation flux `α Z(n_sat)` of the saturated vapour (detailed balance) and both vapours are
ideal gases, the net flux `J_evap - α Z(n)` is `α (p_sat - p) / √(2π m k T)`. -/
theorem hertzKnudsen_netFlux {n nSat m k T p pSat α Jevap : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) (hIdeal : p = n * k * T) (hIdealSat : pSat = nSat * k * T)
    (hBalance : Jevap = α * impingementFlux nSat m k T) :
    Jevap - α * impingementFlux n m k T = α * (pSat - p) / √(2 * π * m * k * T) := by
  rw [hBalance, impingementFlux_eq_pressure hm hk hT hIdealSat,
    impingementFlux_eq_pressure hm hk hT hIdeal]
  ring

end

end Coelestis.Surface
