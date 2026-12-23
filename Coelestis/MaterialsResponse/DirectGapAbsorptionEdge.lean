import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MR-35 · Direct-gap absorption edge: `α(ω) ∝ √(ħω − E_g)` from the joint density of states

**Theory.** In a direct-gap semiconductor with a parabolic conduction band
`E_c(k) = E_g + ħ²|k|²/(2m_e)` and a parabolic valence band `E_v(k) = −ħ²|k|²/(2m_h)` (both
extrema at `k = 0`), a photon of energy `ħω` drives vertical (`k`-conserving) transitions of
energy `E_c(k) − E_v(k) = E_g + ħ²|k|²/(2μ)`, `1/μ = 1/m_e + 1/m_h`. By Fermi's golden rule with a
`k`-independent matrix element the absorption coefficient is a prefactor times the joint density
of states `J(ħω)`, the number of transitions per unit crystal volume per unit transition energy:

  `J(E) = d/dE [ 2/(2π)³ · vol{k : E_c(k) − E_v(k) ≤ E} ]
        = (2μ/ħ²)^{3/2} √(E − E_g) / (2π²)`  (`J(E) = 0` for `E ≤ E_g`).

Hence `α(ω) = K(ω) (2μ/ħ²)^{3/2} √(ħω − E_g)/(2π²)` above the gap and `α(ω) = 0` below it; for a
constant prefactor `K` this is the textbook law `α ∝ √(ħω − E_g)`.

**Setting.** `k`-space is `EuclideanSpace ℝ (Fin 3)` with Mathlib's Lebesgue measure. The counting
function `jointStateCount` is the continuum (thermodynamic-limit) count of `k`-states per unit volume
with spin degeneracy 2 (spin-conserving transitions), as in BS-02. The Dirac delta of the golden
rule is represented by the derivative of this counting function (hypothesis `hGolden`).

**Assumptions (explicit hypotheses).**
* `0 < m_e`, `0 < m_h` (hypotheses `hme`, `hmh`): both bands are parabolic with positive effective
  masses (conduction band curving up, valence band curving down); `0 < ħ` (`hhbar`).
* Golden rule with constant matrix element (`hGolden`): `α(ω) = K(ω) · dN_J/dE |_{E = ħω}`.
  `K` collects `|M|²` and the optical prefactor (refractive index, `1/ω` or `ω` factors depending
  on the coupling convention); it may depend on `ω` but not on `k`. The textbook proportionality
  `α ∝ √(ħω − E_g)` is the case of constant `K`.
* `E_g` is any real number; for a semiconductor `E_g > 0`, but the algebra does not use it.

**Version.** Allowed direct transitions in three dimensions between two isotropic parabolic bands,
one-electron picture, zero temperature occupation (valence band full, conduction band empty).

**Not covered.** The golden-rule derivation itself and the Dirac delta; the `k · p` origin of the
matrix element; forbidden direct transitions (`α ∝ (ħω − E_g)^{3/2}`); indirect (phonon-assisted)
transitions (`α ∝ (ħω − E_g ± ħΩ)²`); excitonic (Elliott–Sommerfeld) enhancement; nonparabolicity,
anisotropic or degenerate valence bands (heavy/light holes add their contributions); Urbach tails;
band filling (Burstein–Moss) and finite temperature; Tauc plots for amorphous materials; lower
dimensions (step-like 2D and `1/√` 1D joint densities).

**Proof sketch.** Above the gap the counted set is the closed ball of radius
`√(2μ(E − E_g)/ħ²)`, whose volume `4πr³/3` (Mathlib) gives `N_J = r³/(3π²)`. Below the gap it is
empty. Mathlib's real power of a negative base to the exponent `3/2` is `0` (its cosine factor
vanishes), so `N_J(E) = (2μ(E − E_g)/ħ²)^{3/2}/(3π²)` holds for all `E`; the chain rule for
`x ↦ x^{3/2}` gives the joint density of states, and the headline follows by unfolding `hGolden`.

Statement file: `CoelestisStatements/MaterialsResponse/DirectGapAbsorptionEdge.lean`.
Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.MaterialsResponse

open Real MeasureTheory

/-- Parabolic conduction band with its minimum `E_g` at `k = 0`: `E_c(k) = E_g + ħ²|k|²/(2m_e)`. -/
def conductionBandEnergy (Eg me hbar : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Eg + hbar ^ 2 * ‖k‖ ^ 2 / (2 * me)

/-- Parabolic valence band with its maximum `0` at `k = 0`: `E_v(k) = −ħ²|k|²/(2m_h)`. -/
def valenceBandEnergy (mh hbar : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(hbar ^ 2 * ‖k‖ ^ 2 / (2 * mh))

/-- Reduced electron–hole mass `μ = m_e m_h/(m_e + m_h)`. -/
def bandReducedMass (me mh : ℝ) : ℝ := me * mh / (me + mh)

/-- Number of vertical transitions per unit crystal volume with transition energy at most `E`:
two spin states times `1/(2π)³` states per unit `k`-volume times the volume of
`{k : E_c(k) − E_v(k) ≤ E}`. -/
def jointStateCount (Eg me mh hbar E : ℝ) : ℝ :=
  2 / (2 * π) ^ 3 *
    (volume {k : EuclideanSpace ℝ (Fin 3) |
      conductionBandEnergy Eg me hbar k - valenceBandEnergy mh hbar k ≤ E}).toReal

/-- Closed form of the joint density of states, `(2μ/ħ²)^{3/2} √(E − E_g)/(2π²)`; Mathlib's
`√` of a negative number is `0`, so this vanishes below the gap. -/
def jointDensityOfStates (Eg me mh hbar E : ℝ) : ℝ :=
  (2 * bandReducedMass me mh / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2) * Real.sqrt (E - Eg)

private lemma reducedMass_pos {me mh : ℝ} (hme : 0 < me) (hmh : 0 < mh) :
    0 < bandReducedMass me mh := by
  unfold bandReducedMass
  positivity

/-- Real powers `x^(1/2)` and `x^(3/2)` of a negative base vanish in Mathlib. -/
private lemma rpow_half_of_neg {x : ℝ} (hx : x < 0) : x ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hx, show (1 / 2 : ℝ) * π = π / 2 by ring, Real.cos_pi_div_two,
    mul_zero]

private lemma rpow_three_halves_of_neg {x : ℝ} (hx : x < 0) : x ^ (3 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hx, show (3 / 2 : ℝ) * π = π / 2 + π by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero, mul_zero]

private lemma sqrt_cube {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = (1 / 2) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul hx, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]

/-- **Vertical transition energy.** `E_c(k) − E_v(k) = E_g + ħ²|k|²/(2μ)`. -/
theorem conduction_sub_valence {Eg me mh hbar : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (k : EuclideanSpace ℝ (Fin 3)) :
    conductionBandEnergy Eg me hbar k - valenceBandEnergy mh hbar k =
      Eg + hbar ^ 2 * ‖k‖ ^ 2 / (2 * bandReducedMass me mh) := by
  have hmu := reducedMass_pos hme hmh
  unfold conductionBandEnergy valenceBandEnergy bandReducedMass
  field_simp
  ring

/-- **No transitions below the gap.** -/
theorem jointStateCount_of_lt {Eg me mh hbar E : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hBelow : E < Eg) :
    jointStateCount Eg me mh hbar E = 0 := by
  have hEmpty : {k : EuclideanSpace ℝ (Fin 3) |
      conductionBandEnergy Eg me hbar k - valenceBandEnergy mh hbar k ≤ E} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      conductionBandEnergy, valenceBandEnergy]
    have h1 : 0 ≤ hbar ^ 2 * ‖k‖ ^ 2 / (2 * me) := by positivity
    have h2 : 0 ≤ hbar ^ 2 * ‖k‖ ^ 2 / (2 * mh) := by positivity
    linarith
  rw [jointStateCount, hEmpty]
  simp

/-- **Joint state count above the gap.** `N_J(E) = (2μ(E − E_g)/ħ²)^{3/2}/(3π²)` for `E ≥ E_g`. -/
theorem jointStateCount_of_le {Eg me mh hbar E : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hhbar : 0 < hbar) (hAbove : Eg ≤ E) :
    jointStateCount Eg me mh hbar E =
      (2 * bandReducedMass me mh * (E - Eg) / hbar ^ 2) ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
  have hmu := reducedMass_pos hme hmh
  set x := 2 * bandReducedMass me mh * (E - Eg) / hbar ^ 2 with hx
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : 0 ≤ E - Eg := by linarith
    positivity
  have hBall : {k : EuclideanSpace ℝ (Fin 3) |
      conductionBandEnergy Eg me hbar k - valenceBandEnergy mh hbar k ≤ E} =
      Metric.closedBall 0 (Real.sqrt x) := by
    ext k
    rw [Set.mem_ofPred_eq, conduction_sub_valence hme hmh, mem_closedBall_zero_iff,
      Real.le_sqrt (norm_nonneg _) hx0, hx, le_div_iff₀ (by positivity)]
    have hmu2 : 0 < 2 * bandReducedMass me mh := by positivity
    rw [← sub_nonneg, show E - (Eg + hbar ^ 2 * ‖k‖ ^ 2 / (2 * bandReducedMass me mh)) =
      (2 * bandReducedMass me mh * (E - Eg) - ‖k‖ ^ 2 * hbar ^ 2) / (2 * bandReducedMass me mh) by
        field_simp; ring, div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · linarith
      · linarith
    · intro h
      exact Or.inl ⟨by linarith, hmu2.le⟩
  rw [jointStateCount, hBall, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (by positivity), sqrt_cube hx0]
  field_simp
  ring

/-- **Joint density of states.** At every energy, including the band edge `E = E_g`, the joint
state count is differentiable with derivative `(2μ/ħ²)^{3/2} √(E − E_g)/(2π²)` (zero for
`E ≤ E_g`). -/
theorem hasDerivAt_jointStateCount {Eg me mh hbar : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hhbar : 0 < hbar) (E : ℝ) :
    HasDerivAt (jointStateCount Eg me mh hbar) (jointDensityOfStates Eg me mh hbar E) E := by
  have hmu := reducedMass_pos hme hmh
  set a := 2 * bandReducedMass me mh / hbar ^ 2 with ha
  have hapos : 0 < a := by positivity
  have hall : jointStateCount Eg me mh hbar =
      fun E => (a * (E - Eg)) ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
    funext E
    rcases lt_or_ge E Eg with hlt | hle
    · rw [jointStateCount_of_lt hme hmh hlt, rpow_three_halves_of_neg]
      · simp
      · exact mul_neg_of_pos_of_neg hapos (by linarith)
    · rw [jointStateCount_of_le hme hmh hhbar hle, ha]
      congr 2
      ring
  rw [hall]
  have hu : HasDerivAt (fun E => a * (E - Eg)) a E := by
    simpa using ((hasDerivAt_id E).sub_const Eg).const_mul a
  have hd := (hu.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))).div_const (3 * π ^ 2)
  convert hd using 1
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, jointDensityOfStates, ← ha]
  rcases lt_or_ge E Eg with hlt | hle
  · rw [rpow_half_of_neg (mul_neg_of_pos_of_neg hapos (by linarith)),
      Real.sqrt_eq_zero'.2 (by linarith)]
    ring
  · have hxe : 0 ≤ E - Eg := by linarith
    rw [Real.mul_rpow hapos.le hxe, ← Real.sqrt_eq_rpow (E - Eg), ← Real.sqrt_eq_rpow a,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hapos, Real.rpow_one,
      ← Real.sqrt_eq_rpow a]
    field_simp
    ring

/-- **Headline: direct-gap absorption edge.** If the absorption coefficient is the golden-rule
prefactor `K(ω)` times the joint density of states at `ħω`, then `α` vanishes for `ħω ≤ E_g`,
equals `K(ω) (2μ/ħ²)^{3/2} √(ħω − E_g)/(2π²)` at every frequency, and is positive above the
gap wherever `K(ω) > 0`. -/
theorem direct_gap_absorption_edge {Eg me mh hbar : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hhbar : 0 < hbar) (K α : ℝ → ℝ)
    (hGolden : ∀ ω, α ω = K ω * deriv (jointStateCount Eg me mh hbar) (hbar * ω)) :
    (∀ ω, hbar * ω ≤ Eg → α ω = 0) ∧
      (∀ ω, α ω = K ω * ((2 * bandReducedMass me mh / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2)) *
        Real.sqrt (hbar * ω - Eg)) ∧
      ∀ ω, Eg < hbar * ω → 0 < K ω → 0 < α ω := by
  have hmu := reducedMass_pos hme hmh
  have hderiv : ∀ ω, deriv (jointStateCount Eg me mh hbar) (hbar * ω) =
      jointDensityOfStates Eg me mh hbar (hbar * ω) :=
    fun ω => (hasDerivAt_jointStateCount hme hmh hhbar (hbar * ω)).deriv
  have hform : ∀ ω, α ω = K ω * ((2 * bandReducedMass me mh / hbar ^ 2) ^ (3 / 2 : ℝ) /
      (2 * π ^ 2)) * Real.sqrt (hbar * ω - Eg) := by
    intro ω
    rw [hGolden, hderiv, jointDensityOfStates]
    ring
  refine ⟨fun ω hω => ?_, hform, fun ω hω hK => ?_⟩
  · rw [hform, Real.sqrt_eq_zero'.2 (by linarith), mul_zero]
  · rw [hform]
    have hpre : 0 < (2 * bandReducedMass me mh / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2) := by
      have : 0 < 2 * bandReducedMass me mh / hbar ^ 2 := by positivity
      positivity
    have hs : 0 < Real.sqrt (hbar * ω - Eg) := Real.sqrt_pos.2 (by linarith)
    positivity

end Coelestis.MaterialsResponse
