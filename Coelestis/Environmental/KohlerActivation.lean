import Stoodfast.Physics.Thermodynamics.PhaseEquilibrium
import ChemPaperLib.Thermodynamics.IdealSolutionMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# EG-09 · Köhler theory of cloud-droplet activation (proof)

Proofs of the statements in `CoelestisStatements/Environmental/KohlerActivation.lean`, under the
same names.

Proof sketch:
1. With `n_w = (4/3) π r³ / v_m`, the water mole fraction is `1 / (1 + B / r³)`; taking the logarithm
   of `x_w · p₀ exp(A / r)` gives the exact Köhler equation.
2. `1 - 1/(1+x) ≤ ln(1+x) ≤ x` bounds the dilute error by `x - x/(1+x) = x²/(1+x) ≤ x²`.
3. Writing `B = A r_c² / 3`, the difference `ln S(s) - ln S(r)` factors as
   `(s - r) A (r_c² (s² + r s + r²) - 3 r² s²) / (3 r³ s³)`, positive for `r < s ≤ r_c` and negative
   for `r_c ≤ r < s`; and `ln S(r_c) - ln S(r) = A (r - r_c)² (2 r + r_c) / (3 r³ r_c) > 0`.
   `ln S(r_c) = 2 A / (3 r_c)`, whose square is `4 A³ / (27 B)`.
4. Activation: `S - S_eq(r) ≥ δ := S - S_c > 0` at every radius, so `d(r²)/dt ≥ 2 D₀ δ`; the
   monotonicity theorem gives `r(t)² ≥ r(0)² + 2 D₀ δ t`, hence `r(t) → ∞`.

Catalogue id EG-09 (propositions EG-09.1–EG-09.10).
-/

namespace Coelestis.Environmental

open Real Set Filter Topology
open ChemPaperLib.Thermodynamics.IdealSolutionMixing (moleFraction)

/-- Kelvin (curvature) coefficient `A = 2 γ v_m / (R T)` of the Köhler curve: `γ` the surface tension
of the droplet, `v_m` the molar volume of liquid water, `R T` the molar thermal energy. -/
noncomputable def kohlerA (γ Vm R T : ℝ) : ℝ := 2 * γ * Vm / (R * T)

/-- Raoult (solute) coefficient `B = 3 n_s v_m / (4 π)` of the Köhler curve: `n_s` moles of fully
dissolved, non-dissociating solute (multiply by the van 't Hoff factor for a dissociating salt). -/
noncomputable def kohlerB (ns Vm : ℝ) : ℝ := 3 * ns * Vm / (4 * π)

/-- Moles of water `n_w = (4/3) π r³ / v_m` in a spherical droplet of radius `r`, taking the droplet
volume to be the water volume (solute volume neglected). -/
noncomputable def dropletWaterAmount (Vm r : ℝ) : ℝ := 4 / 3 * π * r ^ 3 / Vm

/-- The Köhler curve in its standard dilute form: equilibrium `ln S(r) = A / r - B / r³`. -/
noncomputable def kohlerLogSaturation (A B r : ℝ) : ℝ := A / r - B / r ^ 3

/-- Critical (activation) radius `r_c = √(3 B / A)`. -/
noncomputable def kohlerCriticalRadius (A B : ℝ) : ℝ := √(3 * B / A)

/-- Critical log-supersaturation `ln S_c = √(4 A³ / (27 B))`. -/
noncomputable def kohlerCriticalLogSaturation (A B : ℝ) : ℝ := √(4 * A ^ 3 / (27 * B))

/-- **Kelvin + Raoult give the exact Köhler equation.** If the equilibrium vapour pressure over the
droplet is the Raoult factor (water mole fraction `x_w = n_w / (n_w + n_s)`, FormalChem `moleFraction`)
times the Kelvin pressure `p₀ exp(2 γ v_m / (r R T))` (Stoodfast `kelvinPressure`), then the
saturation ratio `S = p / p₀` obeys `ln S = A / r - ln(1 + B / r³)`. -/
theorem log_kohlerSaturation_eq {p p₀ γ Vm R T ns r : ℝ} (hp₀ : 0 < p₀) (hVm : 0 < Vm)
    (hns : 0 ≤ ns) (hr : 0 < r)
    (hEq : p = moleFraction ![dropletWaterAmount Vm r, ns] 0 *
      Stoodfast.Physics.Thermo.kelvinPressure p₀ γ Vm r R T) :
    log (p / p₀) = kohlerA γ Vm R T / r - log (1 + kohlerB ns Vm / r ^ 3) := by
  have hw : 0 < dropletWaterAmount Vm r := by unfold dropletWaterAmount; positivity
  have hx : moleFraction ![dropletWaterAmount Vm r, ns] 0 = (1 + kohlerB ns Vm / r ^ 3)⁻¹ := by
    simp only [moleFraction, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold dropletWaterAmount kohlerB
    have : 0 < π := pi_pos
    field_simp
  have h1 : 0 < 1 + kohlerB ns Vm / r ^ 3 := by unfold kohlerB; positivity
  rw [hEq, hx]
  unfold Stoodfast.Physics.Thermo.kelvinPressure
  rw [show (1 + kohlerB ns Vm / r ^ 3)⁻¹ * (p₀ * exp (2 * γ * Vm / (r * R * T))) / p₀ =
      (1 + kohlerB ns Vm / r ^ 3)⁻¹ * exp (2 * γ * Vm / (r * R * T)) by field_simp]
  rw [log_mul (inv_ne_zero h1.ne') (exp_pos _).ne', log_inv, log_exp]
  unfold kohlerA
  rw [show r * R * T = r * (R * T) by ring]
  field_simp
  ring

/-- **Dilute limit `ln S ≈ A / r - B / r³`.** For `B ≥ 0` and `r > 0` the exact log-saturation
`A / r - ln(1 + B / r³)` lies above the dilute Köhler curve by at least `0` and at most `(B / r³)²`. -/
theorem kohler_dilute_error {A B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    0 ≤ (A / r - log (1 + B / r ^ 3)) - kohlerLogSaturation A B r ∧
    (A / r - log (1 + B / r ^ 3)) - kohlerLogSaturation A B r ≤ (B / r ^ 3) ^ 2 := by
  unfold kohlerLogSaturation
  set x := B / r ^ 3 with hxdef
  have hx : 0 ≤ x := by positivity
  have h1 : 0 < 1 + x := by linarith
  have hup : log (1 + x) ≤ x := by linarith [log_le_sub_one_of_pos h1]
  have hlo : 1 - (1 + x)⁻¹ ≤ log (1 + x) := one_sub_inv_le_log_of_pos h1
  have hq : x - (1 - (1 + x)⁻¹) ≤ x ^ 2 := by
    rw [show x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) by field_simp; ring]
    exact div_le_self (sq_nonneg x) (by linarith)
  constructor <;> linarith

/-- `d(ln S)/dr = -A / r² + 3 B / r⁴` for `r ≠ 0`. -/
theorem hasDerivAt_kohlerLogSaturation (A B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kohlerLogSaturation A B) (-A / r ^ 2 + 3 * B / r ^ 4) r := by
  have h1 : HasDerivAt (fun r : ℝ => A * r⁻¹) (A * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul A
  have h3 : HasDerivAt (fun r : ℝ => B * (r ^ 3)⁻¹)
      (B * (-(↑3 * r ^ (3 - 1) * 1) / (r ^ 3) ^ 2)) r :=
    ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul B |>.congr_deriv (by simp)
  have := h1.sub h3
  unfold kohlerLogSaturation
  convert this using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp; ring

/-- The critical radius is positive. -/
theorem kohlerCriticalRadius_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < kohlerCriticalRadius A B := by
  unfold kohlerCriticalRadius; positivity

private theorem crit_sq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A * kohlerCriticalRadius A B ^ 2 = 3 * B := by
  unfold kohlerCriticalRadius
  rw [sq_sqrt (by positivity)]
  field_simp

/-- For `A, B > 0` the only stationary radius `r > 0` of the Köhler curve is `r_c = √(3 B / A)`. -/
theorem deriv_kohlerLogSaturation_eq_zero_iff {A B r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) :
    -A / r ^ 2 + 3 * B / r ^ 4 = 0 ↔ r = kohlerCriticalRadius A B := by
  have hc := kohlerCriticalRadius_pos hA hB
  have hcs := crit_sq hA hB
  set c := kohlerCriticalRadius A B
  have e : -A / r ^ 2 + 3 * B / r ^ 4 = A * (c ^ 2 - r ^ 2) / r ^ 4 := by
    rw [← hcs]; field_simp; ring
  rw [e, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hA.ne'
    · have : (c - r) * (c + r) = 0 := by linarith [h]
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    · exact absurd h (pow_ne_zero 4 hr.ne')
  · intro h; left; right; rw [h]; ring

/-- The Köhler curve rises strictly on `(0, r_c]` (stable, haze side). -/
theorem kohlerLogSaturation_strictMonoOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictMonoOn (kohlerLogSaturation A B) (Ioc 0 (kohlerCriticalRadius A B)) := by
  have hcs := crit_sq hA hB
  intro r hr s hs hrs
  have hr0 := hr.1
  have hs0 : 0 < s := lt_trans hr0 hrs
  have hsc := hs.2
  unfold kohlerLogSaturation
  set c := kohlerCriticalRadius A B
  have key : A / s - B / s ^ 3 - (A / r - B / r ^ 3) =
      (s - r) * A * (c ^ 2 * (s ^ 2 + r * s + r ^ 2) - 3 * r ^ 2 * s ^ 2) /
        (3 * r ^ 3 * s ^ 3) := by
    rw [show B = A * c ^ 2 / 3 by linarith]; field_simp; ring
  have hpos : 0 < c ^ 2 * (s ^ 2 + r * s + r ^ 2) - 3 * r ^ 2 * s ^ 2 := by
    have h1 : s ^ 2 ≤ c ^ 2 := by nlinarith
    have h2 : 3 * r ^ 2 < s ^ 2 + r * s + r ^ 2 := by nlinarith
    have hX : 0 ≤ s ^ 2 + r * s + r ^ 2 := by positivity
    have hs2 : 0 < s ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hX, mul_lt_mul_of_pos_left h2 hs2]
  have : 0 < A / s - B / s ^ 3 - (A / r - B / r ^ 3) := by
    rw [key]; apply div_pos
    · exact mul_pos (mul_pos (by linarith) hA) hpos
    · positivity
  linarith

/-- The Köhler curve falls strictly on `[r_c, ∞)` (unstable, activated side). -/
theorem kohlerLogSaturation_strictAntiOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictAntiOn (kohlerLogSaturation A B) (Ici (kohlerCriticalRadius A B)) := by
  have hcs := crit_sq hA hB
  have hc := kohlerCriticalRadius_pos hA hB
  intro r hr s hs hrs
  have hcr : kohlerCriticalRadius A B ≤ r := hr
  have hr0 : 0 < r := lt_of_lt_of_le hc hcr
  have hs0 : 0 < s := lt_trans hr0 hrs
  unfold kohlerLogSaturation
  set c := kohlerCriticalRadius A B
  have key : A / s - B / s ^ 3 - (A / r - B / r ^ 3) =
      (s - r) * A * (c ^ 2 * (s ^ 2 + r * s + r ^ 2) - 3 * r ^ 2 * s ^ 2) /
        (3 * r ^ 3 * s ^ 3) := by
    rw [show B = A * c ^ 2 / 3 by linarith]; field_simp; ring
  have hneg : c ^ 2 * (s ^ 2 + r * s + r ^ 2) - 3 * r ^ 2 * s ^ 2 < 0 := by
    have h1 : c ^ 2 ≤ r ^ 2 := by nlinarith
    have h2 : s ^ 2 + r * s + r ^ 2 < 3 * s ^ 2 := by nlinarith
    have hX : 0 ≤ s ^ 2 + r * s + r ^ 2 := by positivity
    have hr2 : 0 < r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hX, mul_lt_mul_of_pos_left h2 hr2]
  have : A / s - B / s ^ 3 - (A / r - B / r ^ 3) < 0 := by
    rw [key]; apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) hA) hneg
    · positivity
  linarith

/-- **Unique maximum.** For `A, B > 0`, every radius `r > 0` other than `r_c` has
`ln S(r) < ln S(r_c)`. -/
theorem kohlerLogSaturation_lt_critical {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hne : r ≠ kohlerCriticalRadius A B) :
    kohlerLogSaturation A B r < kohlerLogSaturation A B (kohlerCriticalRadius A B) := by
  have hcs := crit_sq hA hB
  have hc := kohlerCriticalRadius_pos hA hB
  unfold kohlerLogSaturation
  set c := kohlerCriticalRadius A B
  have key : A / c - B / c ^ 3 - (A / r - B / r ^ 3) =
      A * (r - c) ^ 2 * (2 * r + c) / (3 * r ^ 3 * c) := by
    rw [show B = A * c ^ 2 / 3 by linarith]; field_simp; ring
  have : 0 < A / c - B / c ^ 3 - (A / r - B / r ^ 3) := by
    rw [key]; apply div_pos
    · have : 0 < (r - c) ^ 2 := by
        have : r - c ≠ 0 := sub_ne_zero.mpr hne
        positivity
      positivity
    · positivity
  linarith

/-- **Critical supersaturation.** `ln S(r_c) = √(4 A³ / (27 B))`. -/
theorem kohlerLogSaturation_criticalRadius {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    kohlerLogSaturation A B (kohlerCriticalRadius A B) = kohlerCriticalLogSaturation A B := by
  have hcs := crit_sq hA hB
  have hc := kohlerCriticalRadius_pos hA hB
  unfold kohlerLogSaturation kohlerCriticalLogSaturation
  set c := kohlerCriticalRadius A B
  have hv : A / c - B / c ^ 3 = 2 * A / (3 * c) := by
    rw [show B = A * c ^ 2 / 3 by linarith]; field_simp; ring
  rw [hv]
  have hnn : 0 ≤ 2 * A / (3 * c) := by positivity
  rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) hnn]
  rw [show B = A * c ^ 2 / 3 by linarith]
  field_simp
  ring

/-- The equilibrium saturation ratio `S(r) = exp(A / r - B / r³)` itself has its unique maximum
`S_c = exp √(4 A³ / (27 B))` at `r_c`. -/
theorem kohlerSaturation_lt_critical {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hne : r ≠ kohlerCriticalRadius A B) :
    exp (kohlerLogSaturation A B r) < exp (kohlerCriticalLogSaturation A B) := by
  rw [← kohlerLogSaturation_criticalRadius hA hB]
  exact exp_lt_exp.mpr (kohlerLogSaturation_lt_critical hA hB hr hne)

/-- **Activation.** A droplet grows by the diffusional (Maxwell) law
`r dr/dt = D(t) (S - S_eq(r))` with `S_eq(r) = exp(A / r - B / r³)`, a growth coefficient
`D(t) ≥ D₀ > 0`, and positive radius for `t ≥ 0`. If the environmental saturation ratio is
constant and exceeds the critical value, `S > S_c`, then `r(t) → ∞`. -/
theorem kohler_activation {A B S D0 : ℝ} {r D : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS : exp (kohlerCriticalLogSaturation A B) < S) (hD0 : 0 < D0) (hD : ∀ t, 0 ≤ t → D0 ≤ D t)
    (hpos : ∀ t, 0 ≤ t → 0 < r t)
    (hGrowth : ∀ t, 0 ≤ t →
      HasDerivAt r (D t * (S - exp (kohlerLogSaturation A B (r t))) / r t) t) :
    Tendsto r atTop atTop := by
  set δ := S - exp (kohlerCriticalLogSaturation A B) with hδ
  have hδpos : 0 < δ := by linarith
  have hgap : ∀ t, 0 ≤ t → δ ≤ S - exp (kohlerLogSaturation A B (r t)) := by
    intro t ht
    have : kohlerLogSaturation A B (r t) ≤ kohlerCriticalLogSaturation A B := by
      rw [← kohlerLogSaturation_criticalRadius hA hB]
      by_cases h : r t = kohlerCriticalRadius A B
      · rw [h]
      · exact (kohlerLogSaturation_lt_critical hA hB (hpos t ht) h).le
    have := exp_le_exp.mpr this
    linarith
  -- g t = r t ^ 2 - 2 D0 δ t is monotone on [0, ∞)
  set g : ℝ → ℝ := fun t => r t ^ 2 - 2 * D0 * δ * t with hg
  have hgd : ∀ t, 0 ≤ t → HasDerivAt g
      (2 * D t * (S - exp (kohlerLogSaturation A B (r t))) - 2 * D0 * δ) t := by
    intro t ht
    have h1 := (hGrowth t ht).pow 2
    have h2 := (hasDerivAt_id t).const_mul (2 * D0 * δ)
    convert h1.sub h2 using 1
    · funext x; simp [hg]
    · have := (hpos t ht).ne'
      simp only [Nat.cast_ofNat, mul_one]
      field_simp
      ring
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht; exact (hgd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hgd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt ht
      rw [(hgd t ht').deriv]
      have := hgap t ht'
      have := hD t ht'
      nlinarith
  have hlow : ∀ t, 0 ≤ t → 2 * D0 * δ * t ≤ r t ^ 2 := by
    intro t ht
    have := hmono (Set.self_mem_Ici) (show t ∈ Ici (0 : ℝ) from ht) ht
    simp only [hg] at this
    nlinarith [sq_nonneg (r 0)]
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 (b ^ 2 / (2 * D0 * δ)), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htb : b ^ 2 / (2 * D0 * δ) ≤ t := le_trans (le_max_right _ _) ht
  have hk : 0 < 2 * D0 * δ := by positivity
  have hb2 : b ^ 2 ≤ r t ^ 2 := by
    have := (div_le_iff₀ hk).mp htb
    linarith [hlow t ht0]
  have hrt := hpos t ht0
  nlinarith

end Coelestis.Environmental
