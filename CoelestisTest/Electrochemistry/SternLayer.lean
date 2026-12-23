import Coelestis.Electrochemistry.SternLayer

/-!
# Tests for EC-21 · Stern model

Reduced units: `ε₀ = ε_r = N_A = z = e = k_B = T = 1`, `c = 1/2`, and a compact layer with
`ε_H = d = 1`, so `C_H = 1`, the Grahame charge is `σ_GC(ψ) = 2 sinh(ψ/2)` and the
Poisson–Boltzmann equation reads `ψ'' = sinh ψ`.

1. **The hypotheses can hold together.** For every diffuse-layer potential `p`, the explicit
   Gouy–Chapman profile `ψ(y) = 2 log((1 + w e^{-y}) / (1 − w e^{-y}))`, `w = (e^{p/2} − 1)/(e^{p/2} + 1)`,
   with field `ψ'(y) = −2 sinh(ψ(y)/2)` solves stoodfast's `FlatDoubleLayer` and starts at `p`.
   Joined to a linear compact layer, this gives at every electrode potential `E` a double layer
   satisfying all hypotheses of `stern_differential_capacitance` (`sternFamily_spec`).
2. **Known answers.** `C_GC(0) = 1` (the Debye–Hückel capacitance `ε₀ ε_r κ` in these units); at
   the potential of zero charge of the witness family, `C_H = C_GC = 1`, so the series law gives
   `dσ/dE = 1/2` and the Stern bound `1/2 < 1`.
-/

noncomputable section

namespace Coelestis.Electrochemistry.Test

open Real Filter Topology Stoodfast.Chemistry.Grahame Stoodfast.Chemistry.Electrolyte

/-- Amplitude `w = tanh(p/4)` of the Gouy–Chapman profile starting at potential `p`. -/
private def gcAmp (p : ℝ) : ℝ := (exp (p / 2) - 1) / (exp (p / 2) + 1)

/-- Explicit Gouy–Chapman profile for `ψ'' = sinh ψ` starting at `p`. -/
private def gcProfile (p y : ℝ) : ℝ :=
  2 * log ((1 + gcAmp p * exp (-y)) / (1 - gcAmp p * exp (-y)))

/-- Its field `ψ' = −2 sinh(ψ/2)`. -/
private def gcField (p y : ℝ) : ℝ := -2 * sinh (gcProfile p y / 2)

private lemma abs_gcAmp_lt_one (p : ℝ) : |gcAmp p| < 1 := by
  have h := exp_pos (p / 2)
  unfold gcAmp
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < exp (p / 2) + 1), div_lt_one (by linarith),
    abs_lt]
  constructor <;> linarith

private lemma abs_amp_lt_one (p : ℝ) {y : ℝ} (hy : 0 ≤ y) : |gcAmp p * exp (-y)| < 1 := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  have : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  calc |gcAmp p| * exp (-y) ≤ |gcAmp p| * 1 := by gcongr
    _ < 1 := by simpa using abs_gcAmp_lt_one p

private lemma gcProfile_zero (p : ℝ) : gcProfile p 0 = p := by
  have h := exp_pos (p / 2)
  unfold gcProfile gcAmp
  rw [neg_zero, exp_zero, mul_one]
  have : (1 + (exp (p / 2) - 1) / (exp (p / 2) + 1)) / (1 - (exp (p / 2) - 1) / (exp (p / 2) + 1))
      = exp (p / 2) := by
    field_simp; ring
  rw [this, log_exp]; ring

private lemma sinh_half_gcProfile (p y : ℝ) (hy : 0 ≤ y) :
    sinh (gcProfile p y / 2) =
      2 * (gcAmp p * exp (-y)) / ((1 - gcAmp p * exp (-y)) * (1 + gcAmp p * exp (-y))) := by
  have hw := abs_lt.mp (abs_amp_lt_one p hy)
  set w := gcAmp p * exp (-y)
  have h1 : 0 < 1 + w := by linarith
  have h2 : 0 < 1 - w := by linarith
  have : gcProfile p y / 2 = log ((1 + w) / (1 - w)) := by unfold gcProfile; ring
  rw [this, sinh_eq, exp_log (by positivity), exp_neg, exp_log (by positivity)]
  field_simp; ring

private lemma gcProfile_hasDerivAt (p : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (gcProfile p) (gcField p y) y := by
  have hw := abs_lt.mp (abs_amp_lt_one p hy)
  have hW : HasDerivAt (fun y => gcAmp p * exp (-y)) (-(gcAmp p * exp (-y))) y := by
    have := ((hasDerivAt_neg y).exp).const_mul (gcAmp p)
    convert this using 1; ring
  have h1 : 0 < 1 + gcAmp p * exp (-y) := by linarith
  have h2 : 0 < 1 - gcAmp p * exp (-y) := by linarith
  have hR := ((hW.const_add 1).div (hW.const_sub 1) h2.ne')
  have hL := (hR.log (by simpa using (div_pos h1 h2).ne')).const_mul 2
  refine hL.congr_deriv ?_
  unfold gcField
  rw [sinh_half_gcProfile p y hy]
  simp only [Pi.div_apply]
  field_simp
  ring

private lemma gcField_hasDerivAt (p : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (gcField p)
      (-(chargeDensity ![1, -1] ![1 / 2, 1 / 2] 1 1 1 1 (gcProfile p y)) / (1 * 1)) y := by
  rw [chargeDensity_zz]
  have := (((gcProfile_hasDerivAt p hy).div_const 2).sinh).const_mul (-2)
  refine this.congr_deriv ?_
  have hs : sinh (gcProfile p y) = 2 * sinh (gcProfile p y / 2) * cosh (gcProfile p y / 2) := by
    rw [← sinh_two_mul]; ring_nf
  unfold gcField
  norm_num
  rw [hs]
  ring

private lemma gcProfile_flat (p : ℝ) :
    FlatDoubleLayer 1 1 (1 / 2) 1 1 1 1 1 (gcProfile p) (gcField p) := by
  have hw : Tendsto (fun y => gcAmp p * exp (-y)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero).const_mul (gcAmp p)
  have hψ : Tendsto (gcProfile p) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℝ => 2 * log ((1 + w) / (1 - w))) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log _ (by simp)
      exact (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by show (1:ℝ) - 0 ≠ 0; norm_num)
    have := hc.tendsto.comp hw
    unfold gcProfile
    simpa [Function.comp_def] using this
  refine ⟨fun y hy => gcProfile_hasDerivAt p hy, fun y hy => gcField_hasDerivAt p hy, hψ, ?_⟩
  have h2 : Tendsto (fun a => gcProfile p a / 2) atTop (𝓝 0) := by simpa using hψ.div_const 2
  have := ((continuous_sinh.tendsto 0).comp h2).const_mul (-2)
  show Tendsto (fun y => -2 * sinh (gcProfile p y / 2)) atTop (𝓝 0)
  simpa [Function.comp_def] using this

/-- Witness family: diffuse-layer potential at electrode potential `E`. -/
private def sternPd (E : ℝ) : ℝ :=
  Classical.choose (sternDrop_surjective (eps0 := 1) (eps_r := 1) (c := 1 / 2) (N_A := 1)
    (z := 1) (e := 1) (k_B := 1) (T := 1) (C := 1) one_pos one_pos one_pos one_pos one_pos E)

private lemma sternPd_spec (E : ℝ) : grahame 1 1 (1 / 2) 1 1 1 1 1 (sternPd E) / 1 + sternPd E = E :=
  Classical.choose_spec (sternDrop_surjective (eps0 := 1) (eps_r := 1) (c := 1 / 2) (N_A := 1)
    (z := 1) (e := 1) (k_B := 1) (T := 1) (C := 1) one_pos one_pos one_pos one_pos one_pos E)

private lemma grahame_unit (p : ℝ) : grahame 1 1 (1 / 2) 1 1 1 1 1 p = 2 * sinh (p / 2) := by
  unfold grahame
  rw [show (8 : ℝ) * 1 * 1 * (1 / 2) * 1 * 1 * 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  ring_nf

/-- Witness family: metal charge, compact-layer potential and diffuse layer at potential `E`. -/
private def sternσ (E : ℝ) : ℝ := grahame 1 1 (1 / 2) 1 1 1 1 1 (sternPd E)
private def sternφ (E x : ℝ) : ℝ := E - sternσ E * x
private def sternψ (E : ℝ) : ℝ → ℝ := gcProfile (sternPd E)
private def sternψ' (E : ℝ) : ℝ → ℝ := gcField (sternPd E)

/-- **Non-vacuity**: at every electrode potential the witness is a Stern double layer with
`φ(0) = E`, so the hypotheses of EC-21.3–EC-21.5 hold together (for every `E₀`). -/
private theorem sternFamily_spec (E : ℝ) :
    SternLayer 1 1 (1 / 2) 1 1 1 1 1 1 1 (sternσ E) (sternφ E) (sternψ E) (sternψ' E) ∧
      sternφ E 0 = E := by
  have hspec := sternPd_spec E
  have hpd : gcProfile (sternPd E) 0 = sternPd E := gcProfile_zero _
  refine ⟨⟨fun x _ => by simp only [sternφ]; ring, by simp [sternφ], gcProfile_flat _, ?_, ?_, ?_⟩,
    by simp [sternφ]⟩
  · simp only [sternψ, sternφ, sternσ, hpd]; linarith
  · simp only [sternψ', sternφ, gcField, hpd, sternσ, grahame_unit]; ring
  · simp only [sternψ', sternψ, gcField, hpd]
    have : 0 ≤ sinh (sternPd E / 2) * sternPd E := by
      rcases le_total 0 (sternPd E) with h | h
      · exact mul_nonneg (sinh_nonneg_iff.mpr (by linarith)) h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by rw [← not_lt, sinh_pos_iff]; linarith) h
    linarith

/-- EC-21.4 applies to the witness at every `E₀`. -/
example (E0 : ℝ) := stern_differential_capacitance (σ := sternσ) (φ := sternφ) (ψ := sternψ)
  (ψ' := sternψ') (E0 := E0) one_pos one_pos one_half_pos one_pos one_pos one_pos one_pos
  one_pos one_pos one_pos (Eventually.of_forall sternFamily_spec)

/-- Known answer: in these units `C_GC(0) = 1` and `C_H = 1`. -/
private theorem gcCapacitance_unit_zero : gcCapacitance 1 1 (1 / 2) 1 1 1 1 1 0 = 1 := by
  unfold gcCapacitance
  rw [show (8 : ℝ) * 1 * 1 * (1 / 2) * 1 * 1 * 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simp

private theorem helmholtzCapacitance_unit : helmholtzCapacitance 1 1 = 1 := by
  simp [helmholtzCapacitance]

/-- The potential of zero charge of the witness is `E = 0` (diffuse potential `0`). -/
private lemma sternPd_zero : sternPd 0 = 0 := by
  have h := sternPd_spec 0
  have h0 : grahame 1 1 (1 / 2) 1 1 1 1 1 0 / 1 + 0 = 0 := by simp [grahame]
  exact (sternDrop_strictMono (C := 1) one_pos one_pos one_half_pos one_pos one_pos one_pos
    one_pos one_pos one_pos).injective (h.trans h0.symm)

/-- **Known answer** (series law): with `C_H = C_GC = 1` at the potential of zero charge,
`C_d = dσ/dE = 1/2`. -/
private theorem stern_witness_capacitance : HasDerivAt sternσ (1 / 2) 0 := by
  have h := stern_differential_capacitance (σ := sternσ) (φ := sternφ) (ψ := sternψ)
    (ψ' := sternψ') (E0 := 0) one_pos one_pos one_half_pos one_pos one_pos one_pos one_pos
    one_pos one_pos one_pos (Eventually.of_forall sternFamily_spec)
  have hψ : sternψ 0 0 = 0 := by simp [sternψ, gcProfile_zero, sternPd_zero]
  rw [hψ, gcCapacitance_unit_zero, helmholtzCapacitance_unit] at h
  convert h using 1; norm_num

/-- **Known answer** (Stern bound): `0 < 1/2 < min(C_H, C_GC) = 1`. -/
example : 0 < deriv sternσ 0 ∧ deriv sternσ 0 < 1 := by
  rw [stern_witness_capacitance.deriv]; norm_num

end Coelestis.Electrochemistry.Test

end
