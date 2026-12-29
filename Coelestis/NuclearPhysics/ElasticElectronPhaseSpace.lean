import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Coelestis.NuclearPhysics.ElasticElectronScattering

/-!
# NP-21 · Laboratory two-body phase space behind the Mott and Rosenbluth prefactor

**Theory.** In one-photon-exchange elastic scattering of a massless lepton (energy `E`) on a
target of mass `M` at rest, the lab cross section per solid angle is
`dσ/dΩ = |𝓜|² / (4 M E) · ∫ d|k′| |k′| / (16 π² E_{p′}) · δ(|k′| + E_{p′} − E − M)`:
the flux factor `4ME`, the Lorentz-invariant two-body phase space with the recoil momentum
integrated against `δ³`, and the remaining radial energy delta. Here `|k′| = x`, the recoil
energy is `E_{p′}(x) = √(M² + E² + x² − 2 E x cos θ)` and `cos θ = 1 − 2s`, `s = sin²(θ/2)`.
NP-21.2 and NP-21.3 supplied the result of this integration as the prefactor
`α² / (4 M² Q⁴) (E′/E)²` of `elasticBornCrossSection`. Here it is derived.

**Setting.** The radial energy delta is taken as the limit of the box nascent delta
`(2ε)⁻¹ 1{|f(x)| < ε}`, with `f(x) = x + E_{p′}(x) − E − M` the energy defect, over `x > 0`.
The invariant amplitude squared is `|𝓜|² = (4πα)² / Q⁴ · N` with `Q² = 2 k·k′` and `N` the
lepton–target tensor contraction (the numerator of NP-21.2/NP-21.3).

**Assumptions (explicit hypotheses).** `M > 0`, `E > 0`, `0 ≤ s ≤ 1` (for the cross sections
`0 < s`). The outgoing energy `E′ = E / (1 + 2Es/M)` and the transfer `k·k′ = 2EE′s` are not
assumed: `E′` is the root of the energy defect, and the shell relation of NP-21.2 follows.

**Proof sketch.** The energy defect is strictly increasing in `x` (because `E_{p′}(x) > |x − E cos θ|`)
and has the explicit inverse `x(y) = ((E+M+y)² − M² − E²) / (2 (E+M+y − E cos θ))`. For small `ε`
the box region is the interval `(x(−ε), x(ε))`, so the box integral is a symmetric difference
quotient of `t ↦ ∫ w` composed with `x(·)`; by the fundamental theorem of calculus and the chain
rule it tends to `w(E′) x′(0) = E′² / (16 π² M E)`.

**Not covered.** Spherical coordinates `d³k′ = x² dx dΩ` and the `δ³` integration over the recoil
momentum are taken as the setting; the δ-function is realised by box regularisation only; the
spin-½ target tensor remains supplied; two-photon exchange and Coulomb distortion.

Catalogue id: NP-21 (proposed NP-21.11–NP-21.14). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Filter Topology MeasureTheory Set

/-- Lab recoil energy `E_{p′} = √(M² + |k − k′|²)` for a massless lepton of incoming energy `E`
and outgoing energy `x` at `sin²(θ/2) = s`. -/
noncomputable def labRecoilEnergy (M E s x : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 + E ^ 2 + x ^ 2 - 2 * E * x * (1 - 2 * s))

/-- Energy defect `x + E_{p′}(x) − E − M`; the elastic final state is its zero. -/
noncomputable def labEnergyDefect (M E s x : ℝ) : ℝ :=
  x + labRecoilEnergy M E s x - (E + M)

/-- Radial phase-space weight per solid angle:
`(2π)⁴ · x² / ((2π)³ 2x) · 1 / ((2π)³ 2E_{p′}) = x / (16 π² E_{p′})`. -/
noncomputable def labRadialWeight (M E s x : ℝ) : ℝ :=
  x / (16 * Real.pi ^ 2 * labRecoilEnergy M E s x)

/-- Box-regularised radial phase space per solid angle,
`(2ε)⁻¹ ∫_{x > 0, |f(x)| < ε} x / (16 π² E_{p′}(x)) dx`. -/
noncomputable def labPhaseSpaceBox (M E s ε : ℝ) : ℝ :=
  (2 * ε)⁻¹ *
    ∫ x in {x : ℝ | 0 < x ∧ |labEnergyDefect M E s x| < ε}, labRadialWeight M E s x

/-- Explicit inverse of the energy defect, `x(y)` with `f(x(y)) = y` for `y > −M`. -/
noncomputable def labDefectInverse (M E s y : ℝ) : ℝ :=
  ((E + M + y) ^ 2 - (M ^ 2 + E ^ 2)) / (2 * (E + M + y - E * (1 - 2 * s)))

lemma labRecoil_radicand_eq (M E s x : ℝ) :
    M ^ 2 + E ^ 2 + x ^ 2 - 2 * E * x * (1 - 2 * s) =
      M ^ 2 + 4 * E ^ 2 * s * (1 - s) + (x - E * (1 - 2 * s)) ^ 2 := by
  ring

lemma labRecoil_radicand_gt {M E s : ℝ} (hM : 0 < M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    (x - E * (1 - 2 * s)) ^ 2 < M ^ 2 + E ^ 2 + x ^ 2 - 2 * E * x * (1 - 2 * s) := by
  rw [labRecoil_radicand_eq]
  have hEs : 0 ≤ E ^ 2 * s * (1 - s) :=
    mul_nonneg (mul_nonneg (sq_nonneg E) hs0) (sub_nonneg.2 hs1)
  nlinarith [pow_pos hM 2]

lemma labRecoilEnergy_sq {M E s : ℝ} (hM : 0 < M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    labRecoilEnergy M E s x ^ 2 = M ^ 2 + E ^ 2 + x ^ 2 - 2 * E * x * (1 - 2 * s) :=
  Real.sq_sqrt ((sq_nonneg _).trans (labRecoil_radicand_gt hM hs0 hs1 x).le)

lemma labRecoilEnergy_abs_lt {M E s : ℝ} (hM : 0 < M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    |x - E * (1 - 2 * s)| < labRecoilEnergy M E s x := by
  unfold labRecoilEnergy
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
  exact labRecoil_radicand_gt hM hs0 hs1 x

lemma labRecoilEnergy_pos {M E s : ℝ} (hM : 0 < M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    0 < labRecoilEnergy M E s x :=
  (abs_nonneg _).trans_lt (labRecoilEnergy_abs_lt hM hs0 hs1 x)

/-- The energy defect is strictly increasing in the outgoing lepton energy. -/
lemma labEnergyDefect_strictMono {M E s : ℝ} (hM : 0 < M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    StrictMono (labEnergyDefect M E s) := by
  intro x z hxz
  have hx := abs_lt.1 (labRecoilEnergy_abs_lt (E := E) hM hs0 hs1 x)
  have hz := abs_lt.1 (labRecoilEnergy_abs_lt (E := E) hM hs0 hs1 z)
  have hxsq := labRecoilEnergy_sq (E := E) hM hs0 hs1 x
  have hzsq := labRecoilEnergy_sq (E := E) hM hs0 hs1 z
  have hapos := labRecoilEnergy_pos (E := E) hM hs0 hs1 x
  have hbpos := labRecoilEnergy_pos (E := E) hM hs0 hs1 z
  unfold labEnergyDefect
  set a := labRecoilEnergy M E s x
  set b := labRecoilEnergy M E s z
  have hsum : 0 < (z + x - 2 * (E * (1 - 2 * s))) + (a + b) := by linarith
  have hprod : (b - a + (z - x)) * (a + b) =
      (z - x) * ((z + x - 2 * (E * (1 - 2 * s))) + (a + b)) := by
    linear_combination hzsq - hxsq
  have hpos : 0 < (b - a + (z - x)) * (a + b) := by
    rw [hprod]
    exact mul_pos (sub_pos.2 hxz) hsum
  have := pos_of_mul_pos_left hpos (by linarith)
  linarith

/-- The explicit inverse solves the energy balance. -/
lemma labEnergyDefect_inverse {M E s y : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hy : -M < y) :
    labEnergyDefect M E s (labDefectInverse M E s y) = y := by
  have hD : 0 < 2 * (E + M + y - E * (1 - 2 * s)) := by nlinarith
  have hhD : labDefectInverse M E s y * (2 * (E + M + y - E * (1 - 2 * s))) =
      (E + M + y) ^ 2 - (M ^ 2 + E ^ 2) := div_mul_cancel₀ _ hD.ne'
  set h := labDefectInverse M E s y
  have hR : (E + M + y - h) * (2 * (E + M + y - E * (1 - 2 * s))) =
      (E + M + y - E * (1 - 2 * s)) ^ 2 + M ^ 2 + 4 * E ^ 2 * s * (1 - s) := by
    linear_combination -hhD
  have hRpos : 0 ≤ (E + M + y - E * (1 - 2 * s)) ^ 2 + M ^ 2 + 4 * E ^ 2 * s * (1 - s) := by
    have : 0 ≤ E ^ 2 * s * (1 - s) :=
      mul_nonneg (mul_nonneg (sq_nonneg E) hs0) (sub_nonneg.2 hs1)
    positivity
  have hTh : 0 ≤ E + M + y - h := (mul_nonneg_iff_of_pos_right hD).1 (hR ▸ hRpos)
  have hsq : M ^ 2 + E ^ 2 + h ^ 2 - 2 * E * h * (1 - 2 * s) = (E + M + y - h) ^ 2 := by
    linear_combination hhD
  unfold labEnergyDefect labRecoilEnergy
  rw [hsq, Real.sqrt_sq hTh]
  ring

lemma labDefectInverse_zero {M E s : ℝ} (hM : 0 < M) (hE : 0 < E) (hs0 : 0 ≤ s) :
    labDefectInverse M E s 0 = E / (1 + 2 * E * s / M) := by
  have hD : 0 < M + 2 * E * s := by positivity
  unfold labDefectInverse
  rw [div_eq_div_iff (by nlinarith) (by positivity)]
  field_simp
  ring

lemma labDefectInverse_hasDerivAt (M E s : ℝ) (hD : M + 2 * E * s ≠ 0) :
    HasDerivAt (labDefectInverse M E s)
      ((2 * (E + M) * (2 * (M + 2 * E * s)) - ((E + M) ^ 2 - (M ^ 2 + E ^ 2)) * 2) /
        (2 * (M + 2 * E * s)) ^ 2) 0 := by
  have hT : HasDerivAt (fun y : ℝ => E + M + y) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (E + M)
  have hN : HasDerivAt (fun y : ℝ => (E + M + y) ^ 2 - (M ^ 2 + E ^ 2)) (2 * (E + M)) 0 := by
    convert (hT.pow 2).sub_const (M ^ 2 + E ^ 2) using 1
    simp
  have hDn : HasDerivAt (fun y : ℝ => 2 * (E + M + y - E * (1 - 2 * s))) 2 0 := by
    convert HasDerivAt.const_mul (2 : ℝ) (hT.sub_const (E * (1 - 2 * s))) using 1
    ring
  have hDn0 : 2 * (E + M + 0 - E * (1 - 2 * s)) ≠ 0 := by
    intro h0
    apply hD
    linear_combination h0 / 2
  convert HasDerivAt.fun_div hN hDn hDn0 using 1
  · funext y
    rfl
  · ring

/-- **Two-body phase space (proposed NP-21.11).** The box-regularised radial phase space per
solid angle tends to `E′² / (16 π² M E)` with `E′ = E / (1 + 2Es/M)`, the lab elastic energy. -/
theorem lab_two_body_phase_space (M E s : ℝ) (hM : 0 < M) (hE : 0 < E) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    Tendsto (labPhaseSpaceBox M E s) (𝓝[>] 0)
      (𝓝 ((E / (1 + 2 * E * s / M)) ^ 2 / (16 * Real.pi ^ 2 * M * E))) := by
  have hD : 0 < M + 2 * E * s := by positivity
  set h := labDefectInverse M E s with hh_def
  set w := labRadialWeight M E s with hw_def
  set h' := (2 * (E + M) * (2 * (M + 2 * E * s)) - ((E + M) ^ 2 - (M ^ 2 + E ^ 2)) * 2) /
        (2 * (M + 2 * E * s)) ^ 2 with hh'_def
  have hw : Continuous w := by
    have hcont : Continuous fun x => 16 * Real.pi ^ 2 * labRecoilEnergy M E s x := by
      unfold labRecoilEnergy
      fun_prop
    exact continuous_id.div hcont fun x =>
      (mul_pos (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2) (labRecoilEnergy_pos (E := E) hM hs0 hs1 x)).ne'
  have hh : HasDerivAt h h' 0 := labDefectInverse_hasDerivAt M E s hD.ne'
  have h0 : h 0 = E / (1 + 2 * E * s / M) := labDefectInverse_zero hM hE hs0
  have h0pos : 0 < h 0 := by rw [h0]; positivity
  -- the antiderivative of the weight, composed with the inverse defect
  set F : ℝ → ℝ := fun t => ∫ x in h 0..t, w x with hF_def
  have hF : ∀ t, HasDerivAt F (w t) t := fun t =>
    (hw.integral_hasStrictDerivAt (h 0) t).hasDerivAt
  have hneg : HasDerivAt (fun ε : ℝ => -ε) (-1) 0 := by
    exact hasDerivAt_neg (0 : ℝ)
  have hhneg : HasDerivAt (fun ε : ℝ => h (-ε)) (h' * -1) 0 := by
    have hh0 : HasDerivAt h h' (-0) := by rw [neg_zero]; exact hh
    exact hh0.comp 0 hneg
  have hG : HasDerivAt (fun ε => F (h ε) - F (h (-ε))) (w (h 0) * h' - w (h 0) * (h' * -1)) 0 := by
    have h1 : HasDerivAt (fun ε => F (h ε)) (w (h 0) * h') 0 := (hF (h 0)).comp 0 hh
    have h2 : HasDerivAt (fun ε => F (h (-ε))) (w (h 0) * (h' * -1)) 0 := by
      have hF0 : HasDerivAt F (w (h 0)) (h (-0)) := by rw [neg_zero]; exact hF (h 0)
      exact HasDerivAt.comp (h := fun ε : ℝ => h (-ε)) 0 hF0 hhneg
    exact h1.sub h2
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hG).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
      fun x (hx : 0 < x) => Set.mem_compl_singleton_iff.2 (ne_of_gt hx)))
  have hlim := hslope.const_mul (1 / 2 : ℝ)
  -- the limit value
  have hval : 1 / 2 * (w (h 0) * h' - w (h 0) * (h' * -1)) =
      (E / (1 + 2 * E * s / M)) ^ 2 / (16 * Real.pi ^ 2 * M * E) := by
    have hdef0 := labEnergyDefect_inverse (s := s) hM hE.le hs0 hs1 (neg_lt_zero.2 hM)
    have hEp : labRecoilEnergy M E s (h 0) = E + M - h 0 := by
      unfold labEnergyDefect at hdef0
      linarith
    have hEppos : 0 < E + M - h 0 := hEp ▸ labRecoilEnergy_pos (E := E) hM hs0 hs1 (h 0)
    have hh0' : h 0 = E * M / (M + 2 * E * s) := by
      rw [h0]; field_simp
    rw [hw_def]
    unfold labRadialWeight
    rw [hEp]
    rw [hh0'] at hEppos ⊢
    have hEppos' : 0 < M ^ 2 + 2 * E * s * (E + M) := by positivity
    have hq : E + M - E * M / (M + 2 * E * s) =
        (M ^ 2 + 2 * E * s * (E + M)) / (M + 2 * E * s) := by
      field_simp; ring
    rw [hq, hh'_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [← hval]
  -- the box integral is eventually the symmetric difference quotient
  refine hlim.congr' ?_
  have hpos : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < h y := hh.continuousAt.eventually (lt_mem_nhds h0pos)
  have hnegt : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ε < M ∧ 0 < h (-ε) := by
    refine (eventually_mem_nhdsWithin).and ?_
    exact nhdsWithin_le_nhds
      (Filter.Eventually.and (show ∀ᶠ ε in 𝓝 (0 : ℝ), ε < M from Iio_mem_nhds hM)
        (hnegt.eventually hpos))
  filter_upwards [hev] with ε ⟨hε, hεM, hhε⟩
  have hε : 0 < ε := hε
  have hmono := labEnergyDefect_strictMono (E := E) hM hs0 hs1
  have hfp : labEnergyDefect M E s (h ε) = ε :=
    labEnergyDefect_inverse hM hE.le hs0 hs1 (by linarith)
  have hfm : labEnergyDefect M E s (h (-ε)) = -ε :=
    labEnergyDefect_inverse hM hE.le hs0 hs1 (by linarith)
  have hle : h (-ε) ≤ h ε := by
    refine (hmono.lt_iff_lt.1 ?_).le
    rw [hfp, hfm]; linarith
  have hset : {x : ℝ | 0 < x ∧ |labEnergyDefect M E s x| < ε} = Ioo (h (-ε)) (h ε) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨-, hlo, hhi⟩
      rw [← hfm] at hlo
      rw [← hfp] at hhi
      exact ⟨hmono.lt_iff_lt.1 hlo, hmono.lt_iff_lt.1 hhi⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨hhε.trans hlo, ?_, ?_⟩
      · rw [← hfm]; exact hmono hlo
      · rw [← hfp]; exact hmono hhi
  have hint : F (h ε) - F (h (-ε)) =
      ∫ x in {x : ℝ | 0 < x ∧ |labEnergyDefect M E s x| < ε}, w x := by
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle, hF_def]
    exact intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _)
  show 1 / 2 * (ε⁻¹ • (F (h (0 + ε)) - F (h (-(0 + ε))) - (F (h 0) - F (h (-0))))) =
    labPhaseSpaceBox M E s ε
  rw [zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul, hint]
  unfold labPhaseSpaceBox
  rw [mul_inv]
  ring

/-- **Born cross section from the two-body phase space (proposed NP-21.12).** Flux factor
`1/(4ME)`, `|𝓜|² = (4πα)²/Q⁴ · N` with `Q² = 2 k·k′`, and the phase-space limit give exactly
the lab prefactor of `elasticBornCrossSection`, at the elastic energy `E′` and transfer
`k·k′ = 2EE′s`. -/
theorem elastic_born_cross_section_of_phase_space (α M E s N : ℝ) (hM : 0 < M) (hE : 0 < E)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 /
        (2 * (2 * E * (E / (1 + 2 * E * s / M)) * s)) ^ 2 * N / (4 * M * E) *
          labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (elasticBornCrossSection α M E (E / (1 + 2 * E * s / M))
        (2 * E * (E / (1 + 2 * E * s / M)) * s) N)) := by
  have hlim := (lab_two_body_phase_space M E s hM hE hs0.le hs1).const_mul
    ((4 * Real.pi * α) ^ 2 / (2 * (2 * E * (E / (1 + 2 * E * s / M)) * s)) ^ 2 * N /
      (4 * M * E))
  convert hlim using 2
  have hD : 0 < 1 + 2 * E * s / M := by positivity
  have hE' : 0 < E / (1 + 2 * E * s / M) := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold elasticBornCrossSection
  field_simp
  ring

/-- The elastic energy `E′ = E / (1 + 2Es/M)` satisfies the shell relation of NP-21.2. -/
lemma elastic_shell_of_recoil_energy {M E s : ℝ} (hM : 0 < M) (hE : 0 < E) (hs0 : 0 ≤ s) :
    2 * E * (E / (1 + 2 * E * s / M)) * s = M * (E - E / (1 + 2 * E * s / M)) := by
  have hD : 0 < 1 + 2 * E * s / M := by positivity
  field_simp
  ring

/-- **Mott cross section from the two-body phase space (proposed NP-21.13).** With the elastic
energy and transfer derived rather than supplied, the phase-space limit of the spin-zero Born
cross section is the recoil-corrected Mott factor times `|F|²`. -/
theorem mott_spin_zero_cross_section_of_phase_space (α M E s formSq : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 /
        (2 * (2 * E * (E / (1 + 2 * E * s / M)) * s)) ^ 2 *
          (formSq * elasticChargeNumerator M E (E / (1 + 2 * E * s / M))
            (2 * E * (E / (1 + 2 * E * s / M)) * s)) / (4 * M * E) *
          labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (α ^ 2 / (4 * E ^ 2 * s ^ 2) * ((E / (1 + 2 * E * s / M)) / E) * (1 - s) *
        formSq)) := by
  have hlim := elastic_born_cross_section_of_phase_space α M E s
    (formSq * elasticChargeNumerator M E (E / (1 + 2 * E * s / M))
      (2 * E * (E / (1 + 2 * E * s / M)) * s)) hM hE hs0 hs1
  rwa [mott_spin_zero_cross_section α M E (E / (1 + 2 * E * s / M)) s
    (2 * E * (E / (1 + 2 * E * s / M)) * s) formSq hM hE (by positivity) hs0
    (elastic_shell_of_recoil_energy hM hE hs0.le) rfl] at hlim

/-- **Rosenbluth cross section from the two-body phase space (proposed NP-21.14).** The
phase-space limit of the spin-½ Born cross section, using the target tensor representative
`A J⊗J + G_M²(q⊗q − Q²g)` modulo longitudinal terms, is the Sachs form `K((1 − s)A + 2τ s G_M²)` of NP-21.3, which also
holds at backward scattering. -/
theorem rosenbluth_spin_half_cross_section_of_phase_space (α M E s GE GM : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let E' := E / (1 + 2 * E * s / M)
    let d := 2 * E * E' * s
    let τ := d / (2 * M ^ 2)
    let A := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    let K := α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E)
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 / (2 * d) ^ 2 *
        (A * elasticChargeNumerator M E E' d + 8 * d ^ 2 * GM ^ 2) / (4 * M * E) *
          labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (K * ((1 - s) * A + 2 * τ * s * GM ^ 2))) := by
  intro E' d τ A K
  have hlim := elastic_born_cross_section_of_phase_space α M E s
    (A * elasticChargeNumerator M E E' d + 8 * d ^ 2 * GM ^ 2) hM hE hs0 hs1
  have hR := (rosenbluth_spin_half_cross_section α M E E' s d GE GM hM hE (by positivity) hs0
    (elastic_shell_of_recoil_energy hM hE hs0.le) rfl).1
  exact hR ▸ hlim

end Coelestis.NuclearPhysics
