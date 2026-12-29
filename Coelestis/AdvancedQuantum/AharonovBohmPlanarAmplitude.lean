import Coelestis.AdvancedQuantum.AharonovBohmBesselPhase
import Coelestis.AdvancedQuantum.AharonovBohmAngularCrossSection

/-!
# QA-11 · Aharonov–Bohm: partial-wave phase shifts and the planar scattering amplitude

Round 7 (`AharonovBohmBesselPhase`, QA-11.5) proved that, for every real flux `α`, channel
`m ∈ ℤ` and wave number `k > 0`, the regular radial solution of the channel has the standing-wave
asymptotics `√(2/(πk)) cos(kr − φ)` with `φ = |m − α| π/2 + π/4`. This module draws the two
scattering consequences.

* **Phase shift (QA-11.6).** Subtracting QA-11.5 at flux `α` and at flux `0` gives the phase shift
  relative to the free channel, `δ_m(α) = (|m| − |m − α|) π/2` (`abPhaseShift`). In the asymptotic
  amplitudes `(A, B)` of QA-11.4, `A + iB` is the free `A₀ + iB₀` rotated by `e^{−iδ_m}`. Writing
  `A cos kr + B sin kr = ½((A − iB) e^{ikr} + (A + iB) e^{−ikr})`, the outgoing/incoming ratio
  `(A − iB)/(A + iB)` of the AB channel is `e^{2iδ_m}` times the free one, and
  `e^{2iδ_m} = exp(iπ(|m| − |m − α|))` is exactly the partial-wave character `abPlanarCharacter`
  that `AharonovBohmAbelScattering` took as a prescription. The regular solutions have the
  asymptotics `c √(2/(πk)) cos(kr − |m|π/2 − π/4 + δ_m)`, i.e. the free wave shifted by `δ_m`.
* **Planar amplitude (QA-11.7), `0 ≤ α < 1`.** With these phase shifts, the Abel-regulated
  series `Σ_{m ∈ ℤ} (e^{2iδ_m} − 1) r^{|m|} e^{imθ}` converges for `0 ≤ r < 1` to the two-ladder
  sum `abAbelPartialWaves`. For `sin(θ/2) ≠ 0` and `r → 1⁻` it tends to
  `2i sin(πα) e^{iθ}/(1 − e^{iθ})`, and `|·|²/(2πk)` tends to
  `dσ/dθ = sin²(πα) / (2πk sin²(θ/2))`. The summation and the limit are those of
  `AharonovBohmAbelScattering` (`ab_abel_partial_waves_sum`, `ab_abel_scattering_limit`) and
  `AharonovBohmAngularCrossSection` (`ab_angular_cross_section_abel_limit`), reused, not redone;
  this module supplies the partial-wave phases from the radial equation.

Setting and assumptions: `k > 0`; the regular (bounded at the origin) radial solution in each
channel, i.e. the Friedrichs-type boundary condition; the scattering amplitude is normalised as
`(2πik)^{−1/2} Σ_m (e^{2iδ_m} − 1) e^{imθ}`, so `dσ/dθ = |Σ|²/(2πk)`. Not covered: the forward
direction `θ = 0` (distributional part, see QA-57), the unregulated series (it does not converge
classically; the Abel limit is the summation used), the self-adjoint operator domain, other
boundary conditions, and the time-dependent wave-packet derivation of the cross section.

Source check: arXiv:2407.15115 (D. Fermi), HTML read 2026-12-28: Remark 4.4,
`δ_ℓ = (π/2)(|ℓ| − |ℓ + α|)` (flux sign opposite to ours), and Theorem 4.2, Eq. (4.15),
`dσ/dω = (1/(2π√λ)) sin²(πα)/sin²(ω/2)` with `λ = k²`, `ω ≠ 0`.

Catalogue ids: QA-11.6, QA-11.7 (proposed). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Partial-wave phase shift of channel `m` relative to the free channel:
`δ_m(α) = (|m| − |m − α|) π / 2`. -/
noncomputable def abPhaseShift (α : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| - |(m : ℝ) - α|) * Real.pi / 2

lemma abAmp_exp (s phi : ℝ) :
    ((s * Real.cos phi : ℝ) : ℂ) + ((s * Real.sin phi : ℝ) : ℂ) * I = (s : ℂ) * cexp ((phi : ℂ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring

lemma abAmp_exp_conj (s phi : ℝ) :
    ((s * Real.cos phi : ℝ) : ℂ) - ((s * Real.sin phi : ℝ) : ℂ) * I =
      (s : ℂ) * cexp (-((phi : ℂ) * I)) := by
  rw [show -((phi : ℂ) * I) = ((-phi : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma abPhaseShift_exp (α : ℝ) (m : ℤ) :
    cexp (2 * (abPhaseShift α m : ℂ) * I) = abPlanarCharacter α m := by
  unfold abPhaseShift abPlanarCharacter
  congr 1; push_cast; ring

/-- Algebraic core: amplitudes on the circle of radius `s` at phases `phi0 - δ` and `phi0`. -/
lemma abAmp_shift (s phi0 δ : ℝ) (hs : s ≠ 0) :
    ((s * Real.cos (phi0 - δ) : ℝ) : ℂ) + ((s * Real.sin (phi0 - δ) : ℝ) : ℂ) * I =
        cexp (-((δ : ℂ) * I)) * (((s * Real.cos phi0 : ℝ) : ℂ) + ((s * Real.sin phi0 : ℝ) : ℂ) * I) ∧
    (((s * Real.cos (phi0 - δ) : ℝ) : ℂ) - ((s * Real.sin (phi0 - δ) : ℝ) : ℂ) * I) /
        (((s * Real.cos (phi0 - δ) : ℝ) : ℂ) + ((s * Real.sin (phi0 - δ) : ℝ) : ℂ) * I) =
      cexp (2 * (δ : ℂ) * I) *
        ((((s * Real.cos phi0 : ℝ) : ℂ) - ((s * Real.sin phi0 : ℝ) : ℂ) * I) /
          (((s * Real.cos phi0 : ℝ) : ℂ) + ((s * Real.sin phi0 : ℝ) : ℂ) * I)) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  simp only [abAmp_exp, abAmp_exp_conj]
  refine ⟨?_, ?_⟩
  · rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  · rw [mul_div_mul_left _ _ hs', mul_div_mul_left _ _ hs', ← Complex.exp_sub, ← Complex.exp_sub,
      ← Complex.exp_add]
    congr 1; push_cast; ring

lemma abPlanar_neg_ladder {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    cexp (2 * (abPhaseShift α (-(n : ℤ)) : ℂ) * I) = cexp (-(↑(Real.pi * α) : ℂ) * I) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold abPhaseShift
  push_cast
  rw [abs_of_nonpos (show -(n : ℝ) ≤ 0 by linarith),
    abs_of_nonpos (show -(n : ℝ) - α ≤ 0 by linarith)]
  congr 1; push_cast; ring

lemma abPlanar_pos_ladder {α : ℝ} (hα₁ : α ≤ 1) (n : ℕ) :
    cexp (2 * (abPhaseShift α ((n : ℤ) + 1) : ℂ) * I) = cexp ((↑(Real.pi * α) : ℂ) * I) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold abPhaseShift
  push_cast
  rw [abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by linarith),
    abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 - α by linarith)]
  congr 1; push_cast; ring

/-- The Abel-regulated planar partial-wave series over all channels `m ∈ ℤ`. -/
lemma abPhaseShift_hasSum {α r : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hr : 0 ≤ r) (hr₁ : r < 1)
    (θ : ℝ) :
    HasSum (fun m : ℤ => (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) * (r : ℂ) ^ m.natAbs *
        cexp (I * ((m : ℂ) * (θ : ℂ))))
      (abAbelPartialWaves α r (cexp (I * (θ : ℂ)))) := by
  set z := cexp (I * (θ : ℂ)) with hzdef
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hzm : ‖(r : ℂ) * z⁻¹‖ < 1 := by
    rwa [norm_mul, norm_inv, hz, inv_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have hzp : ‖(r : ℂ) * z‖ < 1 := by
    rwa [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  set g : ℤ → ℂ := fun m => (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) * (r : ℂ) ^ m.natAbs *
        cexp (I * ((m : ℂ) * (θ : ℂ))) with hg
  have hneg : HasSum (fun n : ℕ => g (-(n : ℤ)))
      ((cexp (-(↑(Real.pi * α) : ℂ) * I) - 1) * (1 - (r : ℂ) * z⁻¹)⁻¹) := by
    have hterm : ∀ n : ℕ, g (-(n : ℤ)) =
        (cexp (-(↑(Real.pi * α) : ℂ) * I) - 1) * ((r : ℂ) * z⁻¹) ^ n := by
      intro n
      simp only [hg, abPlanar_neg_ladder hα n]
      rw [show (-(n : ℤ)).natAbs = n by omega]
      rw [mul_pow, hzdef, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    simp only [hterm]
    exact (hasSum_geometric_of_norm_lt_one hzm).mul_left _
  have hpos : HasSum (fun n : ℕ => g (-(-((n : ℤ) + 1))))
      ((cexp ((↑(Real.pi * α) : ℂ) * I) - 1) * ((r : ℂ) * z) * (1 - (r : ℂ) * z)⁻¹) := by
    have hterm : ∀ n : ℕ, g (-(-((n : ℤ) + 1))) =
        ((cexp ((↑(Real.pi * α) : ℂ) * I) - 1) * ((r : ℂ) * z)) * ((r : ℂ) * z) ^ n := by
      intro n
      simp only [hg, neg_neg, abPlanar_pos_ladder hα₁ n]
      rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega, mul_assoc _ ((r : ℂ) * z), ← pow_succ',
        mul_pow, hzdef, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    simp only [hterm]
    exact (hasSum_geometric_of_norm_lt_one hzp).mul_left _
  have hall : HasSum (fun m : ℤ => g (-m)) _ := HasSum.of_nat_of_neg_add_one hneg hpos
  rw [ab_abel_partial_waves_sum hα hα₁ hr hr₁ hz]
  exact (Equiv.neg ℤ).hasSum_iff.1 hall

lemma abExp_ne_one {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) : cexp (I * (θ : ℂ)) ≠ 1 := by
  intro h
  have hc := Complex.norm_exp_I_mul_ofReal_sub_one θ
  rw [h, sub_self, norm_zero] at hc
  have h2 : (2 : ℝ) * Real.sin (θ / 2) = 0 := norm_eq_zero.1 hc.symm
  exact hθ ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- **QA-11.6 (phase shift).** For every real flux `α`, channel `m` and `k > 0`:
`e^{2iδ_m} = exp(iπ(|m| − |m − α|))`; the asymptotic amplitudes of the AB channel are those of
the free channel rotated by `e^{−iδ_m}`, and the outgoing/incoming ratio is multiplied by
`e^{2iδ_m}`; every regular solution behaves like the free wave shifted by `δ_m`. -/
theorem ab_phase_shift_character (α : ℝ) (m : ℤ) (k : ℝ) (hk : 0 < k) :
    cexp (2 * (abPhaseShift α m : ℂ) * I) = abPlanarCharacter α m ∧
    (∀ A B C A₀ B₀ C₀ : ℝ,
      (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
        (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) →
      (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |(m : ℝ)| k r -
        (A₀ * Real.cos (k * r) + B₀ * Real.sin (k * r))| ≤ C₀ / r) →
      (A : ℂ) + B * I = cexp (-((abPhaseShift α m : ℂ) * I)) * ((A₀ : ℂ) + B₀ * I) ∧
      ((A : ℂ) - B * I) / ((A : ℂ) + B * I) =
        abPlanarCharacter α m * (((A₀ : ℂ) - B₀ * I) / ((A₀ : ℂ) + B₀ * I))) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, (∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r) ∧
        Tendsto (fun r : ℝ => Real.sqrt r * f' r - c * Real.sqrt (2 / (Real.pi * k)) *
          Real.cos (k * r - |(m : ℝ)| * Real.pi / 2 - Real.pi / 4 + abPhaseShift α m))
          atTop (𝓝 0) := by
  have hs : Real.sqrt (2 / (Real.pi * k)) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hphi : |(m : ℝ) - α| * Real.pi / 2 + Real.pi / 4 =
      (|(m : ℝ)| * Real.pi / 2 + Real.pi / 4) - abPhaseShift α m := by
    unfold abPhaseShift; ring
  refine ⟨abPhaseShift_exp α m, ?_, ?_⟩
  · intro A B C A₀ B₀ C₀ hAB hAB₀
    have hA := (ab_channel_phase_every_flux α m k hk).1 A B C hAB
    have hA₀ := (ab_channel_phase_every_flux 0 m k hk).1 A₀ B₀ C₀
      (by simpa only [sub_zero] using hAB₀)
    simp only [sub_zero] at hA₀
    rw [hphi] at hA
    rw [hA.1, hA.2, hA₀.1, hA₀.2, ← abPhaseShift_exp]
    exact abAmp_shift _ _ _ hs
  · intro f' h1 h2 h3 h4
    obtain ⟨c, hc, ht⟩ := (ab_channel_phase_every_flux α m k hk).2 f' h1 h2 h3 h4
    refine ⟨c, hc, ?_⟩
    have harg : ∀ r : ℝ, k * r - |(m : ℝ)| * Real.pi / 2 - Real.pi / 4 + abPhaseShift α m =
        k * r - |(m : ℝ) - α| * Real.pi / 2 - Real.pi / 4 := by
      intro r; unfold abPhaseShift; ring
    simp_rw [harg]
    exact ht

/-- **QA-11.7 (planar AB amplitude and cross section), `0 ≤ α < 1`.** With the phase shifts of
QA-11.6, the Abel-regulated partial-wave series `Σ_m (e^{2iδ_m} − 1) r^{|m|} e^{imθ}` has the
two-ladder sum for `0 ≤ r < 1`; away from the forward direction its Abel limit is
`2i sin(πα) e^{iθ}/(1 − e^{iθ})`, and the normalised intensity tends to
`sin²(πα) / (2πk sin²(θ/2))`. -/
theorem ab_planar_amplitude_abel {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1) {k : ℝ} (hk : 0 < k)
    (θ : ℝ) :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun m : ℤ => (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) * (r : ℂ) ^ m.natAbs *
          cexp (I * ((m : ℂ) * (θ : ℂ))))
        (abAbelPartialWaves α r (cexp (I * (θ : ℂ))))) ∧
    (Real.sin (θ / 2) ≠ 0 → ∀ r : ℕ → ℝ, (∀ n, 0 ≤ r n) → (∀ n, r n < 1) →
      Tendsto r atTop (𝓝 1) →
      Tendsto (fun n => ∑' m : ℤ, (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) *
          ((r n : ℝ) : ℂ) ^ m.natAbs * cexp (I * ((m : ℂ) * (θ : ℂ)))) atTop
        (𝓝 (2 * I * (Real.sin (Real.pi * α) : ℂ) * cexp (I * (θ : ℂ)) /
          (1 - cexp (I * (θ : ℂ))))) ∧
      Tendsto (fun n => ‖∑' m : ℤ, (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) *
          ((r n : ℝ) : ℂ) ^ m.natAbs * cexp (I * ((m : ℂ) * (θ : ℂ)))‖ ^ 2 /
          (2 * Real.pi * k)) atTop
        (𝓝 (Real.sin (Real.pi * α) ^ 2 / (2 * Real.pi * k * Real.sin (θ / 2) ^ 2)))) := by
  have hfr : Int.fract α = α := Int.fract_eq_self.2 ⟨hα, hα₁⟩
  have hsum := fun r (hr : 0 ≤ r) (hr₁ : r < 1) => abPhaseShift_hasSum hα hα₁.le hr hr₁ θ
  refine ⟨hsum, fun hθ r hr hr₁ hlim => ?_⟩
  have hEq : ∀ n, (∑' m : ℤ, (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) *
      ((r n : ℝ) : ℂ) ^ m.natAbs * cexp (I * ((m : ℂ) * (θ : ℂ)))) =
      abAbelPartialWaves (Int.fract α) (r n) (cexp (I * (θ : ℂ))) := by
    intro n
    rw [hfr]
    exact (hsum _ (hr n) (hr₁ n)).tsum_eq
  have hlimA := ab_abel_scattering_limit α (Complex.norm_exp_I_mul_ofReal θ) (abExp_ne_one hθ)
    r hr hr₁ hlim
  have hval : abAbelAmplitude α (cexp (I * (θ : ℂ))) =
      2 * I * (Real.sin (Real.pi * α) : ℂ) * cexp (I * (θ : ℂ)) / (1 - cexp (I * (θ : ℂ))) := by
    unfold abAbelAmplitude
    rw [hfr]
  rw [hval] at hlimA
  refine ⟨hlimA.congr fun n => (hEq n).symm, ?_⟩
  exact (ab_angular_cross_section_abel_limit hk α hθ r hr hr₁ hlim).congr fun n => by rw [hEq n]

end Coelestis.AdvancedQuantum
