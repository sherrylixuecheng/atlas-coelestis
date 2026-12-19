import Mathlib

/-!
# QA-15 · Free one-dimensional local smoothing away from zero velocity

Use waves exp(2πi(kx − k²t)) on the positive momentum branch. For a smooth
compact energy amplitude φ vanishing below a², the momentum amplitude
is 2k φ(k²). Plancherel in time gives the exact local norm, and changing
variables gives the 1/(2a) estimate for any integrable spatial weight.
This is the free factor of a smooth scattering argument. No distorted
Fourier transform or completeness for a perturbed Hamiltonian is asserted.
-/

section

set_option autoImplicit false
open MeasureTheory Set Real
open scoped FourierTransform SchwartzMap ContDiff Topology
namespace Coelestis.AdvancedQuantum

noncomputable def cookEnergyProfile (φ : ℝ → ℂ) (x E : ℝ) : ℂ :=
  Complex.exp (((2 * π * x * Real.sqrt E : ℝ) : ℂ) * Complex.I) * φ E

noncomputable def cookRightPacket (φ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∫ k in Ioi (0 : ℝ), Complex.exp (((-2 * π * (t * k^2) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((2 * π * x * k : ℝ) : ℂ) * Complex.I) * ((2*k : ℝ) • φ (k^2)))

theorem cook_energy_schwartz {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (x : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), (f : ℝ → ℂ) = cookEnergyProfile φ x := by
  have hd : ContDiff ℝ ∞ (cookEnergyProfile φ x) := by
    rw [contDiff_iff_contDiffAt]
    intro E
    by_cases hE : E = 0
    · subst E
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (sq_pos_of_pos ha)] with y hy
      simp [cookEnergyProfile, hcut y hy]
    have hr : ContDiffAt ℝ ∞ (fun y : ℝ => 2 * π * x * Real.sqrt y) E :=
      contDiffAt_const.mul (contDiffAt_id.sqrt hE)
    have hz : ContDiffAt ℝ ∞ (fun y : ℝ => ((2 * π * x * Real.sqrt y : ℝ) : ℂ)) E :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp E hr
    exact (hz.mul contDiffAt_const).cexp.mul hc.contDiffAt
  have hk : HasCompactSupport (cookEnergyProfile φ x) :=
    HasCompactSupport.mul_left (f := fun E : ℝ =>
      Complex.exp (((2 * π * x * Real.sqrt E : ℝ) : ℂ) * Complex.I)) hs
  exact ⟨hk.toSchwartzMap hd, rfl⟩

theorem cook_free_time_fourier {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hcut : ∀ E < a^2, φ E = 0) (x t : ℝ) :
    𝓕 (cookEnergyProfile φ x) t = cookRightPacket φ x t := by
  let g := fun E : ℝ => Complex.exp (((-2 * π * (E * t) : ℝ) : ℂ) * Complex.I) *
    cookEnergyProfile φ x E
  rw [Real.fourier_eq']
  simp only [Real.inner_apply, smul_eq_mul]
  change (∫ E, g E) = _
  have hzero (E : ℝ) (he : E ∉ Ioi (0 : ℝ)) : g E = 0 := by
    have he' : E ≤ 0 := le_of_not_gt he
    simp [g, cookEnergyProfile, hcut E (he'.trans_lt (sq_pos_of_pos ha))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2)]
  unfold cookRightPacket
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k hk
  have hk' : 0 < k := hk
  unfold g cookEnergyProfile
  dsimp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    Real.sqrt_sq hk'.le, Complex.real_smul, Complex.real_smul]
  rw [mul_comm (k^2) t]
  ring

theorem cook_free_time_mass {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (x : ℝ) :
    (∫ t, ‖cookRightPacket φ x t‖ ^ 2) = ∫ E, ‖φ E‖ ^ 2 := by
  obtain ⟨f,hf⟩ := cook_energy_schwartz ha φ hc hs hcut x
  have he : cookRightPacket φ x = ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    rw [SchwartzMap.fourier_coe, hf]
    exact funext fun t => (cook_free_time_fourier ha φ hcut x t).symm
  rw [he, SchwartzMap.integral_norm_sq_fourier, hf]
  simp [cookEnergyProfile, Complex.norm_exp,
    Complex.mul_re, Complex.mul_im]

theorem cook_free_weighted_smoothing {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (V : ℝ → ℝ) (hV : Integrable V) :
    Integrable (fun x => |V x| * (∫ t, ‖cookRightPacket φ x t‖ ^ 2)) ∧
    2*a * (∫ x, |V x| * (∫ t, ‖cookRightPacket φ x t‖ ^ 2)) ≤
      (∫ x, |V x|) * ∫ k in Ioi (0 : ℝ), ‖(2*k : ℝ) • φ (k^2)‖ ^ 2 := by
  let w := fun E : ℝ => 2 * Real.sqrt E * ‖φ E‖ ^ 2
  have hw : (∫ k in Ioi (0 : ℝ), ‖(2*k : ℝ) • φ (k^2)‖ ^ 2) =
      ∫ E in Ioi (0 : ℝ), w E := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := w) (by norm_num : (0 : ℝ) < 2)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk
    have hk' : 0 < k := hk
    unfold w
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      Real.sqrt_sq hk'.le, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos zero_lt_two hk')]
    ring
  have hs2 : HasCompactSupport (fun E => ‖φ E‖ ^ 2) := by
    rw [hasCompactSupport_iff_eventuallyEq] at hs ⊢
    exact hs.mono fun E h => by simp [show φ E = 0 from h]
  have hi : Integrable w := by
    have hcs : HasCompactSupport w :=
      HasCompactSupport.mul_left (f := fun E : ℝ => 2 * Real.sqrt E) hs2
    exact ((continuous_const.mul Real.continuous_sqrt).mul
      (hc.continuous.norm.pow 2)).integrable_of_hasCompactSupport hcs
  have he : 2*a * (∫ E, ‖φ E‖ ^ 2) ≤ ∫ E in Ioi (0 : ℝ), w E := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := w) (by
      intro E hE
      simp [w, hcut E ((le_of_not_gt hE).trans_lt (sq_pos_of_pos ha))]),
      ← integral_const_mul]
    refine integral_mono (((hc.continuous.norm.pow 2).integrable_of_hasCompactSupport hs2).const_mul _)
      hi (fun E => ?_)
    by_cases hE : E < a^2
    · simp [w, hcut E hE]
    have h := Real.sqrt_le_sqrt (le_of_not_gt hE)
    rw [Real.sqrt_sq ha.le] at h
    exact mul_le_mul_of_nonneg_right (by linarith : 2*a ≤ 2*Real.sqrt E) (sq_nonneg _)
  have hv : 0 ≤ ∫ x, |V x| := integral_nonneg fun _ => abs_nonneg _
  have hVfinite : Integrable (fun x => |V x| * (∫ t, ‖cookRightPacket φ x t‖ ^ 2)) := by
    simp_rw [cook_free_time_mass ha φ hc hs hcut]
    exact hV.abs.mul_const _
  refine ⟨hVfinite, ?_⟩
  simp_rw [cook_free_time_mass ha φ hc hs hcut]
  rw [integral_mul_const, hw, mul_left_comm (2*a)]
  exact mul_le_mul_of_nonneg_left he hv

end Coelestis.AdvancedQuantum

end

/-!
# QA-15 · Two momentum directions at fixed energy

Positive and negative momentum have the same energy. A local observation
therefore contains an interference term. Bound that term without assuming
orthogonality at a given position. The full-time L² bound is uniform in x.
-/

section

set_option autoImplicit false
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Coelestis.AdvancedQuantum

theorem cook_free_time_memLp {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (x : ℝ) :
    MemLp (cookRightPacket φ x) 2 volume := by
  obtain ⟨f,hf⟩ := cook_energy_schwartz ha φ hc hs hcut x
  have he : cookRightPacket φ x = ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    rw [SchwartzMap.fourier_coe, hf]
    exact funext fun t => (cook_free_time_fourier ha φ hcut x t).symm
  rw [he]
  exact (𝓕 f).memLp 2 (by norm_num) volume

theorem cook_two_direction_smoothing {a : ℝ} (ha : 0 < a) (φ ψ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hcut : ∀ E < a^2, φ E = 0)
    (gc : ContDiff ℝ ∞ ψ) (gs : HasCompactSupport ψ) (gcut : ∀ E < a^2, ψ E = 0)
    (x : ℝ) :
    let u := fun t => cookRightPacket φ x t + cookRightPacket ψ (-x) t
    MemLp u 2 volume ∧ (∫ t, ‖u t‖ ^ 2) ≤
      2 * ((∫ E, ‖φ E‖ ^ 2) + ∫ E, ‖ψ E‖ ^ 2) := by
  let f := cookRightPacket φ x
  let g := cookRightPacket ψ (-x)
  have hf : MemLp f 2 volume := cook_free_time_memLp ha φ hc hs hcut x
  have hg : MemLp g 2 volume := cook_free_time_memLp ha ψ gc gs gcut (-x)
  have hi := hf.norm.integrable_sq
  have hj := hg.norm.integrable_sq
  refine ⟨hf.add hg, ?_⟩
  rw [← cook_free_time_mass ha φ hc hs hcut x, ← cook_free_time_mass ha ψ gc gs gcut (-x),
    ← integral_add hi hj, ← integral_const_mul]
  refine integral_mono (hf.add hg).norm.integrable_sq ((hi.add hj).const_mul 2) ?_
  intro t
  change ‖f t + g t‖ ^ 2 ≤ 2 * (‖f t‖ ^ 2 + ‖g t‖ ^ 2)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f t) (g t)) 2).trans
    (by nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)])

end Coelestis.AdvancedQuantum

end
