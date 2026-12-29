import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# AM-21 · Steady state and decay modes of the resonantly driven optical Bloch system

A two-level atom in a resonant rotating frame is modeled by the affine optical Bloch
equations with Rabi frequency `Ω`, spontaneous emission rate `Γ > 0`, and no pure
dephasing. The transverse decay rate is `Γ/2`. We use inversion `z = ρee - ρgg`
and the quadrature convention `y' = -Γ y/2 - Ω z`. The stationary equations are
solved by elimination. Expanding the determinant of the homogeneous part gives one
real root and an underdamped conjugate pair. Rationalizing the square root bounds the
difference between the sideband mode frequency and the Rabi frequency.

**Spectrum by quantum regression (AM-21.5–AM-21.7, appended 2026-12-25).** By the quantum
regression theorem the fluctuation correlations `(x, y, z)(τ) = ⟨δσᵢ(τ) δσ₋(0)⟩` obey the
homogeneous resonant Bloch equations for `τ > 0`; this is the hypothesis
`IsResonantBlochCorrelation` (it is the model's input, not derived from an operator master
equation here). From it we prove: the energy `‖x‖² + ‖y‖² + ‖z‖²` decays at least like
`exp (-Γ τ)`; the one-sided Fourier transforms `∫₀^∞ e^{iωτ} (·) dτ` exist and solve the resolvent
system `(s - M)(X, Y, Z) = (x 0, y 0, z 0)` with `s = -iω`; and in the underdamped regime every
such transform of a linear combination of correlations is a sum of three simple poles in `ω`, a
central line of half-width `Γ/2` at `ω = 0` and two sidebands of half-width `3Γ/4` at
`ω = ∓√(Ω² − Γ²/16)`, with residues independent of `ω` (the Mollow triplet structure).

**Incoherent spectrum with explicit weights (AM-21.8–AM-21.10, appended 2026-12-26).** The
starting values `(x, y, z)(0) = ⟨δσᵢ δσ₋⟩` are computed as traces against the steady-state density
matrix `(1 + y σ_y + z σ_z)/2` built from the stationary Bloch vector of AM-21.1. With these values
the transform of `⟨δσ₊(τ) δσ₋(0)⟩ = (x + i y)/2` has the explicit central coefficient
`Ω²/(2(Γ² + 2Ω²))` and conjugate sideband coefficients, which are nonzero for `Ω² > Γ²/16`.

Not covered: the derivation of quantum regression from the Lindblad master equation, the
strong-drive limit of the line weights (heights 1:3:1), detuned driving and pure dephasing.
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- Resonant Bloch equations on the Cartesian vector `(x, y, z)`. -/
def IsResonantBlochSteady (Γ Ω x y z : ℝ) : Prop :=
  -Γ / 2 * x = 0 ∧ -Γ / 2 * y - Ω * z = 0 ∧ Ω * y - Γ * (z + 1) = 0

/-- The radiatively damped resonant Bloch system has one stationary vector. -/
theorem resonant_bloch_steady_iff (Γ Ω x y z : ℝ) (hΓ : 0 < Γ) :
    IsResonantBlochSteady Γ Ω x y z ↔
      x = 0 ∧ y = 2 * Ω * Γ / (Γ ^ 2 + 2 * Ω ^ 2) ∧
        z = -Γ ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) := by
  have hden : 0 < Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨(mul_eq_zero.mp hx).resolve_left (by linarith), ?_, ?_⟩
    · apply (eq_div_iff hden.ne').2
      linear_combination -2 * Γ * hy + 2 * Ω * hz
    · apply (eq_div_iff hden.ne').2
      linear_combination -2 * Ω * hy - Γ * hz
  · rintro ⟨rfl, rfl, rfl⟩
    unfold IsResonantBlochSteady
    refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- The homogeneous Bloch generator, acting on complexified deviations from steady state. -/
noncomputable def resonantBlochGenerator (Γ Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-(Γ : ℂ) / 2, 0, 0;
    0, -(Γ : ℂ) / 2, -(Ω : ℂ);
    0, (Ω : ℂ), -(Γ : ℂ)]

/-- In the underdamped regime the characteristic roots are the central decay mode and
a conjugate pair with decay rate `3Γ/4` and angular frequency `√(Ω² − Γ²/16)`. -/
theorem resonant_bloch_modes (Γ Ω : ℝ) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (s : ℂ) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - resonantBlochGenerator Γ Ω).det = 0 ↔
      s = -(Γ : ℂ) / 2 ∨
      s = -(3 * (Γ : ℂ) / 4) + (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ) * Complex.I ∨
      s = -(3 * (Γ : ℂ) / 4) - (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ) * Complex.I := by
  let μ := (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ)
  have hμ : μ ^ 2 = (Ω : ℂ) ^ 2 - ((Γ : ℂ) / 4) ^ 2 := by
    dsimp [μ]
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hUnder.le)
  change _ ↔ s = _ ∨ s = _ + μ * Complex.I ∨ s = _ - μ * Complex.I
  have hdet :
      (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - resonantBlochGenerator Γ Ω).det =
        (s - (-(Γ : ℂ) / 2)) *
          ((s - (-(3 * (Γ : ℂ) / 4) + μ * Complex.I)) *
           (s - (-(3 * (Γ : ℂ) / 4) - μ * Complex.I))) := by
    rw [Matrix.det_fin_three]
    simp [resonantBlochGenerator]
    ring_nf
    simp [Complex.I_sq, hμ]
    ring
  rw [hdet, mul_eq_zero, mul_eq_zero]
  simp only [sub_eq_zero]

/-- For positive Rabi frequency in the underdamped regime, the Rabi frequency
overestimates the sideband mode frequency by at most `Γ²/(16 Ω)`. -/
theorem resonant_bloch_sideband_shift (Γ Ω : ℝ) (hΩ : 0 < Ω) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) :
    0 ≤ Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ∧
    Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ≤ Γ ^ 2 / (16 * Ω) := by
  let μ := Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2)
  have hμ : μ ^ 2 = Ω ^ 2 - (Γ / 4) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hUnder.le)
  have hμnonneg : 0 ≤ μ := Real.sqrt_nonneg _
  have hμle : μ ≤ Ω := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < μ + Ω by positivity), sq_nonneg (Γ / 4)]
  change 0 ≤ Ω - μ ∧ Ω - μ ≤ _
  refine ⟨sub_nonneg.mpr hμle, (le_div_iff₀ (by positivity)).2 ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hμle) hμnonneg]

-- ==== appended: R-LEDGER-E (Claude Opus 5.5 medium, 2026-12-25) ====

section QuantumRegression

open MeasureTheory Set Filter Topology Complex

/-- Quantum-regression hypothesis for the resonant Bloch model: the correlation vector
`(x, y, z)(τ)` obeys the homogeneous resonant Bloch equations for `τ > 0` and is
continuous at `τ = 0` from the right. -/
def IsResonantBlochCorrelation (Γ Ω : ℝ) (x y z : ℝ → ℂ) : Prop :=
  ContinuousWithinAt x (Ici 0) 0 ∧ ContinuousWithinAt y (Ici 0) 0 ∧
    ContinuousWithinAt z (Ici 0) 0 ∧
    ∀ t, 0 < t → HasDerivAt x (-(Γ : ℂ) / 2 * x t) t ∧
      HasDerivAt y (-(Γ : ℂ) / 2 * y t - Ω * z t) t ∧
      HasDerivAt z (Ω * y t - Γ * z t) t

lemma resonantBlochCorrelation_continuousOn {Γ Ω : ℝ} {x y z : ℝ → ℂ}
    (h : IsResonantBlochCorrelation Γ Ω x y z) :
    ContinuousOn x (Ici 0) ∧ ContinuousOn y (Ici 0) ∧ ContinuousOn z (Ici 0) := by
  obtain ⟨hx0, hy0, hz0, hd⟩ := h
  have key : ∀ f : ℝ → ℂ, ContinuousWithinAt f (Ici 0) 0 →
      (∀ t, 0 < t → ContinuousAt f t) → ContinuousOn f (Ici 0) := by
    intro f h0 ht t (htm : 0 ≤ t)
    rcases htm.eq_or_lt with rfl | hlt
    · exact h0
    · exact (ht t hlt).continuousWithinAt
  exact ⟨key x hx0 fun t ht => (hd t ht).1.continuousAt,
    key y hy0 fun t ht => (hd t ht).2.1.continuousAt,
    key z hz0 fun t ht => (hd t ht).2.2.continuousAt⟩

/-- Energy decay of the regression solution: `‖x‖² + ‖y‖² + ‖z‖²` decays at least like
`exp (-Γ τ)`. -/
theorem resonantBlochCorrelation_energy_le {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (h : IsResonantBlochCorrelation Γ Ω x y z) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖z t‖ ^ 2 ≤
      (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2) * Real.exp (-Γ * t) := by
  obtain ⟨hxc, hyc, hzc⟩ := resonantBlochCorrelation_continuousOn h
  obtain ⟨-, -, -, hd⟩ := h
  set E : ℝ → ℝ := fun t => ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖z t‖ ^ 2 with hE
  set F : ℝ → ℝ := fun t => Real.exp (Γ * t) * E t with hF
  have hEc : ContinuousOn E (Ici 0) :=
    ((hxc.norm.pow 2).add (hyc.norm.pow 2)).add (hzc.norm.pow 2)
  have hFc : ContinuousOn F (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hEc
  have hanti : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hFc
      (f' := fun t => Real.exp (Γ * t) * Γ * E t + Real.exp (Γ * t) *
        (2 * inner ℝ (x t) (-(Γ : ℂ) / 2 * x t) + 2 * inner ℝ (y t) (-(Γ : ℂ) / 2 * y t - Ω * z t) +
          2 * inner ℝ (z t) (Ω * y t - Γ * z t))) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨hx, hy, hz⟩ := hd s hs
      have hexp : HasDerivAt (fun t => Real.exp (Γ * t)) (Real.exp (Γ * s) * Γ) s := by
        simpa using ((hasDerivAt_id s).const_mul Γ).exp
      exact ((hexp.mul ((hx.norm_sq.add hy.norm_sq).add hz.norm_sq))).hasDerivWithinAt
    · intro s hs
      simp only [Complex.inner, hE]
      have hpos : 0 < Real.exp (Γ * s) := Real.exp_pos _
      have key : Γ * (‖x s‖ ^ 2 + ‖y s‖ ^ 2 + ‖z s‖ ^ 2) +
          (2 * ((-(Γ : ℂ) / 2 * x s) * (starRingEnd ℂ) (x s)).re +
            2 * ((-(Γ : ℂ) / 2 * y s - Ω * z s) * (starRingEnd ℂ) (y s)).re +
            2 * ((Ω * y s - Γ * z s) * (starRingEnd ℂ) (z s)).re) ≤ 0 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
          Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.div_re, Complex.div_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num
        nlinarith [sq_nonneg (z s).re, sq_nonneg (z s).im]
      nlinarith [mul_le_mul_of_nonneg_left key hpos.le]
  have h0 : F t ≤ F 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [hF, mul_zero, Real.exp_zero, one_mul] at h0
  have : E t = Real.exp (-Γ * t) * (Real.exp (Γ * t) * E t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  change E t ≤ E 0 * _
  rw [this, mul_comm (E 0)]
  exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le

lemma mollow_norm_le_of_sq_le_exp {a : ℂ} {E₀ Γ t : ℝ} (hE₀ : 0 ≤ E₀)
    (h : ‖a‖ ^ 2 ≤ E₀ * Real.exp (-Γ * t)) :
    ‖a‖ ≤ Real.sqrt E₀ * Real.exp (-(Γ / 2) * t) := by
  have hsq : (Real.sqrt E₀ * Real.exp (-(Γ / 2) * t)) ^ 2 = E₀ * Real.exp (-Γ * t) := by
    rw [mul_pow, Real.sq_sqrt hE₀, sq, ← Real.exp_add]
    ring_nf
  refine (pow_le_pow_iff_left₀ (norm_nonneg a) (by positivity) two_ne_zero).1 ?_
  rw [hsq]; exact h

/-- Each regression correlation is bounded by `√E₀ · exp (-Γ τ / 2)`. -/
lemma resonantBlochCorrelation_norm_le {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (h : IsResonantBlochCorrelation Γ Ω x y z) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ Real.sqrt (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2) * Real.exp (-(Γ / 2) * t) ∧
    ‖y t‖ ≤ Real.sqrt (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2) * Real.exp (-(Γ / 2) * t) ∧
    ‖z t‖ ≤ Real.sqrt (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2) * Real.exp (-(Γ / 2) * t) := by
  have hE := resonantBlochCorrelation_energy_le hΓ h ht
  have h0 : 0 ≤ ‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2 := by positivity
  have := sq_nonneg ‖x t‖; have := sq_nonneg ‖y t‖; have := sq_nonneg ‖z t‖
  exact ⟨mollow_norm_le_of_sq_le_exp h0 (by linarith), mollow_norm_le_of_sq_le_exp h0 (by linarith),
    mollow_norm_le_of_sq_le_exp h0 (by linarith)⟩

lemma mollow_norm_cexp_phase (ω t : ℝ) : ‖cexp (ω * I * t)‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma mollow_integrableOn_phase {f : ℝ → ℂ} {C b ω : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Ioi 0)) (hbound : ∀ t, 0 < t → ‖f t‖ ≤ C * Real.exp (-b * t)) :
    IntegrableOn (fun t : ℝ => cexp (ω * I * t) * f t) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => cexp (ω * I * t) * f t) (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hf
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).const_mul C)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [norm_mul, mollow_norm_cexp_phase, one_mul]
  exact hbound t ht

lemma mollow_tendsto_phase {f : ℝ → ℂ} {C b ω : ℝ} (hb : 0 < b)
    (hbound : ∀ t, 0 < t → ‖f t‖ ≤ C * Real.exp (-b * t)) :
    Tendsto (fun t : ℝ => cexp (ω * I * t) * f t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-b * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (-b * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hb) |>.congr fun t => by simp)
    simpa using this.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_mul, mollow_norm_cexp_phase, one_mul]
  exact hbound t ht

/-- Integration by parts for the one-sided Fourier transform. -/
lemma mollow_phase_integral_deriv {f f' : ℝ → ℂ} {ω : ℝ} (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hint : IntegrableOn (fun t : ℝ => cexp (ω * I * t) * f t) (Ioi 0))
    (hint' : IntegrableOn (fun t : ℝ => cexp (ω * I * t) * f' t) (Ioi 0))
    (hlim : Tendsto (fun t : ℝ => cexp (ω * I * t) * f t) atTop (𝓝 0)) :
    (ω * I) * (∫ t in Ioi (0:ℝ), cexp (ω * I * t) * f t) +
      ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * f' t = -f 0 := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => cexp (ω * I * t) * f t)
      ((ω * I) * (cexp (ω * I * t) * f t) + cexp (ω * I * t) * f' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℝ => (ω * I : ℂ) * (t : ℂ)) (ω * I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (ω * I : ℂ)
    have := (hlin.cexp).mul (hd t ht)
    convert this using 1; ring
  have hc : ContinuousWithinAt (fun t : ℝ => cexp (ω * I * t) * f t) (Ici 0) 0 :=
    ((Continuous.continuousAt (by fun_prop)).continuousWithinAt).mul hf0
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc hderiv
    ((hint.const_mul (ω * I)).add hint') hlim
  rw [integral_add (hint.const_mul _) hint', integral_const_mul] at this
  simpa using this

/-- **Resolvent form.** The one-sided Fourier transforms `X, Y, Z` of the regression correlations
solve `(s - M) (X, Y, Z) = (x 0, y 0, z 0)` with `s = -iω` and `M` the resonant Bloch generator. -/
theorem resonantBlochCorrelation_resolvent {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (h : IsResonantBlochCorrelation Γ Ω x y z) (ω : ℝ) :
    let X := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * x t
    let Y := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * y t
    let Z := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * z t
    ((Γ : ℂ) / 2 - ω * I) * X = x 0 ∧
      ((Γ : ℂ) / 2 - ω * I) * Y + Ω * Z = y 0 ∧
      -(Ω : ℂ) * Y + ((Γ : ℂ) - ω * I) * Z = z 0 := by
  intro X Y Z
  obtain ⟨hxc, hyc, hzc⟩ := resonantBlochCorrelation_continuousOn h
  have hb : 0 < Γ / 2 := by linarith
  set C := Real.sqrt (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2)
  have hbx : ∀ t, 0 < t → ‖x t‖ ≤ C * Real.exp (-(Γ / 2) * t) := fun t ht =>
    (resonantBlochCorrelation_norm_le hΓ h ht.le).1
  have hby : ∀ t, 0 < t → ‖y t‖ ≤ C * Real.exp (-(Γ / 2) * t) := fun t ht =>
    (resonantBlochCorrelation_norm_le hΓ h ht.le).2.1
  have hbz : ∀ t, 0 < t → ‖z t‖ ≤ C * Real.exp (-(Γ / 2) * t) := fun t ht =>
    (resonantBlochCorrelation_norm_le hΓ h ht.le).2.2
  have hIx := mollow_integrableOn_phase (ω := ω) hb (hxc.mono Ioi_subset_Ici_self) hbx
  have hIy := mollow_integrableOn_phase (ω := ω) hb (hyc.mono Ioi_subset_Ici_self) hby
  have hIz := mollow_integrableOn_phase (ω := ω) hb (hzc.mono Ioi_subset_Ici_self) hbz
  obtain ⟨hx0, hy0, hz0, hd⟩ := h
  -- x
  have ex := mollow_phase_integral_deriv (ω := ω) hx0 (fun t ht => (hd t ht).1) hIx
    (IntegrableOn.congr_fun (hIx.const_mul (-(Γ : ℂ) / 2)) (fun t _ => by ring) measurableSet_Ioi)
    (mollow_tendsto_phase hb hbx)
  have ex' : ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * (-(Γ : ℂ) / 2 * x t) = -(Γ : ℂ) / 2 * X := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  -- y
  have hy' : (fun t : ℝ => cexp (ω * I * t) * (-(Γ : ℂ) / 2 * y t - Ω * z t)) =
      fun t : ℝ => -(Γ : ℂ) / 2 * (cexp (ω * I * t) * y t) - Ω * (cexp (ω * I * t) * z t) := by
    funext t; ring
  have ey := mollow_phase_integral_deriv (ω := ω) hy0 (fun t ht => (hd t ht).2.1) hIy
    (by rw [hy']; exact (hIy.const_mul _).sub (hIz.const_mul _))
    (mollow_tendsto_phase hb hby)
  rw [hy', integral_sub (hIy.const_mul _) (hIz.const_mul _), integral_const_mul,
    integral_const_mul] at ey
  -- z
  have hz' : (fun t : ℝ => cexp (ω * I * t) * (Ω * y t - Γ * z t)) =
      fun t : ℝ => (Ω : ℂ) * (cexp (ω * I * t) * y t) - Γ * (cexp (ω * I * t) * z t) := by
    funext t; ring
  have ez := mollow_phase_integral_deriv (ω := ω) hz0 (fun t ht => (hd t ht).2.2) hIz
    (by rw [hz']; exact (hIy.const_mul _).sub (hIz.const_mul _))
    (mollow_tendsto_phase hb hbz)
  rw [hz', integral_sub (hIy.const_mul _) (hIz.const_mul _), integral_const_mul,
    integral_const_mul] at ez
  rw [ex'] at ex
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -ex
  · linear_combination -ey
  · linear_combination -ez

/-- **Mollow triplet structure.** In the underdamped regime every one-sided Fourier transform of a
linear combination of the regression correlations is a sum of three simple poles in `ω`: a
central line `A₀ / (Γ/2 - iω)` of half-width `Γ/2` and two sidebands at `ω = ∓μ`,
`μ = √(Ω² - Γ²/16)`, of half-width `3Γ/4`. The residues do not depend on `ω`. -/
theorem resonantBlochCorrelation_triplet {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (h : IsResonantBlochCorrelation Γ Ω x y z) (a b c : ℂ) :
    ∃ A₀ Ap Am : ℂ, ∀ ω : ℝ,
      ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * (a * x t + b * y t + c * z t) =
        A₀ / ((Γ : ℂ) / 2 - ω * I) +
        Ap / (3 * (Γ : ℂ) / 4 - (ω + Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) +
        Am / (3 * (Γ : ℂ) / 4 - (ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) := by
  set μ := Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) with hμdef
  have hμpos : 0 < μ := Real.sqrt_pos.2 (sub_pos.2 hUnder)
  have hμ : (μ : ℂ) ^ 2 = (Ω : ℂ) ^ 2 - ((Γ : ℂ) / 4) ^ 2 := by
    have := Real.sq_sqrt (sub_nonneg.2 hUnder.le)
    rw [← hμdef] at this
    exact_mod_cast this
  let N : ℂ → ℂ := fun s => b * ((s + Γ) * y 0 - Ω * z 0) + c * (Ω * y 0 + (s + Γ / 2) * z 0)
  let lp : ℂ := -(3 * (Γ : ℂ) / 4) + μ * I
  let lm : ℂ := -(3 * (Γ : ℂ) / 4) - μ * I
  have hμI : (2 * μ * I : ℂ) ≠ 0 := by
    have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
    simp [this, I_ne_zero]
  refine ⟨a * x 0, N lp / (2 * μ * I), -(N lm / (2 * μ * I)), fun ω => ?_⟩
  obtain ⟨eX, eY, eZ⟩ := resonantBlochCorrelation_resolvent hΓ h ω
  set X := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * x t
  set Y := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * y t
  set Z := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * z t
  obtain ⟨hxc, hyc, hzc⟩ := resonantBlochCorrelation_continuousOn h
  have hb : 0 < Γ / 2 := by linarith
  set C := Real.sqrt (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2)
  have hIx := mollow_integrableOn_phase (ω := ω) hb (hxc.mono Ioi_subset_Ici_self)
    (fun t ht => (resonantBlochCorrelation_norm_le hΓ h ht.le).1)
  have hIy := mollow_integrableOn_phase (ω := ω) hb (hyc.mono Ioi_subset_Ici_self)
    (fun t ht => (resonantBlochCorrelation_norm_le hΓ h ht.le).2.1)
  have hIz := mollow_integrableOn_phase (ω := ω) hb (hzc.mono Ioi_subset_Ici_self)
    (fun t ht => (resonantBlochCorrelation_norm_le hΓ h ht.le).2.2)
  have hsplit : ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * (a * x t + b * y t + c * z t) =
      a * X + b * Y + c * Z := by
    have : (fun t : ℝ => cexp (ω * I * t) * (a * x t + b * y t + c * z t)) =
        fun t : ℝ => a * (cexp (ω * I * t) * x t) + b * (cexp (ω * I * t) * y t) +
          c * (cexp (ω * I * t) * z t) := by funext t; ring
    rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul]
    all_goals first | exact hIx.const_mul a | exact hIy.const_mul b | exact hIz.const_mul c |
      exact (hIx.const_mul a).add (hIy.const_mul b)
  rw [hsplit]
  set p₀ : ℂ := (Γ : ℂ) / 2 - ω * I
  set p : ℂ := 3 * (Γ : ℂ) / 4 - ((ω + μ : ℝ) : ℂ) * I
  set q : ℂ := 3 * (Γ : ℂ) / 4 - ((ω - μ : ℝ) : ℂ) * I
  have hre : ∀ r : ℝ, 0 < r → ∀ u : ℝ, (r : ℂ) - u * I ≠ 0 := by
    intro r hr u hzero
    have := congrArg Complex.re hzero
    simp at this; linarith
  have hp₀ : p₀ ≠ 0 := by
    have := hre (Γ / 2) hb ω; simpa [p₀] using this
  have hp : p ≠ 0 := by
    have := hre (3 * Γ / 4) (by linarith) (ω + μ); simpa [p] using this
  have hq : q ≠ 0 := by
    have := hre (3 * Γ / 4) (by linarith) (ω - μ); simpa [q] using this
  have hD : p * q = ((Γ : ℂ) / 2 - ω * I) * ((Γ : ℂ) - ω * I) + (Ω : ℂ) ^ 2 := by
    simp only [p, q]; push_cast
    linear_combination (-(μ : ℂ) ^ 2) * I_sq + hμ
  have hX : X = x 0 / p₀ := by rw [eq_div_iff hp₀, mul_comm]; exact eX
  have hY : Y * (p * q) = ((-(ω * I) + Γ) * y 0 - Ω * z 0) := by
    rw [hD]; linear_combination ((Γ : ℂ) - ω * I) * eY - (Ω : ℂ) * eZ
  have hZ : Z * (p * q) = (Ω * y 0 + (-(ω * I) + Γ / 2) * z 0) := by
    rw [hD]; linear_combination (Ω : ℂ) * eY + ((Γ : ℂ) / 2 - ω * I) * eZ
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hYd : Y = ((-(ω * I) + Γ) * y 0 - Ω * z 0) / (p * q) := by
    rw [eq_div_iff hpq]; exact hY
  have hZd : Z = (Ω * y 0 + (-(ω * I) + Γ / 2) * z 0) / (p * q) := by
    rw [eq_div_iff hpq]; exact hZ
  rw [hX, hYd, hZd]
  simp only [N, lp, lm]
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  field_simp
  simp only [p, q, p₀]; push_cast
  ring

end QuantumRegression

-- ==== appended: R-AM21 (Claude Opus 5.5 medium, 2026-12-26) ====

section IncoherentSpectrum

open MeasureTheory Set Complex

/-- Pauli matrix `σₓ` in the basis `(e, g)` (index 0 is the excited state). -/
noncomputable def mollowSigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y = -i (σ₊ - σ₋)` in the basis `(e, g)`. -/
noncomputable def mollowSigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Pauli matrix `σ_z = |e⟩⟨e| - |g⟩⟨g|`. -/
noncomputable def mollowSigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Lowering operator `σ₋ = |g⟩⟨e|`. -/
noncomputable def mollowSigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Density matrix `(1 + x σₓ + y σ_y + z σ_z) / 2` with Bloch vector `(x, y, z)`. -/
noncomputable def blochDensity (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (x : ℂ) • mollowSigmaX + (y : ℂ) • mollowSigmaY + (z : ℂ) • mollowSigmaZ)

/-- Equal-time fluctuation correlation `⟨δA δσ₋⟩ = tr (ρ A σ₋) - tr (ρ A) tr (ρ σ₋)`. -/
noncomputable def blochFluctuation (x y z : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (blochDensity x y z * A * mollowSigmaMinus).trace -
    (blochDensity x y z * A).trace * (blochDensity x y z * mollowSigmaMinus).trace

/-- Central-line coefficient `Ω² / (2 (Γ² + 2Ω²))` of the incoherent spectrum. -/
noncomputable def mollowCentralCoeff (Γ Ω : ℝ) : ℝ := Ω ^ 2 / (2 * (Γ ^ 2 + 2 * Ω ^ 2))

/-- Real part `Ω² (2Ω² - Γ²) / (4 (Γ² + 2Ω²)²)` of the sideband coefficients. -/
noncomputable def mollowSidebandRe (Γ Ω : ℝ) : ℝ :=
  Ω ^ 2 * (2 * Ω ^ 2 - Γ ^ 2) / (4 * (Γ ^ 2 + 2 * Ω ^ 2) ^ 2)

/-- Imaginary part `Ω² Γ (10Ω² - Γ²) / (16 (Γ² + 2Ω²)² μ)` of the sideband coefficients,
`μ = √(Ω² - Γ²/16)`. -/
noncomputable def mollowSidebandIm (Γ Ω : ℝ) : ℝ :=
  Ω ^ 2 * Γ * (10 * Ω ^ 2 - Γ ^ 2) /
    (16 * (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 * Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2))

/-- Fluctuation correlations of a general Bloch state. -/
lemma blochFluctuation_formulas (x y z : ℝ) :
    blochFluctuation x y z mollowSigmaX = (1 + z) / 2 - x * (x - I * y) / 2 ∧
    blochFluctuation x y z mollowSigmaY = -I * (1 + z) / 2 - y * (x - I * y) / 2 ∧
    blochFluctuation x y z mollowSigmaZ = -(1 + z) * (x - I * y) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [blochFluctuation, blochDensity, mollowSigmaX, mollowSigmaY, mollowSigmaZ,
      mollowSigmaMinus, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.isValue, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring

/-- **Initial correlations from the steady state.** For the stationary Bloch vector of
AM-21.1, the equal-time fluctuation correlations `⟨δσᵢ δσ₋⟩` are
`Ω²/D`, `-i Ω² (2Ω² - Γ²)/D²` and `2 i Ω³ Γ / D²`, with `D = Γ² + 2Ω²`. -/
theorem mollow_initial_correlations {Γ Ω xs ys zs : ℝ} (hΓ : 0 < Γ)
    (hs : IsResonantBlochSteady Γ Ω xs ys zs) :
    blochFluctuation xs ys zs mollowSigmaX = ((Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) : ℝ) : ℂ) ∧
    blochFluctuation xs ys zs mollowSigmaY =
      -I * ((Ω ^ 2 * (2 * Ω ^ 2 - Γ ^ 2) / (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 : ℝ) : ℂ) ∧
    blochFluctuation xs ys zs mollowSigmaZ =
      I * ((2 * Ω ^ 3 * Γ / (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨rfl, rfl, rfl⟩ := (resonant_bloch_steady_iff Γ Ω xs ys zs hΓ).1 hs
  obtain ⟨hX, hY, hZ⟩ := blochFluctuation_formulas 0 (2 * Ω * Γ / (Γ ^ 2 + 2 * Ω ^ 2))
    (-Γ ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2))
  have hD : (Γ ^ 2 + 2 * Ω ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Γ ^ 2 + 2 * Ω ^ 2 ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]; push_cast; field_simp; ring
  · rw [hY]; push_cast; field_simp; ring_nf
  · rw [hZ]; push_cast; field_simp; ring

/-- **Incoherent Mollow spectrum with explicit coefficients.** If the regression correlations
start at the steady-state fluctuation values, the one-sided transform of
`⟨δσ₊(τ) δσ₋(0)⟩ = (x + i y) / 2` is the central line `A₀ / (Γ/2 - iω)` with `A₀ = Ω²/(2D)` plus
two sidebands with conjugate coefficients `R ∓ i J` (`mollowSidebandRe`, `mollowSidebandIm`). -/
theorem mollow_incoherent_spectrum {Γ Ω xs ys zs : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (h : IsResonantBlochCorrelation Γ Ω x y z)
    (hs : IsResonantBlochSteady Γ Ω xs ys zs)
    (hx0 : x 0 = blochFluctuation xs ys zs mollowSigmaX)
    (hy0 : y 0 = blochFluctuation xs ys zs mollowSigmaY)
    (hz0 : z 0 = blochFluctuation xs ys zs mollowSigmaZ) (ω : ℝ) :
    ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * ((x t + I * y t) / 2) =
      (mollowCentralCoeff Γ Ω : ℂ) / ((Γ : ℂ) / 2 - ω * I) +
      ((mollowSidebandRe Γ Ω : ℂ) - I * mollowSidebandIm Γ Ω) /
        (3 * (Γ : ℂ) / 4 - (ω + Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) +
      ((mollowSidebandRe Γ Ω : ℂ) + I * mollowSidebandIm Γ Ω) /
        (3 * (Γ : ℂ) / 4 - (ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) := by
  obtain ⟨cx, cy, cz⟩ := mollow_initial_correlations hΓ hs
  rw [cx] at hx0; rw [cy] at hy0; rw [cz] at hz0
  set μ := Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) with hμdef
  have hμpos : 0 < μ := Real.sqrt_pos.2 (sub_pos.2 hUnder)
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hμ : (μ : ℂ) ^ 2 = (Ω : ℂ) ^ 2 - ((Γ : ℂ) / 4) ^ 2 := by
    have := Real.sq_sqrt (sub_nonneg.2 hUnder.le)
    rw [← hμdef] at this
    exact_mod_cast this
  have hDr : 0 < Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  have hD : (Γ ^ 2 + 2 * Ω ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hDr.ne'
  obtain ⟨eX, eY, eZ⟩ := resonantBlochCorrelation_resolvent hΓ h ω
  set X := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * x t
  set Y := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * y t
  obtain ⟨hxc, hyc, -⟩ := resonantBlochCorrelation_continuousOn h
  have hb : 0 < Γ / 2 := by linarith
  have hIx := mollow_integrableOn_phase (ω := ω) hb (hxc.mono Ioi_subset_Ici_self)
    (fun t ht => (resonantBlochCorrelation_norm_le hΓ h ht.le).1)
  have hIy := mollow_integrableOn_phase (ω := ω) hb (hyc.mono Ioi_subset_Ici_self)
    (fun t ht => (resonantBlochCorrelation_norm_le hΓ h ht.le).2.1)
  have hsplit : ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * ((x t + I * y t) / 2) =
      1 / 2 * X + I / 2 * Y := by
    have : (fun t : ℝ => cexp (ω * I * t) * ((x t + I * y t) / 2)) =
        fun t : ℝ => 1 / 2 * (cexp (ω * I * t) * x t) + I / 2 * (cexp (ω * I * t) * y t) := by
      funext t; ring
    rw [this, integral_add (hIx.const_mul _) (hIy.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hsplit]
  set p₀ : ℂ := (Γ : ℂ) / 2 - ω * I
  set p : ℂ := 3 * (Γ : ℂ) / 4 - ((ω + μ : ℝ) : ℂ) * I
  set q : ℂ := 3 * (Γ : ℂ) / 4 - ((ω - μ : ℝ) : ℂ) * I
  have hre : ∀ r : ℝ, 0 < r → ∀ u : ℝ, (r : ℂ) - u * I ≠ 0 := by
    intro r hr u hzero
    have := congrArg Complex.re hzero
    simp at this; linarith
  have hp₀ : p₀ ≠ 0 := by
    have := hre (Γ / 2) hb ω; simpa [p₀] using this
  have hp : p ≠ 0 := by
    have := hre (3 * Γ / 4) (by linarith) (ω + μ); simpa [p] using this
  have hq : q ≠ 0 := by
    have := hre (3 * Γ / 4) (by linarith) (ω - μ); simpa [q] using this
  have hpq : p * q = ((Γ : ℂ) / 2 - ω * I) * ((Γ : ℂ) - ω * I) + (Ω : ℂ) ^ 2 := by
    simp only [p, q]; push_cast
    linear_combination (-(μ : ℂ) ^ 2) * I_sq + hμ
  have hYpq : Y * (p * q) = (((Γ : ℂ) - ω * I) * y 0 - Ω * z 0) := by
    rw [hpq]; linear_combination ((Γ : ℂ) - ω * I) * eY - (Ω : ℂ) * eZ
  -- central line
  have hXc : 1 / 2 * X = (mollowCentralCoeff Γ Ω : ℂ) / p₀ := by
    rw [eq_div_iff hp₀]
    have hc : (mollowCentralCoeff Γ Ω : ℂ) = x 0 / 2 := by
      rw [hx0, mollowCentralCoeff]; push_cast; field_simp
    rw [hc]; linear_combination eX / 2
  -- sidebands
  set Yr : ℂ := ((Ω ^ 2 * (2 * Ω ^ 2 - Γ ^ 2) / (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 : ℝ) : ℂ)
  set Zr : ℂ := ((2 * Ω ^ 3 * Γ / (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 : ℝ) : ℂ)
  have hRe : (mollowSidebandRe Γ Ω : ℂ) = Yr / 4 := by
    simp only [Yr, mollowSidebandRe]; push_cast; field_simp
  have hIm : (mollowSidebandIm Γ Ω : ℂ) * μ = Γ * Yr / 16 + Ω * Zr / 4 := by
    simp only [Yr, Zr, mollowSidebandIm]; rw [← hμdef]; push_cast; field_simp; ring
  have key : ((mollowSidebandRe Γ Ω : ℂ) - I * mollowSidebandIm Γ Ω) * q +
      p * ((mollowSidebandRe Γ Ω : ℂ) + I * mollowSidebandIm Γ Ω) =
      I / 2 * (((Γ : ℂ) - ω * I) * y 0 - Ω * z 0) := by
    rw [hy0, hz0]
    simp only [p, q]; push_cast
    linear_combination (-2 * (mollowSidebandIm Γ Ω : ℂ) * μ +
        (((Γ : ℂ) - ω * I) * Yr + Ω * Zr) / 2) * I_sq +
      (3 * (Γ : ℂ) / 2 - 2 * ω * I) * hRe + 2 * hIm
  rw [add_assoc, hXc]
  congr 1
  rw [div_add_div _ _ hp hq, eq_div_iff (mul_ne_zero hp hq)]
  linear_combination I / 2 * hYpq - key

/-- **Nonzero sidebands.** In the underdamped (strong-drive) regime `Ω² > Γ²/16` the central
coefficient is positive and both sideband coefficients `R ∓ i J` are nonzero. -/
theorem mollow_sideband_coeff_ne_zero {Γ Ω : ℝ} (hΓ : 0 < Γ) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) :
    0 < mollowCentralCoeff Γ Ω ∧
      ((mollowSidebandRe Γ Ω : ℂ) - I * mollowSidebandIm Γ Ω) ≠ 0 ∧
      ((mollowSidebandRe Γ Ω : ℂ) + I * mollowSidebandIm Γ Ω) ≠ 0 := by
  have hΩ2 : 0 < Ω ^ 2 := lt_of_le_of_lt (sq_nonneg _) hUnder
  have hD : 0 < Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  have hμpos : 0 < Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hUnder)
  have hnot : ¬ (mollowSidebandRe Γ Ω = 0 ∧ mollowSidebandIm Γ Ω = 0) := by
    rintro ⟨hR, hJ⟩
    rw [mollowSidebandRe, div_eq_zero_iff] at hR
    rw [mollowSidebandIm, div_eq_zero_iff] at hJ
    have hR' : 2 * Ω ^ 2 - Γ ^ 2 = 0 := by
      rcases hR with hR | hR
      · rcases mul_eq_zero.1 hR with h1 | h1
        · exact absurd h1 hΩ2.ne'
        · exact h1
      · exact absurd hR (by positivity)
    have hJ' : 10 * Ω ^ 2 - Γ ^ 2 = 0 := by
      rcases hJ with hJ | hJ
      · rcases mul_eq_zero.1 hJ with h1 | h1
        · rcases mul_eq_zero.1 h1 with h2 | h2
          · exact absurd h2 hΩ2.ne'
          · exact absurd h2 hΓ.ne'
        · exact h1
      · exact absurd hJ (by positivity)
    nlinarith
  refine ⟨by unfold mollowCentralCoeff; positivity, ?_, ?_⟩ <;>
  · intro h0
    apply hnot
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    exact ⟨h1, h2⟩

end IncoherentSpectrum

end Coelestis.AMOPhysics
