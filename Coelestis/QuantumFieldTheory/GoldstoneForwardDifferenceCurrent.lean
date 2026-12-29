import Coelestis.QuantumFieldTheory.GoldstonePeriodicCurrentBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# QF-11 · A shrinking nearest-neighbor stencil supplies Ward symbol consistency

A forward spatial difference on a lattice of spacing `h` has symbol
`(exp(i h r) - 1)/(i h)` in a plane-wave sector of radius `r`. Its modulus
is at most `r` and, for `h r ≤ 1`, its deviation from `r` is at most
`h r²`. Hence a shrinking mesh provides the symbol control in the local
periodic-current Goldstone theorem.

Longitudinal flux contraction and the modulus bound also imply that the
per-mode excess energy times the charge amplitude is bounded by the defect
amplitude. Exact conservation of a charge with strict positive excess and
contractive flux would therefore force the charge overlap to vanish.

The flux and defect bounds, continuity equation, and phase compatibility
remain explicit hypotheses on site profiles. The results do not identify
the limiting spectrum with a relativistic vacuum state or a particle pole.
Physical context: Goldstone, Salam and Weinberg, Phys. Rev. 127, 965–970
(1962), §III, DOI 10.1103/PhysRev.127.965.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "Momentum" => EuclideanSpace ℝ (Fin 3)

/-- Inverse-shift multiplier for a nearest-neighbor plane-wave character. -/
noncomputable def goldstoneForwardDifferencePhase (h r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((h * r : ℝ) : ℂ))

/-- Coefficient of the forward difference in the spectral continuity equation. -/
noncomputable def goldstoneForwardDifferenceCoefficient (h : ℝ) : ℂ :=
  (Complex.I * (h : ℂ))⁻¹

/-- The nearest-neighbor symbol is contractive and has linear mesh error. -/
theorem goldstone_forward_difference_symbol_bounds
    (h r : ℝ) (hh : 0 < h) (hr : 0 ≤ r) :
    ‖goldstoneForwardDifferenceCoefficient h * (goldstoneForwardDifferencePhase h r - 1)‖ ≤ r ∧
      (h * r ≤ 1 →
        ‖goldstoneForwardDifferenceCoefficient h * (goldstoneForwardDifferencePhase h r - 1) -
          (r : ℂ)‖ ≤ h * r ^ 2) := by
  have hNormScale : ‖Complex.I * (h : ℂ)‖ = h := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hNormArg : ‖Complex.I * ((h * r : ℝ) : ℂ)‖ = h * r := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hh.le hr)]
  constructor
  · rw [goldstoneForwardDifferenceCoefficient, goldstoneForwardDifferencePhase, norm_mul,
      norm_inv, hNormScale]
    refine (mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le (x := h * r))
      (inv_nonneg.mpr hh.le)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh.le hr), ← mul_assoc,
      inv_mul_cancel₀ hh.ne', one_mul]
  · intro hSmall
    have hNonzero : Complex.I * (h : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
    have hRewrite :
        goldstoneForwardDifferenceCoefficient h * (goldstoneForwardDifferencePhase h r - 1) -
          (r : ℂ) = (Complex.I * (h : ℂ))⁻¹ *
            (goldstoneForwardDifferencePhase h r - 1 - Complex.I * ((h * r : ℝ) : ℂ)) := by
      simp only [goldstoneForwardDifferenceCoefficient, mul_sub, Complex.ofReal_mul,
        ← mul_assoc Complex.I (h : ℂ) (r : ℂ),
        ← mul_assoc (Complex.I * (h : ℂ))⁻¹ (Complex.I * (h : ℂ)) (r : ℂ),
        inv_mul_cancel₀ hNonzero, one_mul]
    have hTaylor : ‖goldstoneForwardDifferencePhase h r - 1 -
        Complex.I * ((h * r : ℝ) : ℂ)‖ ≤ (h * r) ^ 2 := by
      simpa only [goldstoneForwardDifferencePhase, hNormArg] using
        Complex.norm_exp_sub_one_sub_id_le (hNormArg.trans_le hSmall)
    rw [hRewrite, norm_mul, norm_inv, hNormScale]
    calc
      _ ≤ h⁻¹ * (h * r) ^ 2 := mul_le_mul_of_nonneg_left hTaylor (inv_nonneg.mpr hh.le)
      _ = _ := by field_simp [hh.ne'] <;> ring

/-- Any defect-free mode with positive excess and contractive flux must
have zero temporal charge overlap for the forward difference. -/
theorem goldstone_forward_difference_excess_charge_le_defect
    (h r ε : ℝ) (hh : 0 < h) (hr : 0 ≤ r) (hε : 0 ≤ ε) (q j d : ℂ)
    (hFlux : ‖j‖ ≤ ‖q‖)
    (hWard : ((ε + r : ℝ) : ℂ) * q =
      goldstoneForwardDifferenceCoefficient h * (goldstoneForwardDifferencePhase h r - 1) * j + d) :
    ε * ‖q‖ ≤ ‖d‖ := by
  have hs := (goldstone_forward_difference_symbol_bounds h r hh hr).1
  have hNorm :
      (ε + r) * ‖q‖ ≤ r * ‖q‖ + ‖d‖ := by
    calc
      _ = ‖((ε + r : ℝ) : ℂ) * q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hε hr)]
      _ = _ := congrArg norm hWard
      _ ≤ ‖goldstoneForwardDifferenceCoefficient h * (goldstoneForwardDifferencePhase h r - 1) * j‖
          + ‖d‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hFlux hr)) le_rfl
  linarith only [hNorm]


set_option maxHeartbeats 500000 in
/-- A shrinking nearest-neighbor mesh supplies periodic Ward symbol control
in a convergent nonzero momentum sector. -/
theorem goldstone_null_atom_of_forward_difference_current
    {ι X : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    (p : ℕ → Momentum) (pLimit : Momentum) (hp : Tendsto p atTop (𝓝 pLimit)) (hp0 : pLimit ≠ 0)
    (ε : ∀ n, ι n → ℝ≥0) (q a : ∀ n, ι n → ℂ)
    (T : ∀ n, Equiv.Perm (X n)) (w : ∀ n, X n → ℂ)
    (h : ℕ → ℝ) (hPositive : ∀ n, 0 < h n) (hMesh : Tendsto h atTop (𝓝 0))
    (density flux defect : ∀ n, ι n → X n → ℂ)
    (boundary : ∀ n, Finset (X n)) (η : ∀ n, ι n → ℝ) {b K M C D : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hExcess : ∀ n i, 0 < ε n i)
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (ε n i : ℝ) * ‖a n i‖ ^ 2) ≤ C)
    (hUnit : ∀ n x, ‖w n x‖ = 1)
    (hPhase : ∀ n x, w n ((T n).symm x) = goldstoneForwardDifferencePhase (h n) ‖p n‖ * w n x)
    (hCoherent : ∀ n i x, w n x * density n i x = q n i)
    (hFlux : ∀ n i x, ‖flux n i x‖ ≤ ‖density n i x‖)
    (hLocal : ∀ n i x, (((ε n i : ℝ) + ‖p n‖ : ℝ) : ℂ) * density n i x =
      goldstoneForwardDifferenceCoefficient (h n) * (flux n i (T n x) - flux n i x) + defect n i x)
    (hSupported : ∀ n i x, x ∉ boundary n → defect n i x = 0)
    (hDefect : ∀ n i x, x ∈ boundary n → ‖defect n i x‖ ≤ η n i)
    (hEnvelope : ∀ᶠ n in atTop, (∑ i, (η n i) ^ 2) ≤ D)
    (hThin : Tendsto (fun n => ((boundary n).card : ℝ) / Fintype.card (X n)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : FiniteMeasure (ℝ × Momentum)), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction (ℝ × Momentum) ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 *
          f ((ε (φ n) i : ℝ) + ‖p (φ n)‖, p (φ n)))
        atTop (𝓝 (∫ z, f z ∂(ν : Measure (ℝ × Momentum))))) ∧
      (ν : Measure (ℝ × Momentum)).real
          {z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} =
        (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} ∧
      b ^ 2 / K ≤ (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} := by
  have hNorm : Tendsto (fun n => ‖p n‖) atTop (𝓝 ‖pLimit‖) :=
    (continuous_norm.tendsto pLimit).comp hp
  have hSmall : ∀ᶠ n in atTop, h n * ‖p n‖ ≤ 1 := by
    have h := (hMesh.mul hNorm).eventually (ge_mem_nhds
      (show (0 : ℝ) * ‖pLimit‖ < 1 by simp))
    exact h
  have hScale : Tendsto (fun n => h n * ‖p n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hMesh.mul (hNorm.pow 2)
  have hSymbol : Tendsto (fun n =>
      ‖goldstoneForwardDifferenceCoefficient (h n) *
        (goldstoneForwardDifferencePhase (h n) ‖p n‖ - 1) - (‖p n‖ : ℂ)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hSmall.mono fun n hn => (goldstone_forward_difference_symbol_bounds (h n) ‖p n‖
        (hPositive n) (norm_nonneg _)).2 hn) hScale
  exact goldstone_null_atom_of_periodic_current p pLimit hp hp0 ε q a T w
    (fun n => goldstoneForwardDifferenceCoefficient (h n))
    (fun n => goldstoneForwardDifferencePhase (h n) ‖p n‖)
    density flux defect boundary η hb hK hExcess hPair hCharge hField hFieldMoment
    hUnit hPhase hCoherent hFlux hLocal hSupported hDefect hEnvelope hThin hSymbol

end Coelestis.QuantumFieldTheory
