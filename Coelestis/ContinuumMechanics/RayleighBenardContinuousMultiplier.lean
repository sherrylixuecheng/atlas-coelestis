import Coelestis.ContinuumMechanics.RayleighBenardModeDecay
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# FL-20 · Continuous horizontal spectral evolution for the free–free layer

The horizontal covector is measured in angular wavenumber units. Index `n`
represents the vertical mode `n+1`. The first component of the two-component
fibre is normalized so that its modulus is the longitudinal velocity norm.
At nonzero horizontal frequency the vertical velocity is `s` times that
amplitude, where `s = ‖ξ‖/√a` and `a = ‖ξ‖² + ((n+1)π)²`. The
two amplitudes evolve by a complex matrix exponential. The transverse
velocity evolves separately by scalar heat. The zero horizontal frequency
has zero coupling in this multiplier.

An elementary quadratic energy estimate gives a uniform frequency bound.
Dominated convergence gives strong continuity for arbitrary spectral
initial data in the product of horizontal Lebesgue and vertical counting
measure. This construction is in spectral variables. Reconstruction of a
weak Boussinesq PDE solution is a separate step.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator Topology

namespace Coelestis.ContinuumMechanics

abbrev RayleighHorizontalFrequency := EuclideanSpace ℝ (Fin 2)
abbrev RayleighContinuousFrequency := RayleighHorizontalFrequency × ℕ
abbrev RayleighContinuousFibre := (Fin 2 → ℂ) × ℂ

/-- Squared total wavenumber. The first vertical mode has index zero. -/
noncomputable def rayleighContinuousA (q : RayleighContinuousFrequency) : ℝ :=
  ‖q.1‖ ^ 2 + (((q.2 : ℝ) + 1) * Real.pi) ^ 2

/-- The vertical component of a unit kinetic longitudinal mode. -/
noncomputable def rayleighContinuousS (q : RayleighContinuousFrequency) : ℝ :=
  ‖q.1‖ / Real.sqrt (rayleighContinuousA q)

/-- Longitudinal velocity and temperature generator in kinetic coordinates. -/
noncomputable def rayleighContinuousGenerator (Pr Ra : ℝ) (q : RayleighContinuousFrequency) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.ofReal (-(Pr * rayleighContinuousA q)),
     Complex.ofReal (Pr * Ra * rayleighContinuousS q);
     Complex.ofReal (rayleighContinuousS q), Complex.ofReal (-rayleighContinuousA q)]

/-- Actual matrix-exponential evolution and the separately decoupled transverse heat. -/
noncomputable def rayleighContinuousMultiplier (Pr Ra t : ℝ) (q : RayleighContinuousFrequency)
    (x : RayleighContinuousFibre) : RayleighContinuousFibre :=
  ((NormedSpace.exp (t • rayleighContinuousGenerator Pr Ra q)).mulVec x.1,
    Complex.ofReal (Real.exp (-(Pr * rayleighContinuousA q) * t)) * x.2)

/-- Product of horizontal Lebesgue and vertical counting measures. -/
noncomputable def rayleighContinuousSpectralMeasure : Measure RayleighContinuousFrequency :=
  (volume : Measure RayleighHorizontalFrequency).prod Measure.count

/-- Scalar heat in the vertical-constant transverse sector. -/
noncomputable def rayleighContinuousTransverseZero (Pr t : ℝ) (ξ : RayleighHorizontalFrequency)
    (x : ℂ) : ℂ :=
  Complex.ofReal (Real.exp (-(Pr * ‖ξ‖ ^ 2) * t)) * x

/-- The zero horizontal covector gives zero coupling, including at the fundamental mode. -/
theorem rayleigh_continuous_s_zero (n : ℕ) :
    rayleighContinuousS (0, n) = 0 := by
  simp [rayleighContinuousS]

private theorem rayleighContinuousA_pos (q : RayleighContinuousFrequency) :
    0 < rayleighContinuousA q := by
  unfold rayleighContinuousA
  positivity [Real.pi_pos]

private theorem rayleighContinuousS_bounds (q : RayleighContinuousFrequency) :
    0 ≤ rayleighContinuousS q ∧ rayleighContinuousS q ≤ 1 := by
  have ha := rayleighContinuousA_pos q
  have hRoot := Real.sqrt_pos.2 ha
  unfold rayleighContinuousS
  refine ⟨by positivity, (div_le_iff₀ hRoot).2 ?_⟩
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (by unfold rayleighContinuousA; exact le_add_of_nonneg_right (sq_nonneg _))

private theorem rayleighContinuousA_continuous : Continuous rayleighContinuousA := by
  have hn : Continuous (fun n : ℕ => (n : ℝ)) := continuous_of_discreteTopology
  unfold rayleighContinuousA
  exact (continuous_norm.comp continuous_fst).pow 2 |>.add
    (((hn.comp continuous_snd).add continuous_const).mul continuous_const |>.pow 2)

private theorem rayleighContinuousS_continuous : Continuous rayleighContinuousS := by
  exact (continuous_norm.comp continuous_fst).div rayleighContinuousA_continuous.sqrt
    (fun q => (Real.sqrt_pos.2 (rayleighContinuousA_pos q)).ne')

private theorem rayleighContinuousGenerator_continuous (Pr Ra : ℝ) :
    Continuous (rayleighContinuousGenerator Pr Ra) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp only [rayleighContinuousGenerator]
  · exact Complex.continuous_ofReal.comp (rayleighContinuousA_continuous.const_mul Pr).neg
  · exact Complex.continuous_ofReal.comp (rayleighContinuousS_continuous.const_mul (Pr * Ra))
  · exact Complex.continuous_ofReal.comp rayleighContinuousS_continuous
  · exact Complex.continuous_ofReal.comp rayleighContinuousA_continuous.neg

private theorem rayleighMatrixMulVec_continuous :
    Continuous (fun z : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) => z.1.mulVec z.2) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

/-- The constructed multiplier is jointly continuous in time, frequency and initial amplitude. -/
theorem rayleigh_continuous_multiplier_continuous (Pr Ra : ℝ) :
    Continuous (fun z : ℝ × (RayleighContinuousFrequency × RayleighContinuousFibre) =>
      rayleighContinuousMultiplier Pr Ra z.1 z.2.1 z.2.2) := by
  have hA := rayleighContinuousA_continuous.comp
    (continuous_fst.comp (continuous_snd : Continuous
      (Prod.snd : ℝ × (RayleighContinuousFrequency × RayleighContinuousFibre) → _)))
  have hG := (rayleighContinuousGenerator_continuous Pr Ra).comp
    (continuous_fst.comp (continuous_snd : Continuous
      (Prod.snd : ℝ × (RayleighContinuousFrequency × RayleighContinuousFibre) → _)))
  have hE := (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp (continuous_fst.smul hG)
  have hX : Continuous (fun z : ℝ × (RayleighContinuousFrequency × RayleighContinuousFibre) =>
      z.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hY : Continuous (fun z : ℝ × (RayleighContinuousFrequency × RayleighContinuousFibre) =>
      z.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (rayleighMatrixMulVec_continuous.comp (hE.prodMk hX)).prodMk
    ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((hA.const_mul Pr).neg.mul continuous_fst))).mul hY)

/-- The multiplier starts at the identity. -/
theorem rayleigh_continuous_multiplier_zero (Pr Ra : ℝ) (q : RayleighContinuousFrequency)
    (x : RayleighContinuousFibre) :
    rayleighContinuousMultiplier Pr Ra 0 q x = x := by
  simp [rayleighContinuousMultiplier]

/-- Matrix exponential and scalar heat both satisfy the semigroup identity. -/
theorem rayleigh_continuous_multiplier_add (Pr Ra t s : ℝ) (q : RayleighContinuousFrequency)
    (x : RayleighContinuousFibre) :
    rayleighContinuousMultiplier Pr Ra (t + s) q x =
      rayleighContinuousMultiplier Pr Ra t q (rayleighContinuousMultiplier Pr Ra s q x) := by
  let A := rayleighContinuousGenerator Pr Ra q
  have hComm : Commute (t • A) (s • A) := (Commute.refl A).smul_left t |>.smul_right s
  unfold rayleighContinuousMultiplier
  change ((NormedSpace.exp ((t + s) • A)).mulVec x.1, _) =
    ((NormedSpace.exp (t • A)).mulVec ((NormedSpace.exp (s • A)).mulVec x.1), _)
  rw [add_smul, Matrix.exp_add_of_commute _ _ hComm, Matrix.mulVec_mulVec]
  congr 1
  rw [mul_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]

/-- The two-component matrix exponential solves its kinetic modal differential equation. -/
theorem rayleigh_continuous_longitudinal_deriv (Pr Ra t : ℝ) (q : RayleighContinuousFrequency)
    (x : RayleighContinuousFibre) :
    HasDerivAt (fun u : ℝ => (rayleighContinuousMultiplier Pr Ra u q x).1)
      ((rayleighContinuousGenerator Pr Ra q).mulVec (rayleighContinuousMultiplier Pr Ra t q x).1)
      t := by
  let A := rayleighContinuousGenerator Pr Ra q
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 2 → ℂ) :=
    { toFun := fun M => M.mulVec x.1
      map_add' := fun M N => Matrix.add_mulVec M N x.1
      map_smul' := fun c M => Matrix.smul_mulVec c M x.1 }
  let T := L.toContinuousLinearMap
  have h := T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
  change HasDerivAt (fun u => (NormedSpace.exp (u • A)).mulVec x.1)
    ((A * NormedSpace.exp (t • A)).mulVec x.1) t at h
  rw [← Matrix.mulVec_mulVec] at h
  exact h

private noncomputable def rayleighFibreEnergy (z : Fin 2 → ℂ) : ℝ :=
  (z 0).re ^ 2 + (z 0).im ^ 2 + ((z 1).re ^ 2 + (z 1).im ^ 2)

private theorem rayleighFibreEnergy_eq (z : Fin 2 → ℂ) :
    rayleighFibreEnergy z = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [rayleighFibreEnergy, Complex.normSq_apply, pow_two]

private theorem rayleighModalEnergy_estimate (Pr Ra a s u v : ℝ)
    (hPr : 0 ≤ Pr) (ha : 0 ≤ a) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    2 * u * (-(Pr * a) * u + Pr * Ra * s * v) + 2 * v * (-a * v + s * u)
      ≤ |Pr * Ra + 1| * (u ^ 2 + v ^ 2) := by
  let p := (Pr * Ra + 1) * s
  have hp : |p| ≤ |Pr * Ra + 1| := by
    dsimp only [p]
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_right (abs_nonneg _) hs1
  have hUV : 2 * (|u| * |v|) ≤ u ^ 2 + v ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have hCross : 2 * p * u * v ≤ |Pr * Ra + 1| * (u ^ 2 + v ^ 2) := by
    calc
      _ = 2 * (p * (u * v)) := by ring
      _ ≤ 2 * |p * (u * v)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ = |p| * (2 * (|u| * |v|)) := by rw [abs_mul, abs_mul u v]; ring
      _ ≤ |p| * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left hUV (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hD₁ := mul_nonneg (mul_nonneg hPr ha) (sq_nonneg u)
  have hD₂ := mul_nonneg ha (sq_nonneg v)
  dsimp only [p] at hCross
  nlinarith

/-- A frequency-uniform bound for the forward multiplier in the fibre norm. -/
theorem rayleigh_continuous_multiplier_bound (Pr Ra t : ℝ) (hPr : 0 ≤ Pr) (ht : 0 ≤ t)
    (q : RayleighContinuousFrequency) (x : RayleighContinuousFibre) :
    ‖rayleighContinuousMultiplier Pr Ra t q x‖ ≤ 2 * Real.exp (|Pr * Ra + 1| * t) * ‖x‖ := by
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  let m := |Pr * Ra + 1|
  let W (r : ℝ) := (rayleighContinuousMultiplier Pr Ra r q x).1
  have ha : 0 < a := rayleighContinuousA_pos q
  have hs := rayleighContinuousS_bounds q
  have hW (r : ℝ) : HasDerivAt W ((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) r :=
    rayleigh_continuous_longitudinal_deriv Pr Ra r q x
  have hRe (r : ℝ) (i : Fin 2) : HasDerivAt (fun u => (W u i).re)
      (((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) i).re r := by
    let L := Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i)
    exact L.hasFDerivAt.comp_hasDerivAt r (hW r)
  have hIm (r : ℝ) (i : Fin 2) : HasDerivAt (fun u => (W u i).im)
      (((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) i).im r := by
    let L := Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i)
    exact L.hasFDerivAt.comp_hasDerivAt r (hW r)
  let V (r : ℝ) := rayleighFibreEnergy (W r)
  let V' (r : ℝ) :=
    let z := W r
    let y := (rayleighContinuousGenerator Pr Ra q).mulVec z
    2 * (z 0).re * (y 0).re + 2 * (z 0).im * (y 0).im +
      (2 * (z 1).re * (y 1).re + 2 * (z 1).im * (y 1).im)
  have hV (r : ℝ) : HasDerivAt V (V' r) r := by
    simpa only [V, V', rayleighFibreEnergy, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_def, Pi.pow_def] using
      (((hRe r 0).pow 2).add ((hIm r 0).pow 2)).add
        (((hRe r 1).pow 2).add ((hIm r 1).pow 2))
  have hIneq (r : ℝ) : V' r ≤ m * V r := by
    have hr := rayleighModalEnergy_estimate Pr Ra a s (W r 0).re (W r 1).re hPr ha.le hs.1 hs.2
    have hi := rayleighModalEnergy_estimate Pr Ra a s (W r 0).im (W r 1).im hPr ha.le hs.1 hs.2
    have hRow₀ :
        ((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) 0 =
          Complex.ofReal (-(Pr * a)) * W r 0 + Complex.ofReal (Pr * Ra * s) * W r 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    have hRow₁ :
        ((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) 1 =
          Complex.ofReal s * W r 0 + Complex.ofReal (-a) * W r 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    dsimp only [V', V, m, rayleighFibreEnergy]
    rw [hRow₀, hRow₁]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith
  have hE := decay_of_deriv_le V V' (-m)
    (continuous_iff_continuousAt.2 fun r => (hV r).continuousAt)
    (fun r _ => hV r) (fun r _ => by simpa only [neg_neg] using hIneq r) t ht
  simp only [neg_neg, V, rayleighFibreEnergy_eq, W, rayleigh_continuous_multiplier_zero] at hE
  let e := Real.exp (m * t)
  have he : 1 ≤ e := Real.one_le_exp (mul_nonneg (abs_nonneg _) ht)
  have hPart₀ : ‖x.1 0‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 0).trans (le_max_left _ _)
  have hPart₁ : ‖x.1 1‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 1).trans (le_max_left _ _)
  have hBoundEnergy :
      ‖(W t) 0‖ ^ 2 + ‖(W t) 1‖ ^ 2 ≤ (2 * e * ‖x‖) ^ 2 := by
    apply hE.trans
    calc
      _ ≤ (2 * ‖x‖ ^ 2) * e := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg x) |>.2 hPart₀,
          sq_le_sq₀ (norm_nonneg _) (norm_nonneg x) |>.2 hPart₁]
      _ ≤ (2 * ‖x‖ ^ 2) * (e * e) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) he) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (e * ‖x‖)]
  have hPos : 0 ≤ 2 * e * ‖x‖ := by positivity
  have hLong : ‖W t‖ ≤ 2 * e * ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg hPos).2
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) hPos).1
    fin_cases i
    · change ‖W t 0‖ ^ 2 ≤ _
      linarith [sq_nonneg ‖W t 1‖]
    · change ‖W t 1‖ ^ 2 ≤ _
      linarith [sq_nonneg ‖W t 0‖]
  have hHeat : ‖(rayleighContinuousMultiplier Pr Ra t q x).2‖ ≤ ‖x‖ := by
    change ‖Complex.ofReal (Real.exp (-(Pr * a) * t)) * x.2‖ ≤ ‖x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg x.2)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hPr ha.le)) ht))).trans (le_max_right _ _)
  change max ‖W t‖ ‖(rayleighContinuousMultiplier Pr Ra t q x).2‖ ≤ 2 * e * ‖x‖
  exact max_le hLong (hHeat.trans (le_mul_of_one_le_left (norm_nonneg x) (by linarith)))

set_option maxHeartbeats 350000 in
private theorem rayleigh_spectral_lift
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (F : ℝ≥0 → Ω → E) (f : Ω → E) (hf : MemLp f 2 μ)
    (m : ℝ) (hm : 0 ≤ m) (hMeas : ∀ t, AEStronglyMeasurable (F t) μ)
    (hUniform : ∀ t q, ‖F t q‖ ≤ 2 * Real.exp (m * (t : ℝ)) * ‖f q‖)
    (hPoint : ∀ q, Continuous (fun t => F t q)) :
    ∃ U : ℝ≥0 → Lp E 2 μ, Continuous U ∧ ∀ t, U t =ᵐ[μ] F t := by
  have hMem (t : ℝ≥0) : MemLp (F t) 2 μ := by
    refine (hf.const_smul (2 * Real.exp (m * (t : ℝ)))).mono (hMeas t) (.of_forall fun q => ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hUniform t q
  let U (t : ℝ≥0) := (hMem t).toLp (F t)
  refine ⟨U, ?_, fun t => (hMem t).coeFn_toLp⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s => (hMem s).toLp (F s)) (𝓝 t) (𝓝 ((hMem t).toLp (F t)))
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hMem (F t) (hMem t)).2
  let C : ℝ := 4 * Real.exp (m * ((t : ℝ) + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let b (q : Ω) := ‖C • f q‖ₑ ^ (2 : ℝ)
  have hB : (∫⁻ q, b q ∂μ) ≠ ∞ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (hf.const_smul C).eLpNorm_lt_top
    simpa [b] using h.ne
  have hClose : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) < (t : ℝ) + 1 := by
    have ht' : (t : ℝ) < (t : ℝ) + 1 := lt_add_of_pos_right _ zero_lt_one
    exact (continuous_subtypeVal.continuousAt (x := t)).eventually (gt_mem_nhds ht')
  have hBound : ∀ᶠ s : ℝ≥0 in 𝓝 t, ∀ᵐ q ∂μ,
      ‖F s q - F t q‖ₑ ^ (2 : ℝ) ≤ b q := by
    filter_upwards [hClose] with s hs
    refine .of_forall fun q => ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [eNorm_le_iff_norm_le, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    have he₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.le hm)
    have he₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show (t : ℝ) ≤ (t : ℝ) + 1 by linarith) hm)
    calc
      _ ≤ ‖F s q‖ + ‖F t q‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (m * (s : ℝ)) * ‖f q‖ + 2 * Real.exp (m * (t : ℝ)) * ‖f q‖ :=
        add_le_add (hUniform s q)
          (hUniform t q)
      _ ≤ _ := by
        dsimp only [C]
        nlinarith [mul_le_mul_of_nonneg_right he₁ (norm_nonneg (f q)),
          mul_le_mul_of_nonneg_right he₂ (norm_nonneg (f q))]
  have hDCT :
      Tendsto (fun s : ℝ≥0 => ∫⁻ q, ‖F s q - F t q‖ₑ ^ (2 : ℝ) ∂μ) (𝓝 t) (𝓝 0) := by
    have hT := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ)
      (F := fun s : ℝ≥0 => fun q => ‖F s q - F t q‖ₑ ^ (2 : ℝ)) (f := fun _ => 0) b
      (.of_forall fun s => ((hMeas s).sub (hMeas t)).eNorm.pow_const 2)
      hBound hB ?_
    · simpa using hT
    · refine .of_forall fun q => ?_
      have hCont : Continuous (fun s : ℝ≥0 => ‖F s q - F t q‖ₑ ^ (2 : ℝ)) :=
        ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp ((hPoint q).sub continuous_const))
      simpa [ContinuousAt, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        hCont.continuousAt (x := t)
  have hForm (s : ℝ≥0) :
      eLpNorm (F s - F t) 2 μ =
        (∫⁻ q, ‖F s q - F t q‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
    simpa only [ENNReal.toReal_ofNat, Pi.sub_apply] using
      (eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
        ((hMeas s).sub (hMeas t)))
  exact (tendsto_congr hForm).2 (by
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      hDCT.ennrpow_const (1 / 2 : ℝ))

private theorem rayleigh_joint_spectral_lift
    {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) (G : ℝ × (Ω × E) → E) (hG : Continuous G)
    (m : ℝ) (hm : 0 ≤ m) (f : Ω → E) (hf : MemLp f 2 μ)
    (hUniform : ∀ (t : ℝ≥0) (q : Ω) (x : E), ‖G ((t : ℝ), (q, x))‖ ≤
      2 * Real.exp (m * (t : ℝ)) * ‖x‖) :
    ∃ U : ℝ≥0 → Lp E 2 μ, Continuous U ∧ ∀ t : ℝ≥0,
      U t =ᵐ[μ] fun q => G ((t : ℝ), (q, f q)) := by
  let F (t : ℝ≥0) (q : Ω) := G ((t : ℝ), (q, f q))
  have hM (t : ℝ≥0) : AEStronglyMeasurable (F t) μ := by
    have hArgs : AEMeasurable (fun q : Ω => ((t : ℝ), (q, f q))) μ :=
      aemeasurable_const.prodMk (aemeasurable_id.prodMk hf.aemeasurable)
    have hGM : Measurable G := hG.measurable
    exact (hGM.comp_aemeasurable hArgs).aestronglyMeasurable
  have hC (q : Ω) : Continuous (fun t : ℝ≥0 => F t q) := by
    have hArgs : Continuous (fun t : ℝ≥0 => ((t : ℝ), (q, f q))) :=
      continuous_subtypeVal.prodMk continuous_const
    exact hG.comp hArgs
  exact rayleigh_spectral_lift μ F f hf m hm hM (fun t q => hUniform t q (f q)) hC

set_option maxHeartbeats 650000 in
/-- Arbitrary square-integrable spectral data have a strongly continuous
nonnegative-time evolution given almost everywhere by the constructed multiplier. -/
theorem rayleigh_continuous_spectral_evolution (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (hf : MemLp f 2 rayleighContinuousSpectralMeasure) :
    ∃ U : ℝ≥0 → Lp RayleighContinuousFibre 2 rayleighContinuousSpectralMeasure,
      Continuous U ∧ ∀ t : ℝ≥0, U t =ᵐ[rayleighContinuousSpectralMeasure]
        fun q => rayleighContinuousMultiplier Pr Ra (t : ℝ) q (f q) := by
  exact rayleigh_joint_spectral_lift
    (Ω := RayleighContinuousFrequency) (E := RayleighContinuousFibre)
    rayleighContinuousSpectralMeasure
    (fun z => rayleighContinuousMultiplier Pr Ra z.1 z.2.1 z.2.2)
    (rayleigh_continuous_multiplier_continuous Pr Ra)
    |Pr * Ra + 1| (abs_nonneg _) f hf
    (fun t q x => rayleigh_continuous_multiplier_bound Pr Ra t hPr t.coe_nonneg q x)

set_option maxHeartbeats 650000 in
/-- The vertical-constant transverse sector has a strongly continuous
horizontal heat evolution on arbitrary horizontal L² data. -/
theorem rayleigh_continuous_transverse_zero_evolution (Pr : ℝ) (hPr : 0 ≤ Pr)
    (f : RayleighHorizontalFrequency → ℂ) (hf : MemLp f 2 volume) :
    ∃ U : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency),
      Continuous U ∧ ∀ t : ℝ≥0, U t =ᵐ[volume]
        fun ξ => rayleighContinuousTransverseZero Pr (t : ℝ) ξ (f ξ) := by
  have hJoint : Continuous (fun z : ℝ × (RayleighHorizontalFrequency × ℂ) =>
      rayleighContinuousTransverseZero Pr z.1 z.2.1 z.2.2) := by
    have hNorm : Continuous (fun z : ℝ × (RayleighHorizontalFrequency × ℂ) => ‖z.2.1‖) :=
      continuous_norm.comp (continuous_fst.comp continuous_snd)
    have hTime : Continuous (fun z : ℝ × (RayleighHorizontalFrequency × ℂ) => z.1) :=
      continuous_fst
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((hNorm.pow 2).const_mul Pr |>.neg.mul hTime))).mul
        (continuous_snd.comp continuous_snd)
  refine rayleigh_joint_spectral_lift (Ω := RayleighHorizontalFrequency) (E := ℂ)
    volume (fun z => rayleighContinuousTransverseZero Pr z.1 z.2.1 z.2.2) hJoint
    0 (le_refl 0) f hf (fun t ξ z => ?_)
  have hHeat : ‖rayleighContinuousTransverseZero Pr (t : ℝ) ξ z‖ ≤ ‖z‖ := by
    unfold rayleighContinuousTransverseZero
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hPr (sq_nonneg _))) t.coe_nonneg))
  simpa using hHeat.trans (by linarith [norm_nonneg z] : ‖z‖ ≤ 2 * ‖z‖)

/-- The positive-mode spectral evolution in Mathlib's horizontal Fourier
convention, where the angular wavenumber is `(2π)η`. -/
theorem rayleigh_continuous_dual_spectral_evolution (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (hf : MemLp f 2 rayleighContinuousSpectralMeasure) :
    ∃ U : ℝ≥0 → Lp RayleighContinuousFibre 2 rayleighContinuousSpectralMeasure,
      Continuous U ∧ ∀ t : ℝ≥0, U t =ᵐ[rayleighContinuousSpectralMeasure]
        fun q => rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2) (f q) := by
  let Z := ℝ × (RayleighContinuousFrequency × RayleighContinuousFibre)
  let rescale (z : Z) : Z := (z.1, (((2 * Real.pi) • z.2.1.1, z.2.1.2), z.2.2))
  have hQ : Continuous (fun z : Z => z.2.1) := continuous_fst.comp continuous_snd
  have hF : Continuous (fun z : Z => z.2.2) := continuous_snd.comp continuous_snd
  have hXi : Continuous (fun z : Z => (2 * Real.pi) • z.2.1.1) :=
    (continuous_const : Continuous (fun _ : Z => 2 * Real.pi)).smul (continuous_fst.comp hQ)
  have hRescale : Continuous rescale :=
    continuous_fst.prodMk ((hXi.prodMk (continuous_snd.comp hQ)).prodMk hF)
  have hG := (rayleigh_continuous_multiplier_continuous Pr Ra).comp hRescale
  exact rayleigh_joint_spectral_lift
    (Ω := RayleighContinuousFrequency) (E := RayleighContinuousFibre)
    rayleighContinuousSpectralMeasure
    (fun z => rayleighContinuousMultiplier Pr Ra z.1 ((2 * Real.pi) • z.2.1.1, z.2.1.2) z.2.2)
    hG |Pr * Ra + 1| (abs_nonneg _) f hf
    (fun t q x => rayleigh_continuous_multiplier_bound Pr Ra t hPr t.coe_nonneg
      ((2 * Real.pi) • q.1, q.2) x)

end Coelestis.ContinuumMechanics
