import Coelestis.ContinuumMechanics.RayleighBenardContinuousMomentumAssembly

/-!
# FL-20 · Cartesian fields in the continuous horizontal layer

The normalized positive vertical modes give two horizontal cosine
velocities, a vertical sine velocity, a sine temperature, and a cosine
pressure. The horizontal polarizations and pressure are bounded Fourier
multipliers and preserve strong L² time continuity.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle
open scoped BigOperators ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Cartesian coefficients in the normalized positive sine/cosine convention.
The two horizontal velocities and pressure use cosines; vertical velocity
and temperature use sines. Horizontal Fourier derivatives use `2πη`. -/
noncomputable def rayleighContinuousPlateSymbols (Pr Ra : ℝ)
    (q : RayleighContinuousFrequency) : Fin 5 → Fin 3 → ℂ :=
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • q.1
  let z := ((q.2 : ℝ) + 1) * Real.pi
  let l := rayleighLongitudinalPolarization (ξ 0) (ξ 1) z
  let r := rayleighTransversePolarization (ξ 0) (ξ 1)
  let a := rayleighContinuousA (ξ, q.2)
  ![![-Complex.I * l.1, 0, Complex.I * r.1],
    ![-Complex.I * l.2.1, 0, Complex.I * r.2.1],
    ![l.2.2, 0, 0],
    ![0, 1, 0],
    ![0, -(Pr * Ra * z / a : ℝ), 0]]

private theorem rayleigh_bounded_scalar_multiplier
    (m : RayleighContinuousFrequency → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hNorm : ∀ q, ‖m q‖ ≤ C) :
    let K := Lp ℂ 2 rayleighContinuousSpectralMeasure
    ∃ L : K →L[ℂ] K, ∀ f : K, L f =ᵐ[rayleighContinuousSpectralMeasure] fun q => m q * f q := by
  let μ := rayleighContinuousSpectralMeasure
  let K := Lp ℂ 2 μ
  let p (f : K) (q : RayleighContinuousFrequency) := m q * f q
  have hp (f : K) : MemLp (p f) 2 μ := by
    refine ((Lp.memLp f).const_smul C).mono
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun q => ?_)
    change ‖m q * f q‖ ≤ ‖C • f q‖
    rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hNorm q) (norm_nonneg _)
  let P (f : K) : K := (hp f).toLp (p f)
  have hP (f : K) : P f =ᵐ[μ] p f := (hp f).coeFn_toLp
  let A : K →ₗ[ℂ] K :=
    { toFun := P
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hP (f + g), hP f, hP g, Lp.coeFn_add f g, Lp.coeFn_add (P f) (P g)]
          with q hLeft hF hG hSum hRight
        change P (f + g) q = (P f + P g) q
        rw [hLeft, hRight]
        change m q * (f + g) q = P f q + P g q
        rw [hF, hG, hSum]
        exact mul_add _ _ _
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hP (c • f), hP f, Lp.coeFn_smul c f, Lp.coeFn_smul c (P f)]
          with q hLeft hF hSmul hRight
        change P (c • f) q = (c • P f) q
        rw [hLeft, hRight]
        change m q * (c • f) q = c * P f q
        rw [hF, hSmul]
        change m q * (c * f q) = c * (m q * f q)
        ring }
  have hA (f : K) : ‖A f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP f] with q hq
    change ‖P f q‖ ≤ C * ‖f q‖
    rw [hq]
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hNorm q) (norm_nonneg _))
  exact ⟨A.mkContinuous C hA, hP⟩

private theorem rayleighContinuousPlateSymbols_measurable (Pr Ra : ℝ) (i : Fin 5) (j : Fin 3) :
    Measurable (fun q => rayleighContinuousPlateSymbols Pr Ra q i j) := by
  let ξ (q : RayleighContinuousFrequency) : RayleighHorizontalFrequency := (2 * Real.pi) • q.1
  let x (q : RayleighContinuousFrequency) := ξ q 0
  let y (q : RayleighContinuousFrequency) := ξ q 1
  let z (q : RayleighContinuousFrequency) := ((q.2 : ℝ) + 1) * Real.pi
  have hξ : Continuous ξ := by
    change Continuous (fun q : RayleighContinuousFrequency => (2 * Real.pi) • q.1)
    exact (continuous_const : Continuous (fun _ : RayleighContinuousFrequency => 2 * Real.pi)).smul continuous_fst
  have hCoord (i : Fin 2) : Continuous (fun ξ : RayleighHorizontalFrequency => ξ i) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i
  have hx : Measurable x := ((hCoord 0).comp hξ).measurable
  have hy : Measurable y := ((hCoord 1).comp hξ).measurable
  have hz : Measurable z := (measurable_of_countable (fun n : ℕ => ((n : ℝ) + 1) * Real.pi)).comp measurable_snd
  have hN : Measurable (fun q => ‖ξ q‖) := (continuous_norm.comp hξ).measurable
  have hk : Measurable (fun q => Real.sqrt (x q ^ 2 + y q ^ 2)) :=
    Real.continuous_sqrt.measurable.comp ((hx.pow_const 2).add (hy.pow_const 2))
  have hd : Measurable (fun q => Real.sqrt ((Real.sqrt (x q ^ 2 + y q ^ 2)) ^ 2 + z q ^ 2)) :=
    Real.continuous_sqrt.measurable.comp ((hk.pow_const 2).add (hz.pow_const 2))
  have hA : Measurable (fun q => rayleighContinuousA (ξ q, q.2)) := (hN.pow_const 2).add (hz.pow_const 2)
  have hlx := (((hz.mul hx).neg).div (hk.mul hd))
  have hly := (((hz.mul hy).neg).div (hk.mul hd))
  have hlz := hk.div hd
  have hrx := hy.neg.div hk
  have hry := hx.div hk
  have hp := ((hz.const_mul (Pr * Ra)).div hA).neg
  let lift (f : RayleighContinuousFrequency → ℝ) (hf : Measurable f) : Measurable (fun q => (f q : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf
  fin_cases i <;> fin_cases j
  · exact (lift _ hlx).const_mul _
  · exact measurable_const
  · exact (lift _ hrx).const_mul _
  · exact (lift _ hly).const_mul _
  · exact measurable_const
  · exact (lift _ hry).const_mul _
  · exact lift _ hlz
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact lift _ hp
  · exact measurable_const

private theorem rayleighContinuousPlateSymbols_bound (Pr Ra : ℝ) (q : RayleighContinuousFrequency)
    (i : Fin 5) (j : Fin 3) :
    ‖rayleighContinuousPlateSymbols Pr Ra q i j‖ ≤ max 1 (|Pr * Ra| / Real.pi) := by
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • q.1
  let x := ξ 0
  let y := ξ 1
  let z := ((q.2 : ℝ) + 1) * Real.pi
  let a := rayleighContinuousA (ξ, q.2)
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  have hz : Real.pi ≤ z := by
    dsimp [z]
    exact le_mul_of_one_le_left Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) q.2])
  have hzPos : 0 < z := Real.pi_pos.trans_le hz
  have ha : z ^ 2 ≤ a := by
    change z ^ 2 ≤ ‖ξ‖ ^ 2 + z ^ 2
    linarith [sq_nonneg ‖ξ‖]
  have hPressure : ‖((-(Pr * Ra * z / a : ℝ)) : ℂ)‖ ≤ |Pr * Ra| / Real.pi := by
    have haPos : 0 < a := (sq_pos_of_pos hzPos).trans_le ha
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hzPos, abs_of_pos haPos]
    have hKey : z / a ≤ 1 / Real.pi := by
      apply (div_le_div_iff₀ haPos Real.pi_pos).2
      simpa only [one_mul] using (mul_le_mul_of_nonneg_left hz hzPos.le).trans (by simpa [pow_two] using ha)
    calc
      _ = |Pr| * |Ra| * (z / a) := by rw [abs_mul]; ring
      _ ≤ |Pr| * |Ra| * (1 / Real.pi) := mul_le_mul_of_nonneg_left hKey (by positivity)
      _ = _ := by rw [abs_mul]; ring
  have hUnits : |l.1| ≤ 1 ∧ |l.2.1| ≤ 1 ∧ |l.2.2| ≤ 1 ∧ |r.1| ≤ 1 ∧ |r.2.1| ≤ 1 := by
    by_cases hxy : 0 < x ^ 2 + y ^ 2
    · obtain ⟨_, _, hl, hr, _⟩ := rayleigh_benard_solenoidal_polarizations x y z hxy
      change l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2 = 1 at hl
      change r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 = 1 at hr
      refine ⟨abs_le_one_iff_mul_self_le_one.mpr ?_, abs_le_one_iff_mul_self_le_one.mpr ?_, abs_le_one_iff_mul_self_le_one.mpr ?_,
        abs_le_one_iff_mul_self_le_one.mpr ?_, abs_le_one_iff_mul_self_le_one.mpr ?_⟩ <;>
        nlinarith [sq_nonneg l.1, sq_nonneg l.2.1, sq_nonneg l.2.2, sq_nonneg r.1, sq_nonneg r.2.1, sq_nonneg r.2.2]
    · have hZero : x ^ 2 + y ^ 2 = 0 := le_antisymm (le_of_not_gt hxy) (by positivity)
      simp [l, r, rayleighLongitudinalPolarization, rayleighTransversePolarization, hZero]
  obtain ⟨hlx, hly, hlz, hrx, hry⟩ := hUnits
  have hOne : (1 : ℝ) ≤ max 1 (|Pr * Ra| / Real.pi) := le_max_left _ _
  have hZero : (0 : ℝ) ≤ max 1 (|Pr * Ra| / Real.pi) := zero_le_one.trans hOne
  have hRe (r : ℝ) (hr : |r| ≤ 1) : ‖(r : ℂ)‖ ≤ max 1 (|Pr * Ra| / Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hr.trans hOne
  have hIm (r : ℝ) (hr : |r| ≤ 1) : ‖Complex.I * (r : ℂ)‖ ≤ max 1 (|Pr * Ra| / Real.pi) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hRe r hr
  have hNegIm (r : ℝ) (hr : |r| ≤ 1) : ‖-Complex.I * (r : ℂ)‖ ≤ max 1 (|Pr * Ra| / Real.pi) := by
    rw [neg_mul, norm_neg]
    exact hIm r hr
  have hZ : ‖(0 : ℂ)‖ ≤ max 1 (|Pr * Ra| / Real.pi) := by simp [hZero]
  have hO : ‖(1 : ℂ)‖ ≤ max 1 (|Pr * Ra| / Real.pi) := by simp [hOne]
  fin_cases i <;> fin_cases j
  · exact hNegIm _ hlx
  · exact hZ
  · exact hIm _ hrx
  · exact hNegIm _ hly
  · exact hZ
  · exact hIm _ hry
  · exact hRe _ hlz
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hO
  · exact hZ
  · exact hZ
  · exact hPressure.trans (le_max_right _ _)
  · exact hZ

/-- The bounded Cartesian polarization and pressure multipliers give
strongly continuous physical-horizontal trajectories in the five positive
vertical Cartesian coefficient spaces. -/
theorem rayleigh_continuous_positive_plate_reconstruction (Pr Ra : ℝ)
    (u : ℝ≥0 → Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ v : ℝ≥0 → Fin 5 → H, Continuous v ∧ ∀ t : ℝ≥0,
      ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 5),
        Fourier (v t i) ξ n = ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j *
          Fourier (u t j) ξ n := by
  let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let μ := rayleighContinuousSpectralMeasure
  let K := Lp ℂ 2 μ
  let C := max 1 (|Pr * Ra| / Real.pi)
  obtain ⟨B, hB⟩ := rayleigh_continuous_sequence_product_plancherel
  let G := Fourier.trans B
  have hG (x : H) : G x =ᵐ[μ] (fun q => Fourier x q.1 q.2) := hB (Fourier x)
  have hMultipliers (i : Fin 5) (j : Fin 3) :=
    rayleigh_bounded_scalar_multiplier (fun q => rayleighContinuousPlateSymbols Pr Ra q i j)
      (rayleighContinuousPlateSymbols_measurable Pr Ra i j) C (zero_le_one.trans (le_max_left _ _))
      (fun q => rayleighContinuousPlateSymbols_bound Pr Ra q i j)
  choose L hL using hMultipliers
  let W (t : ℝ≥0) (i : Fin 5) : K := L i 0 (G (u t 0)) + L i 1 (G (u t 1)) + L i 2 (G (u t 2))
  have hW (i : Fin 5) : Continuous fun t => W t i := by
    have hCont (j : Fin 3) : Continuous (fun t => L i j (G (u t j))) :=
      (L i j).continuous.comp (G.continuous.comp ((continuous_apply j).comp hu))
    exact ((hCont 0).add (hCont 1)).add (hCont 2)
  let v (t : ℝ≥0) (i : Fin 5) : H := G.symm (W t i)
  refine ⟨v, continuous_pi (fun i => G.symm.continuous.comp (hW i)), fun t => ?_⟩
  have hMode (i : Fin 5) : ∀ᵐ q ∂μ, Fourier (v t i) q.1 q.2 =
      ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra q i j * Fourier (u t j) q.1 q.2 := by
    let w (j : Fin 3) := L i j (G (u t j))
    have hv : G (v t i) = W t i := G.apply_symm_apply _
    have hTerm (j : Fin 3) : ∀ᵐ q ∂μ, w j q =
        rayleighContinuousPlateSymbols Pr Ra q i j * Fourier (u t j) q.1 q.2 := by
      filter_upwards [hL i j (G (u t j)), hG (u t j)] with q h₁ h₂
      exact h₁.trans (congrArg (fun s => rayleighContinuousPlateSymbols Pr Ra q i j * s) h₂)
    filter_upwards [hG (v t i), hTerm 0, hTerm 1, hTerm 2,
      Lp.coeFn_add (w 0 + w 1) (w 2), Lp.coeFn_add (w 0) (w 1)] with q hq h₀ h₁ h₂ hAdd hAdd'
    rw [← hq, hv]
    change (w 0 + w 1 + w 2) q = _
    rw [hAdd]
    change (w 0 + w 1) q + w 2 q = _
    rw [hAdd']
    change w 0 q + w 1 q + w 2 q = _
    rw [h₀, h₁, h₂, Fin.sum_univ_three, add_assoc]
  have hAll : ∀ᵐ q ∂μ, ∀ i : Fin 5, Fourier (v t i) q.1 q.2 =
      ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra q i j * Fourier (u t j) q.1 q.2 := ae_all_iff.2 hMode
  exact (Measure.ae_ae_of_ae_prod
    (μ := (volume : Measure RayleighHorizontalFrequency)) (ν := Measure.count) hAll).mono
      fun ξ hξ => Measure.ae_count_iff.1 hξ

private theorem rayleigh_positive_multiplier (m : RayleighContinuousFrequency → ℂ)
    (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C) (hNorm : ∀ q, ‖m q‖ ≤ C) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ L : H →L[ℂ] H, ∀ f : H, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ n : ℕ,
      F (L f) ξ n = m (ξ, n) * F f ξ n := by
  let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
  let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let μ := rayleighContinuousSpectralMeasure
  obtain ⟨B, hB⟩ := rayleigh_continuous_sequence_product_plancherel
  obtain ⟨A, hA⟩ := rayleigh_bounded_scalar_multiplier m hm C hC hNorm
  let G := F.trans B
  let L := G.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp G.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨L, fun f => ?_⟩
  have hG (x : H) : G x =ᵐ[μ] (fun q => F x q.1 q.2) := hB (F x)
  have hL : G (L f) = A (G f) := G.apply_symm_apply _
  have hFormula : ∀ᵐ q ∂μ, F (L f) q.1 q.2 = m q * F f q.1 q.2 := by
    filter_upwards [hG (L f), hG f, hA (G f)] with q hLf hF hAf
    rw [← hLf, hL, hAf, hF]
  exact (Measure.ae_ae_of_ae_prod
    (μ := (volume : Measure RayleighHorizontalFrequency)) (ν := Measure.count) hFormula).mono
      fun ξ hξ => Measure.ae_count_iff.1 hξ

/-- The two positive-mode velocity polarizations span the compatible
Cartesian velocity coefficients. The sine/cosine divergence constraint is
`i x U + i y V + z W = 0`. -/
theorem rayleigh_continuous_plate_polarization_inverse (x y z : ℝ)
    (hξ : 0 < x ^ 2 + y ^ 2) (U V W : ℂ)
    (hDiv : Complex.I * (x : ℂ) * U + Complex.I * (y : ℂ) * V + (z : ℂ) * W = 0) :
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let A := (l.1 : ℂ) * (Complex.I * U) + (l.2.1 : ℂ) * (Complex.I * V) + (l.2.2 : ℂ) * W
    let B := -Complex.I * ((r.1 : ℂ) * U + (r.2.1 : ℂ) * V)
    U = (-Complex.I * l.1) * A + (Complex.I * r.1) * B ∧
    V = (-Complex.I * l.2.1) * A + (Complex.I * r.2.1) * B ∧
    W = (l.2.2 : ℂ) * A := by
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  have hDiv' : (x : ℂ) * (Complex.I * U) + (y : ℂ) * (Complex.I * V) + (z : ℂ) * W = 0 := by
    linear_combination hDiv
  obtain ⟨hU, hV, hW⟩ := rayleigh_benard_solenoidal_coefficient_decomposition x y z hξ
    (Complex.I * U) (Complex.I * V) W hDiv'
  let A := (l.1 : ℂ) * (Complex.I * U) + (l.2.1 : ℂ) * (Complex.I * V) + (l.2.2 : ℂ) * W
  let B := -Complex.I * ((r.1 : ℂ) * U + (r.2.1 : ℂ) * V)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hTrans : (r.1 : ℂ) * (Complex.I * U) + (r.2.1 : ℂ) * (Complex.I * V) = -B := by
    dsimp [B]
    ring
  change Complex.I * U = (l.1 : ℂ) * A +
    (r.1 : ℂ) * ((r.1 : ℂ) * (Complex.I * U) + (r.2.1 : ℂ) * (Complex.I * V)) at hU
  change Complex.I * V = (l.2.1 : ℂ) * A +
    (r.2.1 : ℂ) * ((r.1 : ℂ) * (Complex.I * U) + (r.2.1 : ℂ) * (Complex.I * V)) at hV
  rw [hTrans] at hU hV
  change U = (-Complex.I * l.1) * A + (Complex.I * r.1) * B ∧
    V = (-Complex.I * l.2.1) * A + (Complex.I * r.2.1) * B ∧ W = (l.2.2 : ℂ) * A
  refine ⟨?_, ?_, hW⟩
  · linear_combination -Complex.I * hU + U * hI
  · linear_combination -Complex.I * hV + V * hI

set_option maxHeartbeats 1300000 in
/-- Every compatible positive-vertical Cartesian datum is attained at time
zero by the reconstructed coefficient trajectory. Compatibility is the
Fourier divergence constraint for horizontal cosine and vertical sine data. -/
theorem rayleigh_continuous_positive_cartesian_initial_value (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (w₀ : Fin 4 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hDiv : let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
      ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ n : ℕ,
        let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
        let z := ((n : ℝ) + 1) * Real.pi
        Complex.I * (ξ 0 : ℂ) * F (w₀ 0) η n + Complex.I * (ξ 1 : ℂ) * F (w₀ 1) η n +
          (z : ℂ) * F (w₀ 2) η n = 0) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ (u₀ : Fin 3 → H) (w : ℝ≥0 → Fin 5 → H), Continuous w ∧
      (∀ i : Fin 4, w 0 i.castSucc = w₀ i) ∧ ∀ t : ℝ≥0,
        ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 5),
          Fourier (w t i) η n = ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η, n) i j *
            rayleighPositiveUnpack
              (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
                (rayleighPositivePack (fun k => Fourier (u₀ k) η n))) j := by
  let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
  let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let μ : Measure RayleighHorizontalFrequency := volume
  let S (q : RayleighContinuousFrequency) := rayleighContinuousPlateSymbols Pr Ra q
  let C := max 1 (|Pr * Ra| / Real.pi)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hEntry (i : Fin 5) (j : Fin 3) : ∃ L : H →L[ℂ] H, ∀ f : H,
      ∀ᵐ η ∂μ, ∀ n : ℕ, F (L f) η n = star (S (η, n) i j) * F f η n := by
    let m : RayleighContinuousFrequency → ℂ := fun q => star (S q i j)
    have hMeas : Measurable m := Complex.continuous_conj.measurable.comp
      (rayleighContinuousPlateSymbols_measurable Pr Ra i j)
    have hNorm (q : RayleighContinuousFrequency) : ‖m q‖ ≤ C := by
      change ‖star (S q i j)‖ ≤ C
      rw [norm_star]
      exact rayleighContinuousPlateSymbols_bound Pr Ra q i j
    exact rayleigh_positive_multiplier m hMeas C hC hNorm
  choose L hL using hEntry
  let A : H := L 0 0 (w₀ 0) + L 1 0 (w₀ 1) + L 2 0 (w₀ 2)
  let B : H := L 0 2 (w₀ 0) + L 1 2 (w₀ 1)
  let u₀ : Fin 3 → H := ![A, w₀ 3, B]
  obtain ⟨u, hu, hu₀, hU⟩ := rayleigh_continuous_positive_coefficients_unpacked Pr Ra hPr u₀
  obtain ⟨w, hw, hW⟩ := rayleigh_continuous_positive_plate_reconstruction Pr Ra u hu
  have hW' (t : ℝ≥0) : ∀ᵐ η ∂μ, ∀ (n : ℕ) (i : Fin 5),
      F (w t i) η n = ∑ j : Fin 3, S (η, n) i j *
        rayleighPositiveUnpack (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
          (rayleighPositivePack (fun k => F (u₀ k) η n))) j := by
    filter_upwards [hW t, hU t] with η hWη hUη
    intro n i
    simpa only [hUη n] using hWη n i
  refine ⟨u₀, w, hw, ?_, hW'⟩
  have hAxis : ∀ᵐ η ∂μ, η ≠ 0 := by simp [μ, ae_iff, measure_singleton]
  intro i
  apply F.injective
  apply Lp.ext
  have hA₁ := Lp.coeFn_add (F (L 0 0 (w₀ 0) + L 1 0 (w₀ 1))) (F (L 2 0 (w₀ 2)))
  have hA₂ := Lp.coeFn_add (F (L 0 0 (w₀ 0))) (F (L 1 0 (w₀ 1)))
  have hB := Lp.coeFn_add (F (L 0 2 (w₀ 0))) (F (L 1 2 (w₀ 1)))
  filter_upwards [hW 0, hAxis, hDiv, hL 0 0 (w₀ 0), hL 1 0 (w₀ 1), hL 2 0 (w₀ 2),
    hL 0 2 (w₀ 0), hL 1 2 (w₀ 1), hA₁, hA₂, hB] with η hWη hη hDivη hL₀ hL₁ hL₂ hL₃ hL₄
      hAddA₁ hAddA₂ hAddB
  apply Subtype.ext
  funext n
  change F (w 0 i.castSucc) η n = F (w₀ i) η n
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
  let x := ξ 0
  let y := ξ 1
  let z := ((n : ℝ) + 1) * Real.pi
  have hξ : ξ ≠ 0 := smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hη
  have hXY : 0 < x ^ 2 + y ^ 2 := by
    have he : ‖ξ‖ ^ 2 = x ^ 2 + y ^ 2 := by
      simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq ξ
    rw [← he]
    exact sq_pos_of_pos (norm_pos_iff.mpr hξ)
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  let U := F (w₀ 0) η n
  let V := F (w₀ 1) η n
  let W := F (w₀ 2) η n
  have hCoeffs := rayleigh_continuous_plate_polarization_inverse x y z hXY U V W (hDivη n)
  have hFA : F A η n = (l.1 : ℂ) * (Complex.I * U) +
      (l.2.1 : ℂ) * (Complex.I * V) + (l.2.2 : ℂ) * W := by
    dsimp [A]
    rw [map_add, hAddA₁, Pi.add_apply, map_add, hAddA₂, Pi.add_apply]
    change F (L 0 0 (w₀ 0)) η n + F (L 1 0 (w₀ 1)) η n + F (L 2 0 (w₀ 2)) η n = _
    rw [hL₀ n, hL₁ n, hL₂ n]
    change star (-Complex.I * (l.1 : ℂ)) * U + star (-Complex.I * (l.2.1 : ℂ)) * V +
      star (l.2.2 : ℂ) * W = _
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    ring
  have hFB : F B η n = -Complex.I * ((r.1 : ℂ) * U + (r.2.1 : ℂ) * V) := by
    dsimp [B]
    rw [map_add, hAddB, Pi.add_apply]
    change F (L 0 2 (w₀ 0)) η n + F (L 1 2 (w₀ 1)) η n = _
    rw [hL₃ n, hL₄ n]
    change star (Complex.I * (r.1 : ℂ)) * U + star (Complex.I * (r.2.1 : ℂ)) * V = _
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hWη n i.castSucc, hu₀, Fin.sum_univ_three]
  fin_cases i
  · change (-Complex.I * l.1) * F A η n + 0 * F (w₀ 3) η n + (Complex.I * r.1) * F B η n = U
    rw [hFA, hFB, zero_mul, add_zero]
    exact hCoeffs.1.symm
  · change (-Complex.I * l.2.1) * F A η n + 0 * F (w₀ 3) η n + (Complex.I * r.2.1) * F B η n = V
    rw [hFA, hFB, zero_mul, add_zero]
    exact hCoeffs.2.1.symm
  · change (l.2.2 : ℂ) * F A η n + 0 * F (w₀ 3) η n + 0 * F B η n = W
    rw [hFA, zero_mul, add_zero, zero_mul, add_zero]
    exact hCoeffs.2.2.symm
  · change (0 : ℂ) * F A η n + 1 * F (w₀ 3) η n + 0 * F B η n = F (w₀ 3) η n
    simp

end Coelestis.ContinuumMechanics
