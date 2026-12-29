import Coelestis.ContinuumMechanics.RayleighBenardContinuousAssembly
import Coelestis.ContinuumMechanics.RayleighBenardVerticalCoefficientParity

/-!
# FL-20 · Continuous horizontal and bounded vertical reconstruction

The normalized sine or cosine expansion and horizontal Plancherel inverse
produce actual strongly continuous L² trajectories on the plane times the
reflected vertical circle. The signed Fourier coefficients of the odd and
even vertical extensions are specified for every time and almost every
horizontal frequency.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory AddCircle
open scoped ENNReal NNReal lp

namespace Coelestis.ContinuumMechanics

private theorem rayleigh_continuous_vertical_reconstruction
    (E : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] (ℓ²(ℤ, ℂ)))
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ) = E (Fourier (u t) ξ) := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
  obtain ⟨M, hM⟩ := rayleigh_continuous_mixed_plancherel 2
  let e := E.toContinuousLinearMap
  let V := e.compLpL 2 (volume : Measure RayleighHorizontalFrequency)
  let v (t : ℝ≥0) : Physical := M.symm (V (Fourier (u t)))
  refine ⟨v, M.symm.continuous.comp (V.continuous.comp (Fourier.continuous.comp hu)), ?_⟩
  intro t
  filter_upwards [hM (v t), e.coeFn_compLpL (Fourier (u t))] with ξ hMξ hEξ
  have hSpectral : M (v t) = V (Fourier (u t)) := M.apply_symm_apply _
  change M (v t) ξ = _ at hMξ
  change V (Fourier (u t)) ξ = E (Fourier (u t) ξ) at hEξ
  rw [← hMξ, hSpectral, hEξ]

/-- Turn any strongly continuous positive sine-coefficient trajectory into
physical horizontal/vertical fields on the doubled interval. The mixed
Fourier coefficients are exactly those of the normalized odd extension. -/
theorem rayleigh_continuous_odd_vertical_reconstruction
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = (-Complex.I * ρ) * Fourier (u t) ξ n ∧
        c (-((n : ℤ) + 1)) = (Complex.I * ρ) * Fourier (u t) ξ n := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨E, hE, _⟩ := rayleigh_vertical_sine_coefficient_isometry
  obtain ⟨v, hV, hCoeff⟩ := rayleigh_continuous_vertical_reconstruction E u hu
  refine ⟨v, hV, fun t => ?_⟩
  filter_upwards [hCoeff t] with ξ hξ
  dsimp only
  rw [hξ]
  exact hE _

/-- Turn any strongly continuous cosine-coefficient trajectory into
physical horizontal/vertical fields on the doubled interval. The mixed
Fourier coefficients are exactly those of the normalized even extension. -/
theorem rayleigh_continuous_even_vertical_reconstruction
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = Fourier (u t) ξ 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = ρ * Fourier (u t) ξ (n + 1) ∧
        c (-((n : ℤ) + 1)) = ρ * Fourier (u t) ξ (n + 1) := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨E, hE, _⟩ := rayleigh_vertical_cosine_coefficient_isometry
  obtain ⟨v, hV, hCoeff⟩ := rayleigh_continuous_vertical_reconstruction E u hu
  refine ⟨v, hV, fun t => ?_⟩
  filter_upwards [hCoeff t] with ξ hξ
  dsimp only
  rw [hξ]
  exact hE _

private noncomputable def positiveCosineShift (f : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) :=
  ⟨fun n => Nat.casesOn n 0 f, by
    apply Memℓp.of_summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    exact (summable_nat_add_iff 1).1 ((lp.memℓp f).summable (by norm_num))⟩

private noncomputable def positiveCosineShiftL : ℓ²(ℕ, ℂ) →L[ℂ] (ℓ²(ℕ, ℂ)) := by
  let L : ℓ²(ℕ, ℂ) →ₗ[ℂ] (ℓ²(ℕ, ℂ)) :=
    { toFun := positiveCosineShift
      map_add' := fun f g => by
        ext n
        change positiveCosineShift (f + g) n = positiveCosineShift f n + positiveCosineShift g n
        cases n <;> simp [positiveCosineShift]
      map_smul' := fun c f => by
        ext n
        cases n <;> simp [positiveCosineShift] }
  refine L.mkContinuous 1 (fun f => ?_)
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  change ‖positiveCosineShift f‖ ≤ 1 * ‖f‖
  have hT : (∑' n, ‖positiveCosineShift f n‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑' n, ‖f n‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [((lp.memℓp (positiveCosineShift f)).summable hp).tsum_eq_zero_add]
    simp [positiveCosineShift]
  rw [lp.norm_eq_tsum_rpow hp, hT, ← lp.norm_eq_tsum_rpow hp, one_mul]

/-- Positive cosine coefficients give a physical even vertical field with
zero constant coefficient. The horizontal Fourier transform is unchanged. -/
theorem rayleigh_continuous_positive_cosine_reconstruction
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = ρ * Fourier (u t) ξ n ∧
        c (-((n : ℤ) + 1)) = ρ * Fourier (u t) ξ n := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let J := positiveCosineShiftL.compLpL 2 (volume : Measure RayleighHorizontalFrequency)
  let w (t : ℝ≥0) := Fourier.symm (J (Fourier (u t)))
  have hw : Continuous w := Fourier.symm.continuous.comp (J.continuous.comp (Fourier.continuous.comp hu))
  obtain ⟨v, hv, hV⟩ := rayleigh_continuous_even_vertical_reconstruction w hw
  refine ⟨v, hv, fun t => ?_⟩
  have hFourier : Fourier (w t) = J (Fourier (u t)) := Fourier.apply_symm_apply _
  filter_upwards [hV t, positiveCosineShiftL.coeFn_compLpL (Fourier (u t))] with ξ hξ hJ
  rw [hFourier] at hξ
  change J (Fourier (u t)) ξ = positiveCosineShiftL (Fourier (u t) ξ) at hJ
  rw [hJ] at hξ
  exact hξ


private theorem rayleigh_continuous_vertical_inverse
    (E : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] (ℓ²(ℤ, ℂ))) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ) ∈ Set.range E) →
      ∃ u : H, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ) = E (Fourier u ξ) := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
  let μ : Measure RayleighHorizontalFrequency := volume
  dsimp only
  intro v hv
  obtain ⟨M, hM⟩ := rayleigh_continuous_mixed_plancherel 2
  let L := E.toContinuousLinearMap
  let Linv := L.adjoint
  have hUndo (x : ℓ²(ℕ, ℂ)) : Linv (E x) = x := by
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact E.inner_map_map y x
  let U := Linv.compLpL 2 μ
  let u := Fourier.symm (U (M v))
  refine ⟨u, ?_⟩
  have hF : Fourier u = U (M v) := Fourier.apply_symm_apply _
  filter_upwards [hv, hM v, Linv.coeFn_compLpL (M v)] with ξ hξ hMξ hUξ
  obtain ⟨x, hx⟩ := hξ
  change M v ξ = (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ) at hMξ
  change U (M v) ξ = Linv (M v ξ) at hUξ
  rw [hF, hUξ, hMξ, ← hx, hUndo]

/-- Every physical field with odd vertical Fourier parity has an L² positive
sine coefficient field, recovered by the bounded inverse on the odd range. -/
theorem rayleigh_continuous_decode_odd_vertical :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
      ∀ j : ℤ, c (-j) = -c j) →
      ∃ u : H, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
        c 0 = 0 ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = (-Complex.I * ρ) * Fourier u ξ n ∧
          c (-((n : ℤ) + 1)) = (Complex.I * ρ) * Fourier u ξ n := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  dsimp only
  intro v hv
  obtain ⟨E, hE, hRange⟩ := rayleigh_vertical_sine_coefficient_isometry
  have hV : ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr
        ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (Lp ℂ 2 (haarAddCircle (T := (2 : ℝ))))) v ξ) ∈ Set.range E := by
    rw [hRange]
    exact hv
  obtain ⟨u, hu⟩ := rayleigh_continuous_vertical_inverse E v hV
  refine ⟨u, ?_⟩
  filter_upwards [hu] with ξ hξ
  rw [hξ]
  exact hE _

/-- Every physical field with even vertical Fourier parity has an L² cosine
coefficient field, including its vertical constant coefficient. -/
theorem rayleigh_continuous_decode_even_vertical :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
      ∀ j : ℤ, c (-j) = c j) →
      ∃ u : H, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
        c 0 = Fourier u ξ 0 ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = ρ * Fourier u ξ (n + 1) ∧
          c (-((n : ℤ) + 1)) = ρ * Fourier u ξ (n + 1) := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  dsimp only
  intro v hv
  obtain ⟨E, hE, hRange⟩ := rayleigh_vertical_cosine_coefficient_isometry
  have hV : ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr
        ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (Lp ℂ 2 (haarAddCircle (T := (2 : ℝ))))) v ξ) ∈ Set.range E := by
    rw [hRange]
    exact hv
  obtain ⟨u, hu⟩ := rayleigh_continuous_vertical_inverse E v hV
  refine ⟨u, ?_⟩
  filter_upwards [hu] with ξ hξ
  rw [hξ]
  exact hE _

private noncomputable def cosineTail (f : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) :=
  ⟨fun n => f (n + 1), by
    apply Memℓp.of_summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    exact (summable_nat_add_iff 1).2 ((lp.memℓp f).summable (by norm_num))⟩

private noncomputable def cosineTailL : ℓ²(ℕ, ℂ) →L[ℂ] (ℓ²(ℕ, ℂ)) := by
  let L : ℓ²(ℕ, ℂ) →ₗ[ℂ] (ℓ²(ℕ, ℂ)) :=
    { toFun := cosineTail
      map_add' := fun f g => by ext n; rfl
      map_smul' := fun c f => by ext n; rfl }
  refine L.mkContinuous 1 (fun f => ?_)
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  change ‖cosineTail f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  apply lp.norm_le_of_tsum_le hp (norm_nonneg f)
  rw [lp.norm_rpow_eq_tsum hp, ((lp.memℓp f).summable hp).tsum_eq_zero_add]
  change (∑' n, ‖f (n + 1)‖ ^ (2 : ℝ≥0∞).toReal) ≤
    ‖f 0‖ ^ (2 : ℝ≥0∞).toReal + ∑' n, ‖f (n + 1)‖ ^ (2 : ℝ≥0∞).toReal
  exact le_add_of_nonneg_left (by positivity)

/-- Separate positive cosine coefficients and the constant coefficient of any
physical field with even vertical Fourier parity. -/
theorem rayleigh_continuous_decode_even_sectors :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let H₀ := Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let Fourier₀ := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
      ∀ j : ℤ, c (-j) = c j) →
      ∃ (u : H) (u₀ : H₀), ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
        c 0 = Fourier₀ u₀ ξ ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = ρ * Fourier u ξ n ∧
          c (-((n : ℤ) + 1)) = ρ * Fourier u ξ n := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let Fourier₀ := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
  let μ : Measure RayleighHorizontalFrequency := volume
  let J := cosineTailL.compLpL 2 μ
  let P := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0
  let K := P.compLpL 2 μ
  dsimp only
  intro v hv
  obtain ⟨w, hw⟩ := rayleigh_continuous_decode_even_vertical v hv
  let u := Fourier.symm (J (Fourier w))
  let u₀ := Fourier₀.symm (K (Fourier w))
  have hU : Fourier u = J (Fourier w) := Fourier.apply_symm_apply _
  have hU₀ : Fourier₀ u₀ = K (Fourier w) := Fourier₀.apply_symm_apply _
  refine ⟨u, u₀, ?_⟩
  filter_upwards [hw, cosineTailL.coeFn_compLpL (Fourier w), P.coeFn_compLpL (Fourier w)] with ξ hwξ hJ hK
  rw [hU, hU₀]
  change J (Fourier w) ξ = cosineTailL (Fourier w ξ) at hJ
  change K (Fourier w) ξ = P (Fourier w ξ) at hK
  rw [hJ, hK]
  exact hwξ

/-- Lift a scalar horizontal trajectory to the vertical-constant sector. -/
theorem rayleigh_continuous_constant_vertical_reconstruction
    (u : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency))
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = Fourier (u t) ξ ∧ ∀ j : ℤ, j ≠ 0 → c j = 0 := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
  let FourierV := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let L := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0
  let V := L.compLpL 2 (volume : Measure RayleighHorizontalFrequency)
  let w (t : ℝ≥0) := FourierV.symm (V (Fourier (u t)))
  have hw : Continuous w := FourierV.symm.continuous.comp (V.continuous.comp (Fourier.continuous.comp hu))
  obtain ⟨v, hv, hV⟩ := rayleigh_continuous_even_vertical_reconstruction w hw
  refine ⟨v, hv, fun t => ?_⟩
  have hF : FourierV (w t) = V (Fourier (u t)) := FourierV.apply_symm_apply _
  filter_upwards [hV t, L.coeFn_compLpL (Fourier (u t))] with ξ hξ hLξ
  change V (Fourier (u t)) ξ = L (Fourier (u t) ξ) at hLξ
  dsimp only at hξ
  rw [hF, hLξ] at hξ
  refine ⟨?_, ?_⟩
  · simpa [L] using hξ.1
  · intro j hj
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact (hj rfl).elim
      | succ n =>
        have hEq : (Int.ofNat (n + 1)) = (n : ℤ) + 1 := by norm_cast
        rw [hEq]
        simpa [L, lp.single_apply] using (hξ.2 n).1
    | negSucc n =>
      have hEq : Int.negSucc n = -((n : ℤ) + 1) := by omega
      rw [hEq]
      simpa [L, lp.single_apply] using (hξ.2 n).2

end Coelestis.ContinuumMechanics
