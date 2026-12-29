import Coelestis.ContinuumMechanics.RayleighBenardContinuousEquationAssembly
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# FL-20 · Reality in the continuous horizontal layer

Conjugation of a field reverses both its continuous horizontal frequency and
its integer vertical frequency. The resulting Hermitian condition is equivalent
to reality in physical space for the mixed Plancherel representation.
-/

set_option autoImplicit false
open MeasureTheory AddCircle
open scoped ComplexConjugate ENNReal NNReal lp

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "Hμ" => (volume : Measure X)
local notation "Vμ" => (haarAddCircle (T := (2 : ℝ)))
local notation "V" => Lp ℂ 2 Vμ
local notation "Layer" => Lp (α := X) V 2
local notation "HF" => Lp.fourierTransformₗᵢ X V
local notation "VB" => (AddCircle.fourierBasis (T := (2 : ℝ)))

open scoped FourierTransform RealInnerProductSpace

private theorem horizontal_fourier_conj {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (J : F →L[ℝ] F)
    (hJ : ∀ (c : ℂ) (f : F), J (c • f) = conj c • J f)
    (f : Lp (α := X) F 2) :
    let μ : Measure X := volume
    let R := Lp.compMeasurePreservingₗᵢ (E := F) (p := 2) ℂ (Neg.neg : X → X)
      (Measure.measurePreserving_neg μ)
    𝓕 (J.compLpL 2 μ f) = J.compLpL 2 μ (R (𝓕 f)) := by
  let μ : Measure X := volume
  let hNeg := Measure.measurePreserving_neg μ
  let R := Lp.compMeasurePreservingₗᵢ (E := F) (p := 2) ℂ (Neg.neg : X → X) hNeg
  let Q := J.compLpL 2 μ
  change 𝓕 (Q f) = Q (R (𝓕 f))
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (F := F) (p := 2) ENNReal.ofNat_ne_top) f
    (p := fun f => 𝓕 (Q f) = Q (R (𝓕 f))) ?_ ?_
  · have hF := (Lp.fourierTransformₗᵢ X F).continuous
    exact isClosed_eq (hF.comp Q.continuous)
      (Q.continuous.comp (R.continuous.comp hF))
  · intro φ
    let ψ := φ.postcompCLM J
    have hLift : Q (φ.toLp 2 μ) = ψ.toLp 2 μ := by
      apply Lp.ext
      filter_upwards [J.coeFn_compLpL (φ.toLp 2 μ), φ.coeFn_toLp (p := 2) two_ne_zero μ,
        ψ.coeFn_toLp (p := 2) two_ne_zero μ] with x h1 h2 h3
      change Q (φ.toLp 2 μ) x = J (φ.toLp 2 μ x) at h1
      change ψ.toLp 2 μ x = J (φ x) at h3
      rw [h1, h2, h3]
    change 𝓕 (Q (φ.toLp 2 μ)) = Q (R (𝓕 (φ.toLp 2 μ)))
    rw [hLift, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    let Fφ : SchwartzMap X F := 𝓕 φ
    let Fψ : SchwartzMap X F := 𝓕 ψ
    have hPoint (ξ : X) : Fψ ξ = J (Fφ (-ξ)) := by
      change 𝓕 (fun x => J (φ x)) ξ = J (𝓕 (fun x => φ x) (-ξ))
      have hint : Integrable (fun x : X =>
          Complex.exp ((↑(-2 * Real.pi * ⟪x, -ξ⟫) : ℂ) * Complex.I) • φ x) := by
        simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using
          (Real.fourierIntegral_convergent_iff (E := F) (-ξ)).2 φ.integrable
      rw [Real.fourier_eq', Real.fourier_eq', ← J.integral_comp_comm hint]
      apply integral_congr_ae
      filter_upwards with x
      rw [hJ]
      apply congrArg (fun c : ℂ => c • J (φ x))
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      apply congrArg Complex.exp
      simp only [inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    have hCoe := Fφ.coeFn_toLp (p := 2) two_ne_zero μ
    have hRef := hNeg.quasiMeasurePreserving.ae_eq_comp hCoe
    have hR : R (Fφ.toLp 2 μ) =ᵐ[μ] fun x => Fφ.toLp 2 μ (-x) :=
      Lp.coeFn_compMeasurePreserving (Fφ.toLp 2 μ) hNeg
    apply Lp.ext
    filter_upwards [Fψ.coeFn_toLp (p := 2) two_ne_zero μ,
      J.coeFn_compLpL (R (Fφ.toLp 2 μ)), hR, hRef] with x h1 h2 h3 h4
    change Q (R (Fφ.toLp 2 μ)) x = J (R (Fφ.toLp 2 μ) x) at h2
    change Fφ.toLp 2 μ (-x) = Fφ (-x) at h4
    rw [h1, h2, h3, h4, hPoint]

private theorem circle_conj_coeff [Fact (0 < (2 : ℝ))] (f g : V)
    (h : ∀ᵐ z ∂Vμ, g z = conj (f z)) (j : ℤ) :
    (VB).repr g j = conj ((VB).repr f (-j)) := by
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr]
  unfold AddCircle.fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  change AddCircle.fourier (-j) z • g z =
    conj (AddCircle.fourier (-(-j)) z • f z)
  rw [hz, neg_neg, smul_eq_mul, smul_eq_mul, map_mul, AddCircle.fourier_neg]

private theorem conj_eq_iff_im (w : ℂ) : conj w = w ↔ w.im = 0 := by
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    linarith
  · intro h
    apply Complex.ext
    · simp
    · simp [h]

/-- The mixed Plancherel coefficients of a conjugate field are the conjugates
of the original coefficients with both frequencies reversed. -/
theorem rayleigh_continuous_layer_conj_coeff :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∀ f g : Layer,
      (∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, g x z = conj (f x z)) →
      ∀ᵐ ξ ∂Hμ, ∀ j : ℤ, (VB).repr (HF g ξ) j = conj ((VB).repr (HF f (-ξ)) (-j)) := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  dsimp only
  intro f g h
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let J : V →L[ℝ] V := C.compLpL 2 Vμ
  let hNeg := Measure.measurePreserving_neg Hμ
  let R := Lp.compMeasurePreservingₗᵢ (E := V) (p := 2) ℂ (Neg.neg : X → X) hNeg
  have hJ (c : ℂ) (u : V) : J (c • u) = conj c • J u := by
    apply Lp.ext
    filter_upwards [C.coeFn_compLpL (c • u), Lp.coeFn_smul c u,
      Lp.coeFn_smul (conj c) (J u), C.coeFn_compLpL u] with z h1 h2 h3 h4
    change J (c • u) z = conj ((c • u : V) z) at h1
    change J u z = conj (u z) at h4
    rw [h1, h2, h3]
    change conj (c * u z) = conj c * J u z
    rw [h4, map_mul]
  have hg : g = J.compLpL 2 Hμ f := by
    apply Lp.ext
    filter_upwards [h, J.coeFn_compLpL f] with x hx hJx
    rw [hJx]
    change g x = J (f x)
    apply Lp.ext
    filter_upwards [hx, C.coeFn_compLpL (f x)] with z h1 h2
    exact h1.trans h2.symm
  have hF : HF g = J.compLpL 2 Hμ (R (HF f)) := by
    rw [hg]
    exact horizontal_fourier_conj J hJ f
  rw [hF]
  have hR : R (HF f) =ᵐ[Hμ] fun x => HF f (-x) :=
    Lp.coeFn_compMeasurePreserving (HF f) hNeg
  filter_upwards [J.coeFn_compLpL (R (HF f)), hR] with x h1 h2
  intro j
  change (J.compLpL 2 Hμ (R (HF f))) x = J (R (HF f) x) at h1
  rw [h1, h2]
  exact circle_conj_coeff (HF f (-x)) (J (HF f (-x))) (C.coeFn_compLpL _) j

/-- Physical reality is equivalent to Hermitian symmetry of the mixed
continuous-horizontal and integer-vertical Plancherel coefficients. -/
theorem rayleigh_continuous_layer_real_iff :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∀ f : Layer,
      (∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, (f x z).im = 0) ↔
      (∀ᵐ ξ ∂Hμ, ∀ j : ℤ, (VB).repr (HF f ξ) j = conj ((VB).repr (HF f (-ξ)) (-j))) := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  dsimp only
  intro f
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let J : V →L[ℝ] V := C.compLpL 2 Vμ
  let g := J.compLpL 2 Hμ f
  have hg : ∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, g x z = conj (f x z) := by
    filter_upwards [J.coeFn_compLpL f] with x hx
    change g x = J (f x) at hx
    rw [hx]
    exact C.coeFn_compLpL _
  constructor
  · intro h
    apply rayleigh_continuous_layer_conj_coeff f f
    exact h.mono fun _ hx => hx.mono fun _ hz => ((conj_eq_iff_im _).mpr hz).symm
  · intro h
    have hFourier : HF f = HF g := by
      apply Lp.ext
      filter_upwards [h, rayleigh_continuous_layer_conj_coeff f g hg] with x hx hy
      apply (VB).repr.injective
      ext j
      exact (hx j).trans (hy j).symm
    have hfg : f = g := (HF).injective hFourier
    rw [← hfg] at hg
    exact hg.mono fun _ hx => hx.mono fun _ hz => (conj_eq_iff_im _).mp hz.symm

private theorem continuousMode_conj {x y z Pr Ra t : ℝ} {F : ℝ → Fin 5 → ℂ}
    (h : RayleighLayerModeAt (-x) (-y) (-z) Pr Ra t F) :
    RayleighLayerModeAt x y z Pr Ra t (fun s i => conj (F s i)) := by
  unfold RayleighLayerModeAt at h ⊢
  dsimp only at h ⊢
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  obtain ⟨hDiv, hU, hV, hW, hT, hp⟩ := h
  have hApply (g : ℝ → ℂ) (d : ℂ) (hd : HasDerivAt g d t) :
      HasDerivAt (fun s => conj (g s)) (conj d) t :=
    HasFDerivAt.comp_hasDerivAt t C.hasFDerivAt hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq := congrArg (starRingEnd ℂ) hDiv
    simp only [map_add, map_mul, map_zero, map_neg, Complex.conj_ofReal, Complex.ofReal_neg] at heq
    linear_combination -heq
  · apply (hApply _ _ hU).congr_deriv
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  · apply (hApply _ _ hV).congr_deriv
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  · apply (hApply _ _ hW).congr_deriv
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  · apply (hApply _ _ hT).congr_deriv
    simp [map_sub, map_mul, Complex.conj_ofReal]
  · have heq := congrArg (starRingEnd ℂ) hp
    simpa [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_sq] using heq

/-- An actual continuous layer solution of the Fourier equations with real
initial velocity and temperature has real velocity, temperature and pressure
at positive times. -/
theorem rayleigh_continuous_fourier_evolution_real [Fact (0 < (2 : ℝ))] (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hv : RayleighContinuousFourierEvolution Pr Ra v F)
    (hReal : ∀ i : Fin 4, ∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, (v 0 i.castSucc x z).im = 0) :
    ∀ t : ℝ≥0, 0 < t → ∀ i : Fin 5, ∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, (v t i x z).im = 0 := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let J : V →L[ℝ] V := C.compLpL 2 Vμ
  let K := J.compLpL 2 Hμ
  let vC : ℝ≥0 → Fin 5 → RayleighContinuousLayer := fun t i => K (v t i)
  let FC : X → ℤ → ℝ → Fin 5 → ℂ := fun ξ j t i => conj (F (-ξ) (-j) t i)
  have hNeg := (Measure.measurePreserving_neg Hμ).quasiMeasurePreserving
  have hVC (t : ℝ≥0) (i : Fin 5) : ∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, vC t i x z = conj (v t i x z) := by
    filter_upwards [J.coeFn_compLpL (v t i)] with x hx
    change vC t i x = J (v t i x) at hx
    rw [hx]
    exact C.coeFn_compLpL _
  have hConj : RayleighContinuousFourierEvolution Pr Ra vC FC := by
    refine ⟨continuous_pi fun i => K.continuous.comp ((continuous_apply i).comp hv.1),
      fun t => ?_, ?_⟩
    · have hSpec := ae_all_iff.2 (fun i : Fin 5 =>
        rayleigh_continuous_layer_conj_coeff (v t i) (vC t i) (hVC t i))
      filter_upwards [hSpec, hNeg.ae (hv.2.1 t)] with ξ hx hy
      intro j i
      change (VB).repr (HF (vC t i) ξ) j = conj (F (-ξ) (-j) t i)
      have hCoeff : (VB).repr (HF (v t i) (-ξ)) (-j) = F (-ξ) (-j) t i := hy (-j) i
      exact (hx i j).trans (congrArg (starRingEnd ℂ) hCoeff)
    · filter_upwards [hNeg.ae hv.2.2] with ξ hξ
      dsimp only at hξ ⊢
      intro j
      refine ⟨fun i => Complex.continuous_conj.comp_continuousOn ((hξ (-j)).1 i), ?_⟩
      intro t ht
      apply continuousMode_conj
      have h := (hξ (-j)).2 t ht
      simpa only [PiLp.neg_apply, PiLp.smul_apply, smul_neg, Int.cast_neg, neg_mul] using h
  have hInitial (i : Fin 4) : v 0 i.castSucc = vC 0 i.castSucc := by
    apply Lp.ext
    filter_upwards [hReal i, hVC 0 i.castSucc] with x hx hcx
    apply Lp.ext
    filter_upwards [hx, hcx] with z hz hcz
    exact ((conj_eq_iff_im _).mpr hz).symm.trans hcz.symm
  obtain ⟨hEq, hPressure⟩ :=
    rayleigh_continuous_fourier_layer_unique Pr Ra v vC F FC hv hConj hInitial
  intro t ht i
  have hi : v t i = vC t i := by
    refine Fin.lastCases (hPressure t ht) (hEq t) i
  have hci := hVC t i
  rw [← hi] at hci
  exact hci.mono fun _ h => h.mono fun _ hz => (conj_eq_iff_im _).mp hz.symm

end Coelestis.ContinuumMechanics
