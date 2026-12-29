import Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakAssembly
import Coelestis.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# FL-20 · Uniqueness of the continuous physical weak evolution

On the reflected layer with a continuous horizontal plane, the weak
momentum and heat equations are tested against signed vertical Fourier
modes, horizontal Schwartz functions and local endpoint-vanishing time
tests. The class also requires continuous Cartesian (L^2) fields and the
weak divergence and pressure Poisson equations.

Horizontal Fourier transfer gives the pressure constraint almost
everywhere. Testing with a smooth horizontal frequency cutoff gives a
weak time equation with a bounded Cartesian coefficient generator. A
total family of linear tests recovers the strong time equation, and
exhausting the cutoffs gives uniqueness in physical (L^2). With compatible
data and nonnegative Prandtl number, the constructed Fourier solution
therefore supplies a Fourier witness for every such weak trajectory.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap LineDeriv Laplacian ENNReal NNReal ContDiff Interval Topology

namespace Coelestis.ContinuumMechanics

open private weak_pairing_fourier weak_fourierInv_derivative weak_fourierInv_laplacian
  weak_fourierInv_adjoint from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakAssembly
open private layer_coefficient_injective from Coelestis.ContinuumMechanics.RayleighBenardContinuousEquationAssembly

private theorem weak_time_scalar_increment (u g : ℝ → ℝ)
    (hu : Continuous u) (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (hWeak : ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
      ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
      (∫ t in a..b, χ' t * u t + χ t * g t) = 0) :
    u b - u a = ∫ t in a..b, g t := by
  let G (t : ℝ) := ∫ s in a..t, g s
  have hG (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 (fun t => (hG t).continuousAt)
  let r (t : ℝ) := u t - G t
  have hr : Continuous r := hu.sub hGc
  let m := (∫ s in a..b, r s) / (b - a)
  let d (t : ℝ) := r t - m
  have hd : Continuous d := hr.sub continuous_const
  have hD : (∫ t in a..b, d t) = 0 := by
    change (∫ t in a..b, r t - m) = 0
    rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) (intervalIntegrable_const),
      intervalIntegral.integral_const]
    dsimp [m, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  let χ (t : ℝ) := ∫ s in a..t, d s
  have hχ (t : ℝ) : HasDerivAt χ (d t) t :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable a t)
      hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  have hχc : Continuous χ := continuous_iff_continuousAt.2 (fun t => (hχ t).continuousAt)
  have hχa : χ a = 0 := by simp [χ]
  have hχb : χ b = 0 := hD
  have hW := hWeak χ d (fun t _ => hχ t) hd.continuousOn hχa hχb
  have hP : (∫ t in a..b, d t * G t + χ t * g t) = 0 := by
    have hp (t : ℝ) (_ : t ∈ Set.uIcc a b) :
        HasDerivAt (fun s => χ s * G s) (d t * G t + χ t * g t) t :=
      (hχ t).mul (hG t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
      (((hd.mul hGc).add (hχc.mul hg)).intervalIntegrable _ _), hχa, hχb]
    ring
  have hR : (∫ t in a..b, d t * r t) = 0 := by
    calc
      _ = ∫ t in a..b, (d t * u t + χ t * g t) - (d t * G t + χ t * g t) := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp [r]
        ring
      _ = 0 := by
        have hU : IntervalIntegrable (fun t => d t * u t + χ t * g t) volume a b :=
          ((hd.mul hu).add (hχc.mul hg)).intervalIntegrable _ _
        have hV : IntervalIntegrable (fun t => d t * G t + χ t * g t) volume a b :=
          ((hd.mul hGc).add (hχc.mul hg)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hU hV, hW, hP, sub_zero]
  have hSq : (∫ t in a..b, (d t)^2) = 0 := by
    calc
      _ = ∫ t in a..b, d t * r t - m * d t := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp [d]
        ring
      _ = 0 := by
        have hU : IntervalIntegrable (fun t => d t * r t) volume a b :=
          (hd.mul hr).intervalIntegrable _ _
        have hV : IntervalIntegrable (fun t => m * d t) volume a b :=
          (continuous_const.mul hd).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hU hV, hR, intervalIntegral.integral_const_mul, hD]
        ring
  have hZero (t : ℝ) (ht : t ∈ Set.Icc a b) : d t = 0 := by
    by_contra hn
    have hPos := intervalIntegral.integral_pos hab (hd.pow 2).continuousOn
      (fun s _ => sq_nonneg (d s)) ⟨t, ht, sq_pos_of_ne_zero hn⟩
    exact (ne_of_gt hPos) hSq
  have hLeft := hZero a ⟨le_rfl, hab.le⟩
  have hRight := hZero b ⟨hab.le, le_rfl⟩
  simp only [d, r, G, intervalIntegral.integral_same] at hLeft hRight
  linarith

/-- A weak time equation tested by a total family of continuous linear
functionals implies the strong time equation at every positive time. -/
theorem rayleigh_strong_time_equation_of_weak
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u g : ℝ → E) (hu : Continuous u) (hg : Continuous g)
    (tests : Set (E →L[ℝ] ℝ))
    (hTotal : ∀ x : E, (∀ L ∈ tests, L x = 0) → x = 0)
    (hWeak : ∀ L ∈ tests, ∀ a b : ℝ, 0 < a → a < b →
      ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
        ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
        (∫ t in a..b, χ' t * L (u t) + χ t * L (g t)) = 0) :
    ∀ t > 0, HasDerivAt u (g t) t := by
  have hInc (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      u b - u a = ∫ t in a..b, g t := by
    apply sub_eq_zero.mp
    apply hTotal
    intro L hL
    rw [L.map_sub, L.map_sub, ← L.intervalIntegral_comp_comm (hg.intervalIntegrable a b)]
    exact sub_eq_zero.mpr (weak_time_scalar_increment _ _
      (L.continuous.comp hu) (L.continuous.comp hg) hab (hWeak L hL a b ha hab))
  intro t ht
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : a < t := by dsimp [a]; linarith
  let G (s : ℝ) := u a + ∫ y in a..s, g y
  have hG : HasDerivAt G (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (u a)
  apply hG.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hat] with s hs
  exact (eq_add_of_sub_eq (hInc a s ha hs)).trans (add_comm _ _)


/-- A bounded linear generator and the initial value determine any continuous
trajectory satisfying its weak time equation against a total test family. -/
theorem rayleigh_bounded_weak_time_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (u v : ℝ → E) (hu : Continuous u) (hv : Continuous v)
    (tests : Set (E →L[ℝ] ℝ))
    (hTotal : ∀ x : E, (∀ L ∈ tests, L x = 0) → x = 0)
    (hWeak : ∀ w ∈ ({u, v} : Set (ℝ → E)), ∀ L ∈ tests, ∀ a b : ℝ, 0 < a → a < b →
      ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
        ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
        (∫ t in a..b, χ' t * L (w t) + χ t * L (A (w t))) = 0)
    (hInit : u 0 = v 0) : Set.EqOn u v (Set.Ici 0) := by
  have hODE (w : ℝ → E) (hw : Continuous w) (hw' : w ∈ ({u, v} : Set (ℝ → E))) :=
    rayleigh_strong_time_equation_of_weak w (A ∘ w) hw (A.continuous.comp hw)
      tests hTotal (hWeak w hw')
  exact rayleigh_linear_positive_time_unique A u v hu.continuousOn hv.continuousOn
    (hODE u hu (by simp)) (hODE v hv (by simp)) hInit

variable [Fact (0 < (2 : ℝ))]

/-- The physical weak divergence and pressure Poisson equations determine
their mixed Fourier constraints at almost every horizontal frequency of
each signed vertical mode. No spectral evolution witness is assumed. -/
theorem rayleigh_continuous_fourier_constraints_of_weak (Pr Ra : ℝ)
    (u : Fin 5 → RayleighContinuousLayer) (j : ℤ)
    (hWeak : ∀ φ : RayleighHorizontalTest,
      let β := (j : ℝ) * Real.pi
      let e := EuclideanSpace.basisFun (Fin 2) ℝ
      rayleighLayerPairing j (u 0) (- ∂_{e 0} φ) +
        rayleighLayerPairing j (u 1) (- ∂_{e 1} φ) +
          (Complex.I * (β : ℂ)) * rayleighLayerPairing j (u 2) φ = 0 ∧
      rayleighLayerPairing j (u 4) (Δ φ - (β ^ 2 : ℂ) • φ) =
        (Complex.I * ((Pr * Ra * β : ℝ) : ℂ)) * rayleighLayerPairing j (u 3) φ) :
    ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
      let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
      let β := (j : ℝ) * Real.pi
      let q := ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
      (ξ 0 : ℂ) * rayleighLayerCoefficient (u 0) η j +
        (ξ 1 : ℂ) * rayleighLayerCoefficient (u 1) η j +
          (β : ℂ) * rayleighLayerCoefficient (u 2) η j = 0 ∧
      -(q : ℂ) * rayleighLayerCoefficient (u 4) η j =
        Complex.I * ((Pr * Ra * β : ℝ) : ℂ) * rayleighLayerCoefficient (u 3) η j := by
  let H := RayleighHorizontalFrequency
  let μ : Measure H := volume
  let β : ℝ := (j : ℝ) * Real.pi
  let ξ (η : H) : H := (2 * Real.pi) • η
  let q (η : H) : ℝ := ξ η 0 ^ 2 + ξ η 1 ^ 2 + β ^ 2
  let c (i : Fin 5) : Lp ℂ 2 μ := 𝓕 (rayleighLayerSlice j (u i))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let m : ℂ := Complex.I * (β : ℂ)
  let B : ℂ := Complex.I * ((Pr * Ra * β : ℝ) : ℂ)
  let D (η : H) : ℂ :=
    (Complex.I * (ξ η 0 : ℂ)) * c 0 η + (Complex.I * (ξ η 1 : ℂ)) * c 1 η + m * c 2 η
  let P (η : H) : ℂ := -(q η : ℂ) * c 4 η - B * c 3 η
  have hLoc (i : Fin 5) : LocallyIntegrable (c i : H → ℂ) μ :=
    (Lp.memLp (c i)).locallyIntegrable (by norm_num)
  have hξ : Continuous ξ := continuous_const_smul _
  have hEval (i : Fin 2) : Continuous (fun η => ξ η i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp hξ
  have hx (i : Fin 2) : Continuous (fun η => Complex.I * (ξ η i : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hEval i))
  have hq : Continuous (fun η => -(q η : ℂ)) :=
    (Complex.continuous_ofReal.comp (((hEval 0).pow 2 |>.add ((hEval 1).pow 2)).add continuous_const)).neg
  have hLocD : LocallyIntegrable D μ :=
    ((hLoc 0).continuous_mul (hx 0)).add ((hLoc 1).continuous_mul (hx 1)) |>.add
      ((hLoc 2).continuous_mul continuous_const)
  have hLocP : LocallyIntegrable P μ :=
    ((hLoc 4).continuous_mul hq).sub ((hLoc 3).continuous_mul continuous_const)
  have hPair (i : Fin 5) (φ : RayleighHorizontalTest) :
      (∫ η, c i η * (𝓕⁻ φ) η) = rayleighLayerPairing j (u i) φ :=
    weak_pairing_fourier j (u i) φ (c i) (rayleigh_layer_slice_fourier j (u i)).symm
  have hInt (i : Fin 5) (φ : RayleighHorizontalTest) :
      Integrable (fun η => c i η * (𝓕⁻ φ) η) μ :=
    (Lp.memLp (c i)).integrable_mul ((𝓕⁻ φ : RayleighHorizontalTest).memLp 2 (by norm_num) μ)
  have hTestD (g : RayleighHorizontalTest) : (∫ η, D η * g η) = 0 := by
    let φ : RayleighHorizontalTest := 𝓕 g
    have hg : 𝓕⁻ φ = g := fourierInv_fourier_eq g
    let X (η : H) := c 0 η * (𝓕⁻ (- ∂_{e 0} φ)) η
    let Y (η : H) := c 1 η * (𝓕⁻ (- ∂_{e 1} φ)) η
    let Z (η : H) := m * (c 2 η * (𝓕⁻ φ) η)
    have hXY : Integrable (fun η => X η + Y η) μ := (hInt 0 _).add (hInt 1 _)
    have hZ : Integrable Z μ := (hInt 2 φ).const_mul m
    calc
      _ = ∫ η, X η + Y η + Z η := by
        apply integral_congr_ae
        filter_upwards with η
        have h₀ := weak_fourierInv_derivative 0 φ η
        have h₁ := weak_fourierInv_derivative 1 φ η
        simp only [X, Y, Z, D, e, ξ, fourierInv_neg, SchwartzMap.neg_apply, h₀, h₁, hg]
        ring
      _ = _ := by
        rw [integral_add hXY hZ, integral_add (hInt 0 (- ∂_{e 0} φ)) (hInt 1 (- ∂_{e 1} φ)),
          integral_const_mul, hPair, hPair, hPair]
        exact (hWeak φ).1
  have hTestP (g : RayleighHorizontalTest) : (∫ η, P η * g η) = 0 := by
    let φ : RayleighHorizontalTest := 𝓕 g
    have hg : 𝓕⁻ φ = g := fourierInv_fourier_eq g
    let X (η : H) := c 4 η * (𝓕⁻ (Δ φ - (β ^ 2 : ℂ) • φ)) η
    let Y (η : H) := B * (c 3 η * (𝓕⁻ φ) η)
    have hX : Integrable X μ := hInt 4 _
    have hY : Integrable Y μ := (hInt 3 φ).const_mul B
    calc
      _ = ∫ η, X η - Y η := by
        apply integral_congr_ae
        filter_upwards with η
        have hΔ := weak_fourierInv_laplacian φ η
        simp only [X, Y, P, q, ξ, fourierInv_sub, fourierInv_smul, SchwartzMap.sub_apply,
          SchwartzMap.smul_apply, smul_eq_mul, hΔ, hg]
        push_cast
        ring
      _ = _ := by
        rw [integral_sub hX hY, integral_const_mul, hPair, hPair]
        exact sub_eq_zero.mpr (hWeak φ).2
  have hAE (f : H → ℂ) (hLoc : LocallyIntegrable f μ)
      (hTest : ∀ g : RayleighHorizontalTest, (∫ η, f η * g η) = 0) :
      f =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro g hg hSupp
    let v (η : H) : ℂ := g η
    have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hg
    have hV : HasCompactSupport v :=
      HasCompactSupport.comp_left hSupp Complex.ofReal_zero
    let s : RayleighHorizontalTest := hV.toSchwartzMap hv
    calc
      _ = ∫ η, f η * s η := by
        apply integral_congr_ae
        filter_upwards with η
        exact mul_comm (v η) (f η)
      _ = 0 := hTest s
  have hRep (i : Fin 5) := rayleigh_layer_slice_fourier j (u i)
  filter_upwards [hAE D hLocD hTestD, hAE P hLocP hTestP, hRep 0, hRep 1, hRep 2, hRep 3, hRep 4]
    with η hD hP h₀ h₁ h₂ h₃ h₄
  change D η = 0 at hD
  change P η = 0 at hP
  dsimp only [D, P, m, B] at hD hP
  change c 0 η = _ at h₀
  change c 1 η = _ at h₁
  change c 2 η = _ at h₂
  change c 3 η = _ at h₃
  change c 4 η = _ at h₄
  rw [h₀, h₁, h₂] at hD
  rw [h₃, h₄] at hP
  constructor
  · apply mul_left_cancel₀ Complex.I_ne_zero
    rw [mul_zero]
    linear_combination hD
  · exact sub_eq_zero.mp hP

/-- Horizontal spectral (L^2) for each of the four dynamic Cartesian
coefficients. -/
abbrev RayleighBandState :=
  Fin 4 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)

/-- A matrix of essentially bounded symbols acts continuously on the
four horizontal (L^2) coefficients. -/
noncomputable def rayleighBandGenerator
    (K : Fin 4 → Fin 4 → Lp ℂ ⊤ (volume : Measure RayleighHorizontalFrequency)) :
    RayleighBandState →L[ℂ] RayleighBandState :=
  ContinuousLinearMap.pi fun i =>
    ∑ k : Fin 4,
      ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (K i k)).comp
        (ContinuousLinearMap.proj k)

/-- The bounded band generator acts by the stated pointwise multiplier. -/
theorem rayleigh_band_generator_ae
    (K : Fin 4 → Fin 4 → Lp ℂ ⊤ (volume : Measure RayleighHorizontalFrequency))
    (c : RayleighBandState) (i : Fin 4) :
    (rayleighBandGenerator K c i : RayleighHorizontalFrequency → ℂ) =ᵐ[volume]
      fun η => ∑ k : Fin 4, K i k η * c k η := by
  change (⇑((∑ k : Fin 4,
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (K i k)).comp
      (ContinuousLinearMap.proj k)) c)) =ᵐ[volume] _
  rw [ContinuousLinearMap.sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hA (k : Fin 4) :
      (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (K i k) (c k)) :
        RayleighHorizontalFrequency → ℂ) =ᵐ[volume] fun η => K i k η * c k η :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (K i k) (c k)
  filter_upwards [ae_all_iff.mpr hA] with η hη
  change (∑ k : Fin 4, ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2
    (K i k) (c k)) η) = _
  exact Finset.sum_congr rfl (fun k _ => hη k)

/-- An ordinary bilinear Schwartz pairing with an individual horizontal
spectral component. -/
noncomputable def rayleighBandTest (i : Fin 4) (g : RayleighHorizontalTest) :
    RayleighBandState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 (g.toLp 2)).comp
    (ContinuousLinearMap.proj i)

/-- The coefficient test is the integral of the Schwartz factor times
the selected coefficient. -/
theorem rayleigh_band_test_apply (i : Fin 4) (g : RayleighHorizontalTest)
    (c : RayleighBandState) :
    rayleighBandTest i g c = ∫ η, g η * c i η := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let μ : Measure RayleighHorizontalFrequency := volume
  let G : Lp ℂ 2 μ := g.toLp 2
  calc
    _ = ∫ η, B (G η) (c i η) := B.lpPairing_eq_integral G (c i)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [g.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) μ] with η hη
      change G η * c i η = _
      exact congrArg (· * c i η) hη

/-- On a bounded band, equality of initial coefficients gives uniqueness
when the coefficient equation is tested with horizontal Schwartz tests. -/
theorem rayleigh_band_weak_uniqueness
    (K : Fin 4 → Fin 4 → Lp ℂ ⊤ (volume : Measure RayleighHorizontalFrequency))
    (u v : ℝ → RayleighBandState) (hu : Continuous u) (hv : Continuous v)
    (hWeak : ∀ w ∈ ({u, v} : Set (ℝ → RayleighBandState)),
      ∀ i : Fin 4, ∀ g : RayleighHorizontalTest, ∀ a b : ℝ, 0 < a → a < b →
      ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
        ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
        (∫ t in a..b, (χ' t : ℂ) * rayleighBandTest i g (w t) +
          (χ t : ℂ) * rayleighBandTest i g (rayleighBandGenerator K (w t))) = 0)
    (hInit : u 0 = v 0) : Set.EqOn u v (Set.Ici 0) := by
  let mk (i : Fin 4) (g : RayleighHorizontalTest) (h : ℂ →L[ℝ] ℝ) :
      RayleighBandState →L[ℝ] ℝ :=
    h.comp ((rayleighBandTest i g).restrictScalars ℝ)
  let tests : Set (RayleighBandState →L[ℝ] ℝ) :=
    {L | ∃ i g h, mk i g h = L}
  have hTotal (f : RayleighBandState) (hf : ∀ L ∈ tests, L f = 0) : f = 0 := by
    funext i
    have hF (g : RayleighHorizontalTest) : rayleighBandTest i g f = 0 := by
      have hRe := hf (mk i g Complex.reCLM) ⟨i, g, Complex.reCLM, rfl⟩
      have hIm := hf (mk i g Complex.imCLM) ⟨i, g, Complex.imCLM, rfl⟩
      exact Complex.ext hRe hIm
    have hKer : f i ∈ (Lp.toTemperedDistributionCLM ℂ
        (volume : Measure RayleighHorizontalFrequency) 2).ker := by
      change Lp.toTemperedDistributionCLM ℂ
        (volume : Measure RayleighHorizontalFrequency) 2 (f i) = 0
      ext g
      rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
      change (∫ η, g η * f i η) = 0
      exact (rayleigh_band_test_apply i g f).symm.trans (hF g)
    rw [Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot] at hKer
    exact hKer
  apply rayleigh_bounded_weak_time_unique ((rayleighBandGenerator K).restrictScalars ℝ)
    u v hu hv tests hTotal _ hInit
  intro w hw L hL a b ha hab χ χ' hχ hχ' hχa hχb
  obtain ⟨i, g, h, rfl⟩ := hL
  have hwc : Continuous w := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    exact hw.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)
  have hCχ : ContinuousOn χ (Set.Icc a b) :=
    fun t ht => (hχ t ht).continuousAt.continuousWithinAt
  let B (t : ℝ) := (χ' t : ℂ) * rayleighBandTest i g (w t) +
    (χ t : ℂ) * rayleighBandTest i g (rayleighBandGenerator K (w t))
  have hB : IntervalIntegrable B volume a b := by
    have hB₁ := (Complex.continuous_ofReal.comp_continuousOn hχ').mul
      (((rayleighBandTest i g).continuous.comp hwc).continuousOn)
    have hB₂ := (Complex.continuous_ofReal.comp_continuousOn hCχ).mul
      (((rayleighBandTest i g).continuous.comp ((rayleighBandGenerator K).continuous.comp hwc)).continuousOn)
    exact (hB₁.add hB₂).intervalIntegrable_of_Icc hab.le
  have hEq (t : ℝ) : h (B t) =
      χ' t * mk i g h (w t) + χ t * mk i g h (rayleighBandGenerator K (w t)) := by
    simp only [B, mk, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul]
    rfl
  change (∫ t in a..b, χ' t * mk i g h (w t) +
    χ t * mk i g h (rayleighBandGenerator K (w t))) = 0
  have hZero : (∫ t in a..b, B t) = 0 := hWeak w hw i g a b ha hab χ χ' hχ hχ' hχa hχb
  simp only [← hEq, h.intervalIntegral_comp_comm hB, hZero, map_zero]


/-- Continuous physical (L^2) solutions of the linear layer equations
tested with signed vertical modes, horizontal Schwartz functions and
local endpoint-vanishing time tests. Pressure and its weak Poisson
equation are included. -/
def RayleighContinuousWeakEvolution (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) : Prop :=
  Continuous v ∧
  (∀ (j : ℤ) (i : Fin 4) (φ : RayleighHorizontalTest)
    (a b : ℝ), 0 < a → a < b →
    ∀ χ χ' : ℝ → ℂ,
      (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
      ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
      let β := (j : ℝ) * Real.pi
      (∫ t in a..b, χ' t * rayleighLayerPairing j (v t.toNNReal i.castSucc) φ +
        χ t * ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k)
          (rayleighLayerAdjointTests Pr Ra β i φ k)) = 0) ∧
  ∀ (t : ℝ≥0), 0 < t → ∀ (j : ℤ) (φ : RayleighHorizontalTest),
    let β := (j : ℝ) * Real.pi
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    rayleighLayerPairing j (v t 0) (- ∂_{e 0} φ) +
      rayleighLayerPairing j (v t 1) (- ∂_{e 1} φ) +
        (Complex.I * (β : ℂ)) * rayleighLayerPairing j (v t 2) φ = 0 ∧
    rayleighLayerPairing j (v t 4) (Δ φ - (β ^ 2 : ℂ) • φ) =
      (Complex.I * ((Pr * Ra * β : ℝ) : ℂ)) * rayleighLayerPairing j (v t 3) φ

/-- The actual Fourier trajectories belong to the physical weak class. -/
theorem rayleigh_continuous_weak_evolution_of_fourier (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F) :
    RayleighContinuousWeakEvolution Pr Ra v := by
  refine ⟨hF.1, ?_, ?_⟩
  · intro j i φ a b ha hab χ χ' hχ hχ' hχa hχb
    exact rayleigh_continuous_layer_weak_evolution Pr Ra v F hF
      j i φ a b ha hab.le χ χ' hχ hχ' hχa hχb
  · intro t ht j φ
    exact rayleigh_continuous_layer_weak_constraints Pr Ra v F hF j φ t ht

local notation "H" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure RayleighHorizontalFrequency)
local notation "ScalarBand" => Lp ℂ 2 μH

private noncomputable def reverseAngular (η : H) : H := (2 * Real.pi) • η

private noncomputable def reverseSquare (z : ℝ) (η : H) : ℝ :=
  reverseAngular η 0 ^ 2 + reverseAngular η 1 ^ 2 + z ^ 2

private noncomputable def reversePressure (Pr Ra z : ℝ) (η : H) : ℂ :=
  ((-(Pr * Ra * z / reverseSquare z η) : ℝ) : ℂ) * Complex.I

private noncomputable def reverseSymbol (Pr Ra z : ℝ) (η : H) : Fin 4 → Fin 4 → ℂ :=
  let ξ := reverseAngular η
  let q := reverseSquare z η
  let p := reversePressure Pr Ra z η
  ![![-((Pr * q : ℝ) : ℂ), 0, 0, -(Complex.I * (ξ 0 : ℂ)) * p],
    ![0, -((Pr * q : ℝ) : ℂ), 0, -(Complex.I * (ξ 1 : ℂ)) * p],
    ![0, 0, -((Pr * q : ℝ) : ℂ), -(Complex.I * (z : ℂ)) * p + ((Pr * Ra : ℝ) : ℂ)],
    ![0, 0, 1, -(q : ℂ)] ]

private theorem reverseSymbol_continuous (Pr Ra z : ℝ) (i k : Fin 4) :
    Continuous (fun η => reverseSymbol Pr Ra z η i k) := by
  have hA : Continuous reverseAngular := continuous_const_smul _
  have hx (k : Fin 2) : Continuous (fun η => reverseAngular η k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).comp hA
  have hq : Continuous (reverseSquare z) :=
    (((hx 0).pow 2).add ((hx 1).pow 2)).add continuous_const
  have hp : Continuous (reversePressure Pr Ra z) := by
    by_cases hz : z = 0
    · have hZero : reversePressure Pr Ra z = (fun _ : H => (0 : ℂ)) := by
        funext η
        simp [reversePressure, hz]
      rw [hZero]
      exact continuous_const
    · have hNe (η : H) : reverseSquare z η ≠ 0 := by
        unfold reverseSquare
        positivity
      have hc : Continuous (fun η => -(Pr * Ra * z / reverseSquare z η)) :=
        (continuous_const.div hq hNe).neg
      exact (Complex.continuous_ofReal.comp hc).mul continuous_const
  have hPr : Continuous (fun η => ((Pr * reverseSquare z η : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul hq)
  have hQ : Continuous (fun η => ((reverseSquare z η : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hq
  have hC (k : Fin 2) : Continuous (fun η => (reverseAngular η k : ℂ)) :=
    Complex.continuous_ofReal.comp (hx k)
  fin_cases i <;> fin_cases k <;> simp only [reverseSymbol, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons] <;> first
      | exact continuous_const
      | exact hPr.neg
      | exact hQ.neg
      | exact ((continuous_const.mul (hC _)).neg).mul hp
      | exact (continuous_const.mul hp).add continuous_const

private theorem reverseSymbol_memLp (Pr Ra z R : ℝ) (i k : Fin 4) :
    MemLp ((Metric.closedBall (0 : H) R).indicator (fun η => reverseSymbol Pr Ra z η i k))
      ⊤ μH := by
  let B := Metric.closedBall (0 : H) R
  let F := fun η => reverseSymbol Pr Ra z η i k
  have hF : Continuous F := reverseSymbol_continuous Pr Ra z i k
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : H) R).bddAbove_image hF.norm.continuousOn
  apply memLp_top_of_bound (hF.aestronglyMeasurable.indicator measurableSet_closedBall) (max C 0)
  filter_upwards with η
  by_cases hη : η ∈ B
  · rw [Set.indicator_of_mem hη]
    exact (hC (Set.mem_image_of_mem _ hη)).trans (le_max_left _ _)
  · change ‖B.indicator F η‖ ≤ max C 0
    rw [Set.indicator_of_notMem hη, norm_zero]
    exact le_max_right _ _

private noncomputable def reverseBandMatrix (Pr Ra z R : ℝ) (i k : Fin 4) : Lp ℂ ⊤ μH :=
  (reverseSymbol_memLp Pr Ra z R i k).toLp _

private theorem reverseCut_memLp (b : ContDiffBump (0 : H)) :
    MemLp (fun η => (b η : ℂ)) ⊤ μH := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp b.continuous).aestronglyMeasurable 1
  filter_upwards with η
  change ‖(b η : ℂ)‖ ≤ 1
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg] using b.le_one (x := η)

private noncomputable def reverseCut (b : ContDiffBump (0 : H)) : ScalarBand →L[ℂ] ScalarBand :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 ((reverseCut_memLp b).toLp _)

private theorem reverseCut_ae (b : ContDiffBump (0 : H)) (f : ScalarBand) :
    (reverseCut b f : H → ℂ) =ᵐ[μH] fun η => (b η : ℂ) * f η := by
  have h : (reverseCut b f : H → ℂ) =ᵐ[μH] (fun η => ((reverseCut_memLp b).toLp _) η * f η) :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder ((reverseCut_memLp b).toLp _) f
  refine h.trans ?_
  filter_upwards [(reverseCut_memLp b).coeFn_toLp] with η hη
  change ((reverseCut_memLp b).toLp _) η * f η = _
  rw [hη]

private noncomputable def reverseCoefficient (j : ℤ) (u : RayleighContinuousLayer) : ScalarBand :=
  𝓕 (rayleighLayerSlice j u)

private noncomputable def reverseState (j : ℤ) (b : ContDiffBump (0 : H))
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (t : ℝ) : RayleighBandState :=
  fun i => reverseCut b (reverseCoefficient j (v t.toNNReal i.castSucc))

private theorem reverseState_continuous (j : ℤ) (b : ContDiffBump (0 : H))
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (hv : Continuous v) :
    Continuous (reverseState j b v) := by
  apply continuous_pi
  intro i
  exact (reverseCut b).continuous.comp ((Lp.fourierTransformₗᵢ H ℂ).continuous.comp
    ((rayleighLayerSlice j).continuous.comp ((continuous_apply i.castSucc).comp
      (hv.comp continuous_real_toNNReal))))

private theorem reverseSymbol_apply (Pr Ra z : ℝ) (η : H) (u : Fin 5 → ℂ)
    (hP : -(reverseSquare z η : ℂ) * u 4 =
      Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * u 3) (i : Fin 4) :
    let ξ := reverseAngular η
    let q := reverseSquare z η
    ∑ k : Fin 4, reverseSymbol Pr Ra z η i k * u k.castSucc =
      ![-(Complex.I * (ξ 0 : ℂ)) * u 4 - ((Pr * q : ℝ) : ℂ) * u 0,
        -(Complex.I * (ξ 1 : ℂ)) * u 4 - ((Pr * q : ℝ) : ℂ) * u 1,
        -(Complex.I * (z : ℂ)) * u 4 - ((Pr * q : ℝ) : ℂ) * u 2 + ((Pr * Ra : ℝ) : ℂ) * u 3,
        u 2 - (q : ℂ) * u 3] i := by
  let ξ := reverseAngular η
  let p := reversePressure Pr Ra z η
  obtain ⟨hX, hY, hZ⟩ := rayleigh_benard_spatial_pressure_gradient
    (ξ 0) (ξ 1) z Pr Ra (u 3) (u 4) hP
  change (ξ 0 : ℂ) * u 4 = (ξ 0 : ℂ) * (p * u 3) at hX
  change (ξ 1 : ℂ) * u 4 = (ξ 1 : ℂ) * (p * u 3) at hY
  change (z : ℂ) * u 4 = (z : ℂ) * (p * u 3) at hZ
  fin_cases i <;> simp [reverseSymbol, Fin.sum_univ_four, ξ, p]
  · linear_combination Complex.I * hX
  · linear_combination Complex.I * hY
  · linear_combination Complex.I * hZ
  · ring

private theorem reverseBand_apply_ae (Pr Ra : ℝ) (j : ℤ) (b : ContDiffBump (0 : H))
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (t : ℝ) (i : Fin 4) :
    let z := (j : ℝ) * Real.pi
    let K := reverseBandMatrix Pr Ra z b.rOut
    let c (k : Fin 5) := reverseCoefficient j (v t.toNNReal k)
    ∀ᵐ η ∂μH, rayleighBandGenerator K (reverseState j b v t) i η =
      (b η : ℂ) * ∑ k : Fin 4, reverseSymbol Pr Ra z η i k * c k.castSucc η := by
  let z := (j : ℝ) * Real.pi
  let K := reverseBandMatrix Pr Ra z b.rOut
  let c (k : Fin 5) := reverseCoefficient j (v t.toNNReal k)
  let x := reverseState j b v t
  have hCut (k : Fin 4) : (x k : H → ℂ) =ᵐ[μH] fun η => (b η : ℂ) * c k.castSucc η :=
    reverseCut_ae b (c k.castSucc)
  have hK (k : Fin 4) : (K i k : H → ℂ) =ᵐ[μH]
      (Metric.closedBall (0 : H) b.rOut).indicator (fun η => reverseSymbol Pr Ra z η i k) :=
    (reverseSymbol_memLp Pr Ra z b.rOut i k).coeFn_toLp
  filter_upwards [rayleigh_band_generator_ae K x i, ae_all_iff.mpr hCut, ae_all_iff.mpr hK]
    with η hη hX hM
  rw [hη, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hX k]
  by_cases hB : η ∈ Metric.closedBall (0 : H) b.rOut
  · rw [hM k, Set.indicator_of_mem hB]
    ring
  · have hZero : b η = 0 := b.zero_of_le_dist (le_of_lt (by simpa using hB))
    simp only [hZero, Complex.ofReal_zero, zero_mul, mul_zero]

private theorem reverseCut_pairing (b : ContDiffBump (0 : H)) (c : ScalarBand)
    (g φ : RayleighHorizontalTest) (hφ : ∀ η, (𝓕⁻ φ) η = (b η : ℂ) * g η) :
    (∫ η, g η * reverseCut b c η) = ∫ η, c η * (𝓕⁻ φ) η := by
  apply integral_congr_ae
  filter_upwards [reverseCut_ae b c] with η hη
  rw [hη, hφ]
  ring

private theorem reverseCoefficient_pairing (j : ℤ) (u : RayleighContinuousLayer) (φ : RayleighHorizontalTest) :
    (∫ η, reverseCoefficient j u η * (𝓕⁻ φ) η) = rayleighLayerPairing j u φ := by
  let c : ScalarBand := 𝓕 (rayleighLayerSlice j u)
  have hRep : (fun η => rayleighLayerCoefficient u η j) =ᵐ[μH] (c : H → ℂ) :=
    (rayleigh_layer_slice_fourier j u).symm
  exact weak_pairing_fourier j u φ (c : H → ℂ) hRep

private theorem reverseState_test (j : ℤ) (b : ContDiffBump (0 : H))
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (t : ℝ) (i : Fin 4)
    (g φ : RayleighHorizontalTest) (hφ : ∀ η, (𝓕⁻ φ) η = (b η : ℂ) * g η) :
    rayleighBandTest i g (reverseState j b v t) =
      rayleighLayerPairing j (v t.toNNReal i.castSucc) φ := by
  let u := v t.toNNReal i.castSucc
  have hState : reverseState j b v t i = reverseCut b (reverseCoefficient j u) := rfl
  rw [rayleigh_band_test_apply, hState]
  exact (reverseCut_pairing b (reverseCoefficient j u) g φ hφ).trans (reverseCoefficient_pairing j u φ)

private theorem reverseGenerator_test (Pr Ra : ℝ) (j : ℤ) (b : ContDiffBump (0 : H))
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (hv : RayleighContinuousWeakEvolution Pr Ra v)
    (t : ℝ) (ht : 0 < t) (i : Fin 4) (g φ : RayleighHorizontalTest)
    (hφ : ∀ η, (𝓕⁻ φ) η = (b η : ℂ) * g η) :
    let z := (j : ℝ) * Real.pi
    rayleighBandTest i g (rayleighBandGenerator (reverseBandMatrix Pr Ra z b.rOut)
      (reverseState j b v t)) =
      ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k)
        (rayleighLayerAdjointTests Pr Ra z i φ k) := by
  let z := (j : ℝ) * Real.pi
  let c (k : Fin 5) := reverseCoefficient j (v t.toNNReal k)
  let K := reverseBandMatrix Pr Ra z b.rOut
  let W (k : Fin 5) := rayleighLayerAdjointTests Pr Ra z i φ k
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hP := rayleigh_continuous_fourier_constraints_of_weak Pr Ra (v t.toNNReal) j (hv.2.2 _ ht' j)
  have hRep (k : Fin 5) := rayleigh_layer_slice_fourier j (v t.toNNReal k)
  calc
    _ = ∫ η, g η * rayleighBandGenerator K (reverseState j b v t) i η :=
      rayleigh_band_test_apply i g _
    _ = ∫ η, ∑ k : Fin 5, c k η * (𝓕⁻ (W k)) η := by
      apply integral_congr_ae
      filter_upwards [reverseBand_apply_ae Pr Ra j b v t i, hP, hRep 3, hRep 4]
        with η hη hp h₃ h₄
      have hp' : -(reverseSquare z η : ℂ) * c 4 η = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * c 3 η := by
        change c 3 η = _ at h₃
        change c 4 η = _ at h₄
        rw [h₃, h₄]
        exact hp.2
      have hS := reverseSymbol_apply Pr Ra z η (fun k => c k η) hp' i
      have hAdj := weak_fourierInv_adjoint Pr Ra z i φ η (fun k => c k η)
      change rayleighBandGenerator K (reverseState j b v t) i η =
        (b η : ℂ) * ∑ k : Fin 4, reverseSymbol Pr Ra z η i k * c k.castSucc η at hη
      dsimp only [reverseAngular, reverseSquare] at hS
      rw [hη, hAdj, ← hS, hφ]
      ring
    _ = _ := by
      have hI (k : Fin 5) : Integrable (fun η => c k η * (𝓕⁻ (W k)) η) μH :=
        (Lp.memLp (c k)).integrable_mul ((𝓕⁻ (W k) : RayleighHorizontalTest).memLp 2 (by norm_num) μH)
      rw [integral_finsetSum _ (fun k _ => hI k)]
      apply Finset.sum_congr rfl
      intro k _
      exact weak_pairing_fourier j (v t.toNNReal k) (W k) (c k) (hRep k).symm

private theorem reverseBand_weak (Pr Ra : ℝ) (j : ℤ) (b : ContDiffBump (0 : H))
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (hv : RayleighContinuousWeakEvolution Pr Ra v)
    (i : Fin 4) (g : RayleighHorizontalTest) (a c : ℝ) (ha : 0 < a) (hac : a < c)
    (χ χ' : ℝ → ℝ) (hχ : ∀ t ∈ Set.Icc a c, HasDerivAt χ (χ' t) t)
    (hχ' : ContinuousOn χ' (Set.Icc a c)) (hχa : χ a = 0) (hχc : χ c = 0) :
    let z := (j : ℝ) * Real.pi
    (∫ t in a..c, (χ' t : ℂ) * rayleighBandTest i g (reverseState j b v t) +
      (χ t : ℂ) * rayleighBandTest i g (rayleighBandGenerator (reverseBandMatrix Pr Ra z b.rOut)
        (reverseState j b v t))) = 0 := by
  let ρ (η : H) : ℂ := b η
  have hρ : ρ.HasTemperateGrowth :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g' : RayleighHorizontalTest := SchwartzMap.smulLeftCLM ℂ ρ g
  let φ : RayleighHorizontalTest := 𝓕 g'
  have hφ (η : H) : (𝓕⁻ φ) η = (b η : ℂ) * g η := by
    rw [show 𝓕⁻ φ = g' from fourierInv_fourier_eq g']
    exact SchwartzMap.smulLeftCLM_apply_apply hρ g η
  let χc (t : ℝ) : ℂ := χ t
  let χd (t : ℝ) : ℂ := χ' t
  have hD (t : ℝ) (ht : t ∈ Set.Icc a c) : HasDerivAt χc (χd t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hχ t ht)
  have hC := Complex.continuous_ofReal.comp_continuousOn hχ'
  have hHa : χc a = 0 := by simp [χc, hχa]
  have hHc : χc c = 0 := by simp [χc, hχc]
  have hW := hv.2.1 j i φ a c ha hac χc χd hD hC hHa hHc
  refine Eq.trans ?_ hW
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : a ≤ t := (show t ∈ Set.Icc a c by simpa [Set.uIcc_of_le hac.le] using ht).1
  dsimp only [χc, χd]
  rw [reverseState_test j b v t i g φ hφ, reverseGenerator_test Pr Ra j b v hv t
    (ha.trans_le ht') i g φ hφ]


/-- Two continuous physical weak solutions with the same initial state
have identical velocity and temperature, and identical pressure at positive
times. The proof applies bounded-generator uniqueness after smooth
horizontal localization and exhausts the horizontal frequencies. -/
theorem rayleigh_continuous_layer_weak_unique (Pr Ra : ℝ)
    (v w : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (hv : RayleighContinuousWeakEvolution Pr Ra v)
    (hw : RayleighContinuousWeakEvolution Pr Ra w)
    (hInit : ∀ i : Fin 4, v 0 i.castSucc = w 0 i.castSucc) :
    (∀ (t : ℝ≥0) (i : Fin 4), v t i.castSucc = w t i.castSucc) ∧
      (∀ t : ℝ≥0, 0 < t → v t 4 = w t 4) := by
  let b (n : ℕ) : ContDiffBump (0 : H) :=
    ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  have hBand (j : ℤ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      reverseState j (b n) v t = reverseState j (b n) w t := by
    let z := (j : ℝ) * Real.pi
    let U := reverseState j (b n) v
    let W := reverseState j (b n) w
    have h0 : U 0 = W 0 := by
      funext i
      change reverseCut (b n) (reverseCoefficient j (v (0 : ℝ).toNNReal i.castSucc)) =
        reverseCut (b n) (reverseCoefficient j (w (0 : ℝ).toNNReal i.castSucc))
      rw [Real.toNNReal_zero, hInit i]
    apply rayleigh_band_weak_uniqueness (reverseBandMatrix Pr Ra z (b n).rOut)
      U W (reverseState_continuous j (b n) v hv.1) (reverseState_continuous j (b n) w hw.1) _ h0 ht
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact reverseBand_weak Pr Ra j (b n) v hv
    · exact reverseBand_weak Pr Ra j (b n) w hw
  have hSame (t : ℝ≥0) (i : Fin 4) (j : ℤ) :
      ∀ᵐ η ∂μH, rayleighLayerCoefficient (v t i.castSucc) η j =
        rayleighLayerCoefficient (w t i.castSucc) η j := by
    let V := reverseCoefficient j (v t i.castSucc)
    let W := reverseCoefficient j (w t i.castSucc)
    have hN (n : ℕ) : ∀ᵐ η ∂μH, (b n η : ℂ) * V η = (b n η : ℂ) * W η := by
      have h := congrFun (hBand j n t t.coe_nonneg) i
      change reverseCut (b n) (reverseCoefficient j (v (t : ℝ).toNNReal i.castSucc)) =
        reverseCut (b n) (reverseCoefficient j (w (t : ℝ).toNNReal i.castSucc)) at h
      rw [Real.toNNReal_coe] at h
      filter_upwards [reverseCut_ae (b n) V, reverseCut_ae (b n) W] with η hV hW
      exact hV.symm.trans ((congrArg (fun f : ScalarBand => f η) h).trans hW)
    filter_upwards [ae_all_iff.mpr hN, rayleigh_layer_slice_fourier j (v t i.castSucc),
      rayleigh_layer_slice_fourier j (w t i.castSucc)] with η hA hV hW
    obtain ⟨n, hn⟩ := exists_nat_ge ‖η‖
    have hB : b n η = 1 := (b n).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖η‖ ≤ (n : ℝ) + 1
      linarith)
    have h := hA n
    rw [hB, Complex.ofReal_one, one_mul, one_mul] at h
    exact hV.symm.trans (h.trans hW)
  constructor
  · intro t i
    exact layer_coefficient_injective _ _ (ae_all_iff.mpr (hSame t i))
  · intro t ht
    apply layer_coefficient_injective
    have hAxis : ∀ᵐ η ∂μH, η ≠ 0 := by simp [ae_iff, measure_singleton]
    have hPress (j : ℤ) : ∀ᵐ η ∂μH,
        rayleighLayerCoefficient (v t 4) η j = rayleighLayerCoefficient (w t 4) η j := by
      filter_upwards [hAxis, hSame t 3 j,
        rayleigh_continuous_fourier_constraints_of_weak Pr Ra (v t) j (hv.2.2 t ht j),
        rayleigh_continuous_fourier_constraints_of_weak Pr Ra (w t) j (hw.2.2 t ht j)]
        with η hn hT hp hq
      let ξ := reverseAngular η
      let z := (j : ℝ) * Real.pi
      have hξ : ξ ≠ 0 := smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn
      have hN : reverseSquare z η ≠ 0 := by
        have hNorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        unfold reverseSquare
        change ξ 0 ^ 2 + ξ 1 ^ 2 + z ^ 2 ≠ 0
        rw [← hNorm]
        exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ)) (sq_nonneg _)).ne'
      apply mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hN))
      have hP := hp.2
      rw [show rayleighLayerCoefficient (v t 3) η j = rayleighLayerCoefficient (w t 3) η j from hT] at hP
      exact hP.trans hq.2.symm
    exact ae_all_iff.mpr hPress


/-- A continuous physical weak trajectory with compatible initial data
has an all-frequency Fourier evolution witness. -/
theorem rayleigh_continuous_fourier_evolution_of_weak
    (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (hv : RayleighContinuousWeakEvolution Pr Ra v)
    (hComp : RayleighCompatibleLayerData (fun i : Fin 4 => v 0 i.castSucc)) :
    ∃ F, RayleighContinuousFourierEvolution Pr Ra v F := by
  obtain ⟨w, F, hF, hInit⟩ := rayleigh_continuous_fourier_layer_exists Pr Ra hPr
    (fun i : Fin 4 => v 0 i.castSucc) hComp
  have hw := rayleigh_continuous_weak_evolution_of_fourier Pr Ra w F hF
  obtain ⟨hS, hP⟩ := rayleigh_continuous_layer_weak_unique Pr Ra v w hv hw
    (fun i => (hInit i).symm)
  have hPclosed : IsClosed {t : ℝ≥0 | v t 4 = w t 4} :=
    isClosed_eq ((continuous_apply 4).comp hv.1) ((continuous_apply 4).comp hw.1)
  have hAll : Set.univ ⊆ {t : ℝ≥0 | v t 4 = w t 4} := by
    have hSub : Set.Ioi (0 : ℝ≥0) ⊆ {t : ℝ≥0 | v t 4 = w t 4} := fun t ht => hP t ht
    have hClosure := closure_minimal hSub hPclosed
    rw [closure_Ioi, show Set.Ici (0 : ℝ≥0) = Set.univ by simp] at hClosure
    exact hClosure
  have hEq : v = w := by
    funext t k
    fin_cases k
    · exact hS t 0
    · exact hS t 1
    · exact hS t 2
    · exact hS t 3
    · exact hAll (Set.mem_univ t)
  exact ⟨F, hEq.symm ▸ hF⟩

end Coelestis.ContinuumMechanics
