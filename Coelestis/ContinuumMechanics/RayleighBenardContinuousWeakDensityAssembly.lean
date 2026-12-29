import Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakAssembly
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# FL-20 · Vertical Fourier approximation of reflected-layer tests

On the period-two reflected layer, the signed Fourier cutoffs of a
twice continuously differentiable vertical test converge with its first
and second vertical derivatives in normalized Haar L². The frequency
multiplier uses the physical vertical coordinate. Completeness and dominated
convergence give the same approximation in the spacetime L² derivative norms.
A Hölder L² pairing then extends the actual Cartesian weak equations from
one signed Fourier mode to any smooth periodic vertical factor multiplied
by a moving horizontal Schwartz test.
-/

set_option autoImplicit false
open MeasureTheory Set Filter LineDeriv
open scoped Topology ENNReal BigOperators NNReal InnerProductSpace lp SchwartzMap LineDeriv Laplacian

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

local notation "X" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => AddCircle.haarAddCircle (T := (2 : ℝ))
local notation "Vertical" => Lp ℂ 2 ν

/-- The modes kept by the symmetric cutoff in the period-two vertical variable. -/
def rayleighVerticalModes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Finite vertical Fourier synthesis as a vector in normalized Haar L². -/
noncomputable def rayleighVerticalCutoff (N : ℕ) (f : Vertical) : Vertical :=
  ∑ j ∈ rayleighVerticalModes N, AddCircle.fourierCoeff f j • AddCircle.fourierLp 2 j

private theorem verticalModes_tendsto : Tendsto rayleighVerticalModes atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro n m hnm j hj
    have hnm' : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hnm
    have h := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨(neg_le_neg hnm').trans h.1, h.2.trans hnm'⟩
  · intro j
    refine ⟨j.natAbs, Finset.mem_Icc.mpr ?_⟩
    omega

private theorem verticalCutoff_tendsto (f : Vertical) :
    Tendsto (fun N => rayleighVerticalCutoff N f) atTop (𝓝 f) :=
  (AddCircle.hasSum_fourier_series_L2 f).comp verticalModes_tendsto

private theorem verticalDerivativeCoeff (f g : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (j : ℤ) :
    AddCircle.fourierCoeff g j =
      ((Real.pi : ℂ) * Complex.I * (j : ℂ)) * AddCircle.fourierCoeff f j := by
  let frequency : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
  let u (z : ℝ) : ℂ := AddCircle.fourier (-j) (z : Circle₂)
  let v (z : ℝ) : ℂ := f (z : Circle₂)
  let v' (z : ℝ) : ℂ := g (z : Circle₂)
  have hu (z : ℝ) : HasDerivAt u (-frequency * u z) z := by
    convert AddCircle.hasDerivAt_fourier_neg 2 j z using 1
    unfold frequency u
    push_cast
    ring
  have hv (z : ℝ) : HasDerivAt v (v' z) z := hfg z
  have huc : Continuous u := (AddCircle.differentiable_fourier 2 (-j)).continuous
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt
  have hv'c : Continuous v' := g.continuous.comp (AddCircle.continuous_mk' 2)
  have h0 : ((0 : ℝ) : Circle₂) = ((2 : ℝ) : Circle₂) := by
    simpa only [zero_add] using (AddCircle.coe_add_period (p := (2 : ℝ)) 0).symm
  have hu02 : u 0 = u 2 := congrArg (AddCircle.fourier (-j)) h0
  have hv02 : v 0 = v 2 := congrArg f h0
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2) huc.continuousOn hvc.continuousOn
    (fun z _ => hu z) (fun z _ => hv z)
    ((continuous_const.mul huc).intervalIntegrable 0 2) (hv'c.intervalIntegrable 0 2)
  rw [← hu02, ← hv02, sub_self, zero_sub] at hIBP
  simp_rw [mul_assoc] at hIBP
  rw [intervalIntegral.integral_const_mul, neg_mul, neg_neg] at hIBP
  rw [AddCircle.fourierCoeff_eq_intervalIntegral g j 0,
    AddCircle.fourierCoeff_eq_intervalIntegral f j 0]
  simp only [zero_add, smul_eq_mul]
  change (1 / (2 : ℝ)) • (∫ z in 0..2, u z * v' z) =
    frequency * ((1 / (2 : ℝ)) • ∫ z in 0..2, u z * v z)
  rw [hIBP, Complex.real_smul, Complex.real_smul]
  ring

/-- The Fourier cutoff and both of its classical normal derivatives converge
in L² to the test and its corresponding derivatives. The two derivative
identities differentiate the periodic lifts in the physical coordinate. -/
theorem rayleigh_vertical_smooth_cutoffs (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z) :
    let T := ContinuousMap.toLp 2 ν ℂ
    let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    Tendsto (fun N => rayleighVerticalCutoff N (T f)) atTop (𝓝 (T f)) ∧
    Tendsto (fun N => ∑ j ∈ rayleighVerticalModes N,
      (frequency j * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) atTop (𝓝 (T g)) ∧
    Tendsto (fun N => ∑ j ∈ rayleighVerticalModes N,
      ((frequency j)^2 * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) atTop (𝓝 (T h)) := by
  dsimp only
  refine ⟨verticalCutoff_tendsto _, ?_, ?_⟩
  · simpa only [rayleighVerticalCutoff, AddCircle.fourierCoeff_toLp, verticalDerivativeCoeff f g hfg]
      using verticalCutoff_tendsto (ContinuousMap.toLp 2 ν ℂ g)
  · have hCoeff (j : ℤ) :
        AddCircle.fourierCoeff h j =
          ((Real.pi : ℂ) * Complex.I * (j : ℂ))^2 * AddCircle.fourierCoeff f j := by
      rw [verticalDerivativeCoeff g h hgh, verticalDerivativeCoeff f g hfg, pow_two]
      ring
    simpa only [rayleighVerticalCutoff, AddCircle.fourierCoeff_toLp, hCoeff]
      using verticalCutoff_tendsto (ContinuousMap.toLp 2 ν ℂ h)

open scoped InnerProductSpace in
private theorem verticalCutoff_eq_inner (N : ℕ) (f : Vertical) :
    rayleighVerticalCutoff N f =
      ∑ j ∈ rayleighVerticalModes N,
        ⟪(AddCircle.fourierBasis (T := (2 : ℝ))) j, f⟫_ℂ •
          (AddCircle.fourierBasis (T := (2 : ℝ))) j := by
  simp only [rayleighVerticalCutoff, ← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply,
    AddCircle.coe_fourierBasis]

open scoped InnerProductSpace in
private theorem verticalCutoff_criterion (N : ℕ) :
    Continuous (rayleighVerticalCutoff N) ∧ ∀ f, ‖rayleighVerticalCutoff N f‖ ≤ ‖f‖ := by
  let b := AddCircle.fourierBasis (T := (2 : ℝ))
  constructor
  · rw [show rayleighVerticalCutoff N = fun f =>
        ∑ j ∈ rayleighVerticalModes N, ⟪b j, f⟫_ℂ • b j from funext (verticalCutoff_eq_inner N)]
    apply continuous_finsetSum
    intro j _
    have hInner : Continuous (fun f : Vertical => ⟪b j, f⟫_ℂ) :=
      continuous_const.inner (continuous_id : Continuous (fun f : Vertical => f))
    exact hInner.smul continuous_const
  · intro f
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [verticalCutoff_eq_inner, @norm_sq_eq_re_inner ℂ, b.orthonormal.inner_sum]
    have hRe (z : ℂ) : RCLike.re (starRingEnd ℂ z * z) = ‖z‖ ^ 2 := by
      change (starRingEnd ℂ z * z).re = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa only [map_sum, hRe] using
      (b.orthonormal.sum_inner_products_le (s := rayleighVerticalModes N) (x := f))

/-- The same vertical cutoffs converge in spacetime L², expressed by the
integral of the squared vertical L² error. The outer measure can include
time and horizontal position, and no finite-measure assumption is needed. -/
theorem rayleigh_vertical_spacetime_cutoffs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → Vertical) (hf : MemLp f 2 μ) :
    Tendsto (fun N => ∫ w, ‖rayleighVerticalCutoff N (f w) - f w‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hMeas := hf.aestronglyMeasurable
  have hSq := (memLp_two_iff_integrable_sq_norm hMeas).mp hf
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun N w => ‖rayleighVerticalCutoff N (f w) - f w‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun w => 4 * ‖f w‖ ^ 2)
      (fun N => ((((verticalCutoff_criterion N).1.comp_aestronglyMeasurable hMeas).sub hMeas).norm.pow 2))
      (hSq.const_mul 4)
      (fun N => ae_of_all _ (fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h := (norm_sub_le (rayleighVerticalCutoff N (f w)) (f w)).trans
          (add_le_add ((verticalCutoff_criterion N).2 (f w)) le_rfl)
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)))
      (ae_of_all _ (fun w => by
        have hConst : Tendsto (fun _ : ℕ => f w) atTop (𝓝 (f w)) := tendsto_const_nhds
        have h := ((verticalCutoff_tendsto (f w)).sub hConst).norm.pow 2
        simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h)))

/-- Each cutoff is a genuine trigonometric polynomial, with the first and
second derivatives given by multiplication of its coefficients by the
physical angular frequency and its square. -/
theorem rayleigh_vertical_cutoff_derivatives (N : ℕ) (a : ℤ → ℂ) (z : ℝ) :
    let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    let p (k : ℕ) (y : ℝ) := ∑ j ∈ rayleighVerticalModes N,
      ((frequency j)^k * a j) * AddCircle.fourier j (y : Circle₂)
    HasDerivAt (p 0) (p 1 z) z ∧ HasDerivAt (p 1) (p 2 z) z := by
  dsimp only
  have h (k : ℕ) : HasDerivAt
      (fun y : ℝ => ∑ j ∈ rayleighVerticalModes N,
        (((Real.pi : ℂ) * Complex.I * (j : ℂ)) ^ k * a j) * AddCircle.fourier j (y : Circle₂))
      (∑ j ∈ rayleighVerticalModes N,
        (((Real.pi : ℂ) * Complex.I * (j : ℂ)) ^ (k + 1) * a j) * AddCircle.fourier j (z : Circle₂))
      z := by
    apply HasDerivAt.fun_sum
    intro j _
    convert (AddCircle.hasDerivAt_fourier 2 j z).const_mul
      (((Real.pi : ℂ) * Complex.I * (j : ℂ)) ^ k * a j) using 1
    push_cast
    rw [pow_succ]
    ring
  exact ⟨h 0, h 1⟩

/-- A vertical weak functional continuous in the three L² test slots
extends from finite Fourier tests to a smooth periodic vertical test.
The three slots correspond to the test, its first derivative and its
second derivative. -/
theorem rayleigh_vertical_weak_test_limit (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z)
    (L : Vertical × Vertical × Vertical → ℂ) (hL : Continuous L)
    (hFinite : let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
      ∀ N : ℕ, L (rayleighVerticalCutoff N (ContinuousMap.toLp 2 ν ℂ f),
        ∑ j ∈ rayleighVerticalModes N, (frequency j * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j,
        ∑ j ∈ rayleighVerticalModes N, ((frequency j)^2 * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) = 0) :
    L (ContinuousMap.toLp 2 ν ℂ f, ContinuousMap.toLp 2 ν ℂ g, ContinuousMap.toLp 2 ν ℂ h) = 0 := by
  obtain ⟨hF, hG, hH⟩ := rayleigh_vertical_smooth_cutoffs f g h hfg hgh
  dsimp only at hF hG hH hFinite
  have hLimit := hL.continuousAt.tendsto.comp (hF.prodMk_nhds (hG.prodMk_nhds hH))
  simp only [Function.comp_def, hFinite] at hLimit
  exact tendsto_nhds_unique hLimit tendsto_const_nhds

/-- A bounded linear weak functional vanishing on each signed Fourier
mode and its derivative slots vanishes on every smooth periodic vertical
test with the corresponding derivative slots. -/
theorem rayleigh_vertical_weak_mode_density (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z)
    (L : Vertical × Vertical × Vertical →L[ℂ] ℂ)
    (hMode : let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
      ∀ j : ℤ, L (AddCircle.fourierLp 2 j, frequency j • AddCircle.fourierLp 2 j,
        (frequency j)^2 • AddCircle.fourierLp 2 j) = 0) :
    L (ContinuousMap.toLp 2 ν ℂ f, ContinuousMap.toLp 2 ν ℂ g, ContinuousMap.toLp 2 ν ℂ h) = 0 := by
  apply rayleigh_vertical_weak_test_limit f g h hfg hgh L L.continuous
  dsimp only at hMode ⊢
  intro N
  let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
  let mode (j : ℤ) : Vertical × Vertical × Vertical :=
    (AddCircle.fourierLp 2 j, frequency j • AddCircle.fourierLp 2 j,
      (frequency j)^2 • AddCircle.fourierLp 2 j)
  have hSum : (∑ j ∈ rayleighVerticalModes N, AddCircle.fourierCoeff f j • mode j) =
      (rayleighVerticalCutoff N (ContinuousMap.toLp 2 ν ℂ f),
        ∑ j ∈ rayleighVerticalModes N, (frequency j * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j,
        ∑ j ∈ rayleighVerticalModes N, ((frequency j)^2 * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, mode, rayleighVerticalCutoff,
        AddCircle.fourierCoeff_toLp, smul_smul, mul_comm (AddCircle.fourierCoeff f _)]
  change L _ = 0
  rw [← hSum, map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    have hj : L (mode j) = 0 := hMode j
    simp only [map_smul, hj, smul_zero]

/-- Smooth vertical tests may vary with the outer spacetime parameter.
If the test and its two vertical derivatives are square integrable in
spacetime, the same cutoffs approximate all three in that norm. -/
theorem rayleigh_vertical_spacetime_smooth_cutoffs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f g h : Ω → C(Circle₂, ℂ))
    (hfg : ∀ w : Ω, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => f w (y : Circle₂)) (g w (z : Circle₂)) z)
    (hgh : ∀ w : Ω, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => g w (y : Circle₂)) (h w (z : Circle₂)) z)
    (hf : MemLp (fun w => ContinuousMap.toLp 2 ν ℂ (f w)) 2 μ)
    (hg : MemLp (fun w => ContinuousMap.toLp 2 ν ℂ (g w)) 2 μ)
    (hh : MemLp (fun w => ContinuousMap.toLp 2 ν ℂ (h w)) 2 μ) :
    let T := ContinuousMap.toLp 2 ν ℂ
    let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    let p (k N : ℕ) (w : Ω) : Vertical := ∑ j ∈ rayleighVerticalModes N,
      ((frequency j)^k * AddCircle.fourierCoeff (f w) j) • AddCircle.fourierLp 2 j
    Tendsto (fun N => ∫ w, ‖p 0 N w - T (f w)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ w, ‖p 1 N w - T (g w)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ w, ‖p 2 N w - T (h w)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  dsimp only
  have hFirst (w : Ω) (j : ℤ) : AddCircle.fourierCoeff (g w) j =
      ((Real.pi : ℂ) * Complex.I * (j : ℂ)) * AddCircle.fourierCoeff (f w) j :=
    verticalDerivativeCoeff (f w) (g w) (hfg w) j
  have hSecond (w : Ω) (j : ℤ) : AddCircle.fourierCoeff (h w) j =
      ((Real.pi : ℂ) * Complex.I * (j : ℂ))^2 * AddCircle.fourierCoeff (f w) j := by
    rw [verticalDerivativeCoeff (g w) (h w) (hgh w), hFirst, pow_two]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rayleighVerticalCutoff, AddCircle.fourierCoeff_toLp, pow_zero, one_mul]
      using rayleigh_vertical_spacetime_cutoffs _ hf
  · simpa only [rayleighVerticalCutoff, AddCircle.fourierCoeff_toLp, hFirst, pow_one]
      using rayleigh_vertical_spacetime_cutoffs _ hg
  · simpa only [rayleighVerticalCutoff, AddCircle.fourierCoeff_toLp, hSecond]
      using rayleigh_vertical_spacetime_cutoffs _ hh

/-- The conjugate of the physical layer pairing, linear in the vertical
test. The horizontal factor and layer field appear conjugated, which
allows the same Fourier index in the weak equation and in the vertical test. -/
noncomputable def rayleighLayerVerticalPairing (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) : Vertical →L[ℂ] ℂ :=
  innerSL ℂ ((ContinuousLinearMap.lsmul ℂ ℂ (E := Vertical)).lpPairing μH 2 2 (φ.toLp 2) u)

/-- The layer test pairing is the conjugate of the horizontal integral of
the Schwartz test times the vertical L² inner product. -/
theorem rayleigh_layer_vertical_pairing_integral (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) (ψ : Vertical) :
    rayleighLayerVerticalPairing u φ ψ =
      starRingEnd ℂ (∫ x : X, φ x * ⟪ψ, u x⟫_ℂ ∂μH) := by
  let B := ContinuousLinearMap.lsmul ℂ ℂ (E := Vertical)
  let P := (φ.toLp 2 : Lp ℂ 2 μH)
  have hInt : Integrable (fun x => P x • u x) μH :=
    (L1.integrable_coeFn (B.holder 1 P u)).congr (B.coeFn_holder P u)
  have hComp := (innerSL ℂ ψ).integral_comp_comm hInt
  have hEval : ⟪ψ, B.lpPairing μH 2 2 P u⟫_ℂ = ∫ x : X, φ x * ⟪ψ, u x⟫_ℂ ∂μH := by
    rw [B.lpPairing_eq_integral, ← innerSL_apply_apply]
    change (innerSL ℂ ψ) (∫ x, P x • u x) = _
    rw [← hComp]
    apply integral_congr_ae
    filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0) μH] with x hx
    change P x = φ x at hx
    rw [innerSL_apply_apply, inner_smul_right, hx]
  calc
    _ = starRingEnd ℂ ⟪ψ, B.lpPairing μH 2 2 P u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = _ := congrArg (starRingEnd ℂ) hEval

private theorem verticalPairing_mode (j : ℤ) (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) :
    rayleighLayerVerticalPairing u φ (AddCircle.fourierLp 2 j) =
      starRingEnd ℂ (rayleighLayerPairing j u φ) := by
  rw [rayleigh_layer_vertical_pairing_integral]
  congr 1
  let b := AddCircle.fourierBasis (T := (2 : ℝ))
  let L : Vertical →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp
    b.repr.toLinearIsometry.toContinuousLinearMap
  have hSlice := L.coeFn_compLpL (p := 2) (μ := μH) u
  apply integral_congr_ae
  filter_upwards [hSlice] with x hx
  change rayleighLayerSlice j u x = b.repr (u x) j at hx
  rw [← AddCircle.coe_fourierBasis, ← b.repr_apply_apply, hx]
  exact mul_comm _ _

private theorem verticalPairing_continuous :
    Continuous (fun x : RayleighContinuousLayer × RayleighHorizontalTest =>
      rayleighLayerVerticalPairing x.1 x.2) := by
  let B := (ContinuousLinearMap.lsmul ℂ ℂ (E := Vertical)).lpPairing μH 2 2
  let toLp := SchwartzMap.toLpCLM (E := X) ℂ ℂ 2 μH
  have hφ : Continuous (fun x : RayleighContinuousLayer × RayleighHorizontalTest => toLp x.2) :=
    toLp.continuous.comp continuous_snd
  have hU : Continuous (fun x : RayleighContinuousLayer × RayleighHorizontalTest => B (toLp x.2) x.1) :=
    (B.continuous.comp hφ).clm_apply continuous_fst
  exact (innerSL ℂ).continuous.comp hU

private theorem verticalPairing_add (u : RayleighContinuousLayer) (φ ψ : RayleighHorizontalTest)
    (ζ : Vertical) :
    rayleighLayerVerticalPairing u (φ + ψ) ζ =
      rayleighLayerVerticalPairing u φ ζ + rayleighLayerVerticalPairing u ψ ζ := by
  let B := (ContinuousLinearMap.lsmul ℂ ℂ (E := Vertical)).lpPairing μH 2 2
  let T := SchwartzMap.toLpCLM (E := X) ℂ ℂ 2 μH
  change ⟪B (T (φ + ψ)) u, ζ⟫_ℂ = ⟪B (T φ) u, ζ⟫_ℂ + ⟪B (T ψ) u, ζ⟫_ℂ
  rw [map_add, map_add, add_apply, inner_add_left]

private theorem verticalPairing_smul (u : RayleighContinuousLayer) (a : ℂ)
    (φ : RayleighHorizontalTest) (ζ : Vertical) :
    rayleighLayerVerticalPairing u (a • φ) ζ =
      starRingEnd ℂ a * rayleighLayerVerticalPairing u φ ζ := by
  let B := (ContinuousLinearMap.lsmul ℂ ℂ (E := Vertical)).lpPairing μH 2 2
  let T := SchwartzMap.toLpCLM (E := X) ℂ ℂ 2 μH
  change ⟪B (T (a • φ)) u, ζ⟫_ℂ = starRingEnd ℂ a * ⟪B (T φ) u, ζ⟫_ℂ
  rw [map_smul, map_smul, smul_apply, inner_smul_left]

private def rayleighWeakVerticalDiffusivity (Pr : ℝ) (i : Fin 4) : ℝ :=
  if i = 3 then 1 else Pr

private theorem verticalAdjoint_decomposition (Pr Ra β : ℝ) (i : Fin 4)
    (φ : RayleighHorizontalTest) (k : Fin 5) :
    rayleighLayerAdjointTests Pr Ra β i φ k =
      rayleighLayerAdjointTests Pr Ra 0 i φ k +
        ((if i = 2 ∧ k = 4 then -(Complex.I * (β : ℂ)) else 0) : ℂ) • φ +
        ((if k = i.castSucc then -((rayleighWeakVerticalDiffusivity Pr i : ℝ) : ℂ) * (β : ℂ)^2
          else 0) : ℂ) • φ := by
  fin_cases i <;> fin_cases k <;>
    simp [rayleighLayerAdjointTests, rayleighWeakVerticalDiffusivity, smul_smul, sub_eq_add_neg]

private theorem verticalAdjoint_continuous (Pr Ra : ℝ) (i : Fin 4) (k : Fin 5) :
    Continuous fun φ : RayleighHorizontalTest => rayleighLayerAdjointTests Pr Ra 0 i φ k := by
  have hLap : Continuous (fun φ : RayleighHorizontalTest => Δ φ) :=
    (laplacianCLM ℝ X RayleighHorizontalTest).continuous
  have hDir (x : X) : Continuous (fun φ : RayleighHorizontalTest => ∂_{x} φ) :=
    continuous_lineDerivOp x
  fin_cases i <;> fin_cases k <;> simp [rayleighLayerAdjointTests]
  all_goals
    first
    | exact hDir _
    | exact continuous_const
    | exact continuous_id
    | exact hLap
    | exact continuous_const.smul hLap
    | exact (continuous_const : Continuous (fun _ : RayleighHorizontalTest => (Pr * Ra : ℂ))).smul
        (continuous_id : Continuous (fun x : RayleighHorizontalTest => x))

private noncomputable def verticalWeakAt (Pr Ra : ℝ) (i : Fin 4)
    (u : Fin 5 → RayleighContinuousLayer) (φ φ' : RayleighHorizontalTest) :
    Vertical × Vertical × Vertical →L[ℂ] ℂ :=
  let κ := rayleighWeakVerticalDiffusivity Pr i
  let P := rayleighLayerVerticalPairing
  let E₀ := ContinuousLinearMap.fst ℂ Vertical (Vertical × Vertical)
  let E₁ := (ContinuousLinearMap.fst ℂ Vertical Vertical).comp
    (ContinuousLinearMap.snd ℂ Vertical (Vertical × Vertical))
  let E₂ := (ContinuousLinearMap.snd ℂ Vertical Vertical).comp
    (ContinuousLinearMap.snd ℂ Vertical (Vertical × Vertical))
  (P (u i.castSucc) φ').comp E₀ +
    (∑ k : Fin 5, (P (u k) (rayleighLayerAdjointTests Pr Ra 0 i φ k)).comp E₀) +
    (if i = 2 then (P (u 4) φ).comp E₁ else 0) +
    (κ : ℂ) • (P (u i.castSucc) φ).comp E₂

private theorem verticalWeakAt_apply (Pr Ra : ℝ) (i : Fin 4)
    (u : Fin 5 → RayleighContinuousLayer) (φ φ' : RayleighHorizontalTest) (p q r : Vertical) :
    let P := rayleighLayerVerticalPairing
    verticalWeakAt Pr Ra i u φ φ' (p,q,r) =
      P (u i.castSucc) φ' p +
      (∑ k : Fin 5, P (u k) (rayleighLayerAdjointTests Pr Ra 0 i φ k) p) +
      (if i = 2 then P (u 4) φ q else 0) +
      (rayleighWeakVerticalDiffusivity Pr i : ℂ) * P (u i.castSucc) φ r := by
  dsimp only [verticalWeakAt]
  by_cases hi : i = 2 <;>
    simp only [hi, ite_true, ite_false, add_apply, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, zero_apply] <;> rfl

set_option maxHeartbeats 2500000 in
private theorem verticalWeakAt_continuous (Pr Ra : ℝ) (i : Fin 4) (a b : ℝ)
    (U : ℝ → Fin 5 → RayleighContinuousLayer)
    (hU : ∀ k : Fin 5, ContinuousOn (fun t => U t k) (Set.Icc a b))
    (φ φ' : ℝ → RayleighHorizontalTest)
    (hφ : ContinuousOn φ (Set.Icc a b)) (hφ' : ContinuousOn φ' (Set.Icc a b)) :
    ContinuousOn (fun t => verticalWeakAt Pr Ra i (U t) (φ t) (φ' t)) (Set.Icc a b) := by
  let κ := rayleighWeakVerticalDiffusivity Pr i
  let P := rayleighLayerVerticalPairing
  let E₀ := ContinuousLinearMap.fst ℂ Vertical (Vertical × Vertical)
  let E₁ := (ContinuousLinearMap.fst ℂ Vertical Vertical).comp
    (ContinuousLinearMap.snd ℂ Vertical (Vertical × Vertical))
  let E₂ := (ContinuousLinearMap.snd ℂ Vertical Vertical).comp
    (ContinuousLinearMap.snd ℂ Vertical (Vertical × Vertical))
  have hPC (k : Fin 5) (ψ : ℝ → RayleighHorizontalTest) (hψ : ContinuousOn ψ (Set.Icc a b)) :
      ContinuousOn (fun t => P (U t k) (ψ t)) (Set.Icc a b) := by
    have hPair : ContinuousOn (fun t => (U t k, ψ t)) (Set.Icc a b) := (hU k).prodMk hψ
    have h : ContinuousOn ((fun x : RayleighContinuousLayer × RayleighHorizontalTest =>
        rayleighLayerVerticalPairing x.1 x.2) ∘ fun t => (U t k, ψ t)) (Set.Icc a b) :=
      verticalPairing_continuous.comp_continuousOn hPair
    exact h
  have hCompose (K : Vertical × Vertical × Vertical →L[ℂ] Vertical)
      (A : ℝ → Vertical →L[ℂ] ℂ) (hA : ContinuousOn A (Set.Icc a b)) :
      ContinuousOn (fun t => (A t).comp K) (Set.Icc a b) :=
    ((ContinuousLinearMap.compL ℂ (Vertical × Vertical × Vertical) Vertical ℂ).flip K).continuous.comp_continuousOn hA
  have hC₀ := hCompose E₀ _ (hPC i.castSucc φ' hφ')
  have hCsum : ContinuousOn (fun t => ∑ k : Fin 5,
      (P (U t k) (rayleighLayerAdjointTests Pr Ra 0 i (φ t) k)).comp E₀) (Set.Icc a b) :=
    continuousOn_finsetSum _ (fun k _ =>
      hCompose E₀ _ (hPC k _ ((verticalAdjoint_continuous Pr Ra i k).comp_continuousOn hφ)))
  have hC₁ : ContinuousOn (fun t => if i = 2 then (P (U t 4) (φ t)).comp E₁ else 0)
      (Set.Icc a b) := by
    split_ifs
    · exact hCompose E₁ _ (hPC 4 φ hφ)
    · exact continuousOn_const
  have hC₂ := (hCompose E₂ _ (hPC i.castSucc φ hφ)).const_smul (κ : ℂ)
  exact ((hC₀.add hCsum).add hC₁).add hC₂

set_option maxHeartbeats 2500000 in
private theorem verticalWeakAt_mode (Pr Ra : ℝ) (i : Fin 4)
    (u : Fin 5 → RayleighContinuousLayer) (φ φ' : RayleighHorizontalTest) (j : ℤ) :
    let frequency : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    let e := AddCircle.fourierLp (T := (2 : ℝ)) 2 j
    let β := (j : ℝ) * Real.pi
    verticalWeakAt Pr Ra i u φ φ' (e, frequency • e, frequency^2 • e) =
      starRingEnd ℂ (rayleighLayerPairing j (u i.castSucc) φ' +
        ∑ k : Fin 5, rayleighLayerPairing j (u k)
          (rayleighLayerAdjointTests Pr Ra β i φ k)) := by
  let κ := rayleighWeakVerticalDiffusivity Pr i
  let P := rayleighLayerVerticalPairing
  let β := (j : ℝ) * Real.pi
  let frequency : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
  let e := AddCircle.fourierLp (T := (2 : ℝ)) 2 j
  have hβ : starRingEnd ℂ (-(Complex.I * (β : ℂ))) = frequency := by
    simp [β, frequency, mul_comm] <;> ring
  have hβ₂ : starRingEnd ℂ (-(κ : ℂ) * (β : ℂ)^2) = (κ : ℂ) * frequency^2 := by
    simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal]
    unfold β frequency
    push_cast
    linear_combination (-(κ : ℂ) * ((j : ℂ) * Real.pi)^2) * Complex.I_sq
  change verticalWeakAt Pr Ra i u φ φ' (e, frequency • e, frequency^2 • e) =
    starRingEnd ℂ (rayleighLayerPairing j (u i.castSucc) φ' +
      ∑ k : Fin 5, rayleighLayerPairing j (u k) (rayleighLayerAdjointTests Pr Ra β i φ k))
  rw [verticalWeakAt_apply]
  simp only [map_add, map_sum, ← verticalPairing_mode]
  change _ = _ + ∑ k : Fin 5, P (u k) (rayleighLayerAdjointTests Pr Ra β i φ k) e
  dsimp only [P]
  simp only [verticalAdjoint_decomposition Pr Ra β i φ, verticalPairing_add, verticalPairing_smul,
    Finset.sum_add_distrib]
  have hPress : (∑ k : Fin 5,
      starRingEnd ℂ (if i = 2 ∧ k = 4 then -(Complex.I * (β : ℂ)) else 0) *
        P (u k) φ e) =
      if i = 2 then P (u 4) φ (frequency • e) else 0 := by
    by_cases hi : i = 2
    · rw [ite_eq_left hi, Finset.sum_eq_single (4 : Fin 5)]
      · simp only [hi, true_and, ite_true, hβ, map_smul, smul_eq_mul]
      · intro k _ hk
        simp only [hi, true_and, ite_eq_right hk, map_zero, zero_mul]
      · simp
    · simp only [hi, false_and, ite_false, map_zero, zero_mul, Finset.sum_const_zero]
  have hDiff : (∑ k : Fin 5,
      starRingEnd ℂ (if k = i.castSucc then -(κ : ℂ) * (β : ℂ)^2 else 0) *
        P (u k) φ e) =
      (κ : ℂ) * P (u i.castSucc) φ (frequency^2 • e) := by
    rw [Finset.sum_eq_single i.castSucc]
    · simp only [ite_true, hβ₂, map_smul, smul_eq_mul, mul_assoc]
    · intro k _ hk
      simp only [ite_eq_right hk, map_zero, zero_mul]
    · simp
  simp only [P] at hPress hDiff
  rw [hPress, hDiff]
  ring

set_option maxHeartbeats 2000000 in
/-- The Cartesian weak momentum and heat equations tested against a moving
horizontal Schwartz field and any twice continuously differentiable
periodic vertical factor. The pairing is the conjugate weak pairing; its
vertical derivatives are taken in the physical coordinate. -/
theorem rayleigh_continuous_layer_weak_smooth_vertical_test (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (φ φ' : ℝ → RayleighHorizontalTest)
    (hφ : ContinuousOn φ (Set.Icc a b)) (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (φ s).toLp 1) ((φ' t).toLp 1) t)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z) :
    let T := ContinuousMap.toLp 2 ν ℂ
    let P := rayleighLayerVerticalPairing
    ∫ t in a..b, P (v t.toNNReal i.castSucc) (φ' t) (T f) +
      (∑ k : Fin 5, P (v t.toNNReal k) (rayleighLayerAdjointTests Pr Ra 0 i (φ t) k) (T f)) +
      (if i = 2 then P (v t.toNNReal 4) (φ t) (T g) else 0) +
      ((if i = 3 then 1 else Pr : ℝ) : ℂ) * P (v t.toNNReal i.castSucc) (φ t) (T h) = 0 := by
  let U (t : ℝ) (k : Fin 5) := v t.toNNReal k
  let W (t : ℝ) := verticalWeakAt Pr Ra i (U t) (φ t) (φ' t)
  let L : Vertical × Vertical × Vertical →L[ℂ] ℂ := ∫ t in a..b, W t
  have hU (k : Fin 5) : ContinuousOn (fun t => U t k) (Set.Icc a b) :=
    ((continuous_apply k).comp (hF.1.comp continuous_real_toNNReal)).continuousOn
  have hIW : IntervalIntegrable W volume a b :=
    (verticalWeakAt_continuous Pr Ra i a b U hU φ φ' hφ hφ').intervalIntegrable_of_Icc hab
  have hMode (j : ℤ) :
      let frequency : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
      let e := AddCircle.fourierLp (T := (2 : ℝ)) 2 j
      L (e, frequency • e, frequency^2 • e) = 0 := by
    let e := AddCircle.fourierLp (T := (2 : ℝ)) 2 j
    let frequency : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    change L (e, frequency • e, frequency^2 • e) = 0
    unfold L
    rw [ContinuousLinearMap.intervalIntegral_apply hIW]
    have hWeak := rayleigh_continuous_layer_weak_moving_test Pr Ra v F hF j i a b ha hab
      φ φ' hφ hφ' hDeriv hφa hφb
    have hStar := congrArg (starRingEnd ℂ) hWeak
    rw [map_zero, ← intervalIntegral.intervalIntegral_conj] at hStar
    exact (intervalIntegral.integral_congr (fun t _ => verticalWeakAt_mode Pr Ra i (U t) (φ t) (φ' t) j)).trans hStar
  have hClosed := rayleigh_vertical_weak_mode_density f g h hfg hgh L hMode
  unfold L at hClosed
  rw [ContinuousLinearMap.intervalIntegral_apply hIW] at hClosed
  simpa only [W, verticalWeakAt_apply, U, rayleighWeakVerticalDiffusivity] using hClosed

end Coelestis.ContinuumMechanics
