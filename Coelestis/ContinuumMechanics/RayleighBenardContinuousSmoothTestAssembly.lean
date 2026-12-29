import Coelestis.ContinuumMechanics.RayleighBenardContinuousGeneralWeakAssembly
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-!
# FL-20 · Smooth periodic tests for the continuous weak layer problem

Tests are smooth horizontal Schwartz profiles taking values in continuous
functions of the period-two vertical coordinate. They are supported in a
compact horizontal set and an open positive-time interval. Time
differentiation in horizontal L¹ and the first two vertical derivatives are
specified by corresponding profiles. The bounded vertical coefficient map
commutes with time differentiation and horizontal derivatives.
-/

set_option autoImplicit false
open MeasureTheory Set Filter LineDeriv
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators lp SchwartzMap Laplacian LineDeriv Distributions

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

local notation "X" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => AddCircle.haarAddCircle (T := (2 : ℝ))
local notation "Vertical" => Lp ℂ 2 ν
local notation "Layer" => RayleighContinuousLayer

/-- Horizontal Schwartz profiles with continuous period-two vertical values. -/
abbrev RayleighPeriodicTestProfile := 𝓢(X, C(Circle₂, ℂ))

/-- A compact-time, uniformly horizontally compact test in the smooth
periodic profile class. The derivative families encode actual derivatives
in the indicated coordinates. Horizontal smoothness and rapid-decay
seminorm continuity use Mathlib's Schwartz topology. -/
structure RayleighSmoothPeriodicTest (a b : ℝ) where
  profile : ℝ → RayleighPeriodicTestProfile
  timeDerivative : ℝ → RayleighPeriodicTestProfile
  verticalDerivative : ℝ → RayleighPeriodicTestProfile
  verticalSecondDerivative : ℝ → RayleighPeriodicTestProfile
  compactSupport : ∃ K : Set X, IsCompact K ∧ ∀ t x, t ∉ Ioo a b ∨ x ∉ K → profile t x = 0
  continuousProfile : ContinuousOn profile (Icc a b)
  continuousTimeDerivative : ContinuousOn timeDerivative (Icc a b)
  continuousVerticalDerivative : ContinuousOn verticalDerivative (Icc a b)
  continuousVerticalSecondDerivative : ContinuousOn verticalSecondDerivative (Icc a b)
  hasTimeDerivative : ∀ t ∈ Icc a b,
    HasDerivAt (fun s => (profile s).toLp 1) ((timeDerivative t).toLp 1) t
  hasVerticalDerivative : ∀ t x (z : ℝ),
    HasDerivAt (fun y : ℝ => profile t x (y : Circle₂)) (verticalDerivative t x (z : Circle₂)) z
  hasVerticalSecondDerivative : ∀ t x (z : ℝ),
    HasDerivAt (fun y : ℝ => verticalDerivative t x (y : Circle₂))
      (verticalSecondDerivative t x (z : Circle₂)) z

/-- The actual L² layer field represented by a periodic Schwartz profile. -/
noncomputable def rayleighPeriodicProfileLayer : RayleighPeriodicTestProfile →L[ℝ] Layer :=
  (SchwartzMap.toLpCLM (E := X) ℝ Vertical 2 μH).comp
    (SchwartzMap.postcompCLM ((ContinuousMap.toLp 2 ν ℂ).restrictScalars ℝ))

/-- The conjugated signed circle coefficient as a bounded real-linear map. -/
noncomputable def rayleighPeriodicCoefficientCLM (j : ℤ) : C(Circle₂, ℂ) →L[ℝ] ℂ :=
  Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.comp
    ((((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr.toLinearIsometry.toContinuousLinearMap).comp
        (ContinuousMap.toLp 2 ν ℂ)).restrictScalars ℝ)

/-- Horizontal Schwartz test obtained by taking the conjugate of one signed
vertical Haar Fourier coefficient. -/
noncomputable def rayleighPeriodicProfileMode (j : ℤ) :
    RayleighPeriodicTestProfile →L[ℝ] RayleighHorizontalTest :=
  SchwartzMap.postcompCLM (rayleighPeriodicCoefficientCLM j)

/-- The bounded profile-mode projection is the literal circle integral. -/
theorem rayleigh_periodic_profile_mode_apply (j : ℤ) (p : RayleighPeriodicTestProfile) (x : X) :
    rayleighPeriodicProfileMode j p x =
      starRingEnd ℂ (AddCircle.fourierCoeff (p x) j) := by
  change starRingEnd ℂ
    ((AddCircle.fourierBasis (T := (2 : ℝ))).repr (ContinuousMap.toLp 2 ν ℂ (p x)) j) = _
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp]

open private generalLayerSlice_ae from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousGeneralWeakAssembly

private theorem periodicProfile_layer_ae (p : RayleighPeriodicTestProfile) :
    rayleighPeriodicProfileLayer p =ᵐ[μH] fun x => ContinuousMap.toLp 2 ν ℂ (p x) := by
  change (p.postcompCLM ((ContinuousMap.toLp 2 ν ℂ).restrictScalars ℝ)).toLp 2 μH =ᵐ[μH] _
  filter_upwards [(p.postcompCLM ((ContinuousMap.toLp 2 ν ℂ).restrictScalars ℝ)).coeFn_toLp
    (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0) μH] with x hx
  exact hx

/-- Coefficients of the actual L² layer are the Schwartz test coefficients.
The conjugation matches the physical pairing convention. -/
theorem rayleigh_periodic_profile_layer_mode (j : ℤ) (p : RayleighPeriodicTestProfile) :
    rayleighLayerSlice j (rayleighPeriodicProfileLayer p) =ᵐ[μH] fun x =>
      starRingEnd ℂ (rayleighPeriodicProfileMode j p x) := by
  let B := AddCircle.fourierBasis (T := (2 : ℝ))
  filter_upwards [generalLayerSlice_ae j (rayleighPeriodicProfileLayer p),
    periodicProfile_layer_ae p] with x hS hL
  change rayleighLayerSlice j (rayleighPeriodicProfileLayer p) x =
    ⟪B j, rayleighPeriodicProfileLayer p x⟫_ℂ at hS
  rw [hS, hL, ← B.repr_apply_apply, AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp,
    rayleigh_periodic_profile_mode_apply, starRingEnd_apply, starRingEnd_apply, star_star]

private theorem profileMode_toLp_one (j : ℤ) (p : RayleighPeriodicTestProfile) :
    (rayleighPeriodicProfileMode j p).toLp 1 =
      (rayleighPeriodicCoefficientCLM j).compLpL 1 μH (p.toLp 1) := by
  apply Lp.ext
  filter_upwards [(rayleighPeriodicProfileMode j p).coeFn_toLp (p := 1) one_ne_zero μH,
    (rayleighPeriodicCoefficientCLM j).coeFn_compLpL (p.toLp 1),
    p.coeFn_toLp (p := 1) one_ne_zero μH] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Horizontal L¹ time differentiation commutes with the vertical circle
coefficient. -/
theorem rayleigh_periodic_profile_mode_hasDerivAt (j : ℤ)
    (p q : ℝ → RayleighPeriodicTestProfile) (t : ℝ)
    (hDeriv : HasDerivAt (fun s => (p s).toLp 1) ((q t).toLp 1) t) :
    HasDerivAt (fun s => (rayleighPeriodicProfileMode j (p s)).toLp 1)
      ((rayleighPeriodicProfileMode j (q t)).toLp 1) t := by
  have hC := ((rayleighPeriodicCoefficientCLM j).compLpL 1 μH).hasFDerivAt.comp_hasDerivAt t hDeriv
  simpa only [Function.comp_def, profileMode_toLp_one] using hC

set_option maxHeartbeats 1500000 in
/-- Horizontal directional differentiation commutes with the vertical
coefficient projection. -/
theorem rayleigh_periodic_profile_mode_lineDeriv (j : ℤ) (d : X) (p : RayleighPeriodicTestProfile) :
    rayleighPeriodicProfileMode j (∂_{d} p) = ∂_{d} (rayleighPeriodicProfileMode j p) := by
  ext x
  change rayleighPeriodicCoefficientCLM j ((∂_{d} p) x) = (∂_{d} (p.postcompCLM (rayleighPeriodicCoefficientCLM j))) x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (((rayleighPeriodicCoefficientCLM j).hasFDerivAt).comp x
    (p.differentiable.differentiableAt.hasFDerivAt (x := x))).fderiv
  have h' : fderiv ℝ (⇑(p.postcompCLM (rayleighPeriodicCoefficientCLM j))) x =
    (rayleighPeriodicCoefficientCLM j).comp (fderiv ℝ (⇑p) x) := h
  rw [h']
  rfl

/-- The physical horizontal Laplacian commutes with the vertical coefficient. -/
theorem rayleigh_periodic_profile_mode_laplacian (j : ℤ) (p : RayleighPeriodicTestProfile) :
    rayleighPeriodicProfileMode j (Δ p) = Δ (rayleighPeriodicProfileMode j p) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b, map_sum]
  simp only [rayleigh_periodic_profile_mode_lineDeriv]

/-- Physical adjoint fields formed directly from horizontal and vertical
derivatives of the periodic profile. The pressure slot receives the vertical
derivative when the tested momentum component is vertical. -/
noncomputable def rayleighPeriodicProfileAdjoint (Pr Ra : ℝ) (i : Fin 4)
    (p pz pzz : RayleighPeriodicTestProfile) : Fin 5 → RayleighPeriodicTestProfile :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := Δ p + pzz
  ![![Pr • d, 0, 0, 0, ∂_{e 0} p],
    ![0, Pr • d, 0, 0, ∂_{e 1} p],
    ![0, 0, Pr • d, (Pr * Ra) • p, pz],
    ![0, 0, p, d, 0]] i

open private verticalDerivativeCoeff from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakDensityAssembly

private theorem periodicMode_vertical (j : ℤ) (p pz : RayleighPeriodicTestProfile)
    (h : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => p x (y : Circle₂)) (pz x (z : Circle₂)) z) :
    rayleighPeriodicProfileMode j pz =
      (-(Complex.I * (((j : ℝ) * Real.pi : ℝ) : ℂ))) • rayleighPeriodicProfileMode j p := by
  ext x
  simp only [SchwartzMap.smul_apply, smul_eq_mul, rayleigh_periodic_profile_mode_apply,
    verticalDerivativeCoeff (p x) (pz x) (h x), map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

private theorem periodicMode_vertical₂ (j : ℤ) (p pz pzz : RayleighPeriodicTestProfile)
    (h : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => p x (y : Circle₂)) (pz x (z : Circle₂)) z)
    (h₂ : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => pz x (y : Circle₂)) (pzz x (z : Circle₂)) z) :
    rayleighPeriodicProfileMode j pzz =
      -((((j : ℝ) * Real.pi : ℝ) : ℂ)^2) • rayleighPeriodicProfileMode j p := by
  rw [periodicMode_vertical j pz pzz h₂, periodicMode_vertical j p pz h, smul_smul]
  congr 1
  linear_combination ((((j : ℝ) * Real.pi : ℝ) : ℂ)^2) * Complex.I_sq

set_option maxHeartbeats 2000000 in
private theorem periodicProfileAdjoint_continuous (Pr Ra : ℝ) (i : Fin 4) (k : Fin 5)
    {a b : ℝ} (p pz pzz : ℝ → RayleighPeriodicTestProfile)
    (hp : ContinuousOn p (Icc a b)) (hpz : ContinuousOn pz (Icc a b))
    (hpzz : ContinuousOn pzz (Icc a b)) :
    ContinuousOn (fun t => rayleighPeriodicProfileAdjoint Pr Ra i (p t) (pz t) (pzz t) k) (Icc a b) := by
  have hLap : ContinuousOn (fun t => Δ (p t)) (Icc a b) :=
    (laplacianCLM ℝ X RayleighPeriodicTestProfile).continuous.comp_continuousOn hp
  have hDir (d : X) : ContinuousOn (fun t => ∂_{d} (p t)) (Icc a b) :=
    (continuous_lineDerivOp d).comp_continuousOn hp
  have hD := hLap.add hpzz
  have hPr := hD.const_smul Pr
  have hRa := hp.const_smul (Pr * Ra)
  have h0 : ContinuousOn (fun _ : ℝ => (0 : RayleighPeriodicTestProfile)) (Icc a b) := continuousOn_const
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  fin_cases i <;> fin_cases k
  · exact hPr
  · exact h0
  · exact h0
  · exact h0
  · exact hDir (e 0)
  · exact h0
  · exact hPr
  · exact h0
  · exact h0
  · exact hDir (e 1)
  · exact h0
  · exact h0
  · exact hPr
  · exact hRa
  · exact hpz
  · exact h0
  · exact h0
  · exact hp
  · exact hD
  · exact h0

set_option maxHeartbeats 2000000 in
private theorem periodicProfileAdjoint_mode (Pr Ra : ℝ) (i : Fin 4) (j : ℤ)
    (p pz pzz : RayleighPeriodicTestProfile)
    (h : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => p x (y : Circle₂)) (pz x (z : Circle₂)) z)
    (h₂ : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => pz x (y : Circle₂)) (pzz x (z : Circle₂)) z) (k : Fin 5) :
    rayleighPeriodicProfileMode j (rayleighPeriodicProfileAdjoint Pr Ra i p pz pzz k) =
      rayleighLayerAdjointTests Pr Ra ((j : ℝ) * Real.pi) i (rayleighPeriodicProfileMode j p) k := by
  let B := (((j : ℝ) * Real.pi : ℝ) : ℂ)
  have hS (c : ℝ) (q : RayleighPeriodicTestProfile) :
      rayleighPeriodicProfileMode j (c • q) = (c : ℂ) • rayleighPeriodicProfileMode j q := by
    rw [map_smul]
    ext x
    simp [Complex.real_smul]
  have hDiff : rayleighPeriodicProfileMode j (Δ p + pzz) =
      Δ (rayleighPeriodicProfileMode j p) - B^2 • rayleighPeriodicProfileMode j p := by
    rw [map_add, rayleigh_periodic_profile_mode_laplacian, periodicMode_vertical₂ j p pz pzz h h₂]
    rw [neg_smul, sub_eq_add_neg]
  have hZ := periodicMode_vertical j p pz h
  have hLin := rayleigh_periodic_profile_mode_lineDeriv j
  have hPr : rayleighPeriodicProfileMode j (Pr • (Δ p + pzz)) =
      (Pr : ℂ) • (Δ (rayleighPeriodicProfileMode j p) -
        B^2 • rayleighPeriodicProfileMode j p) := by
    rw [hS, hDiff]
  have hRa : rayleighPeriodicProfileMode j ((Pr * Ra) • p) =
      ((Pr : ℂ) * (Ra : ℂ)) • rayleighPeriodicProfileMode j p := by
    rw [hS, Complex.ofReal_mul]
  have h0 : rayleighPeriodicProfileMode j 0 = 0 := map_zero _
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  fin_cases i <;> fin_cases k
  · exact hPr
  · exact h0
  · exact h0
  · exact h0
  · exact hLin (e 0) p
  · exact h0
  · exact hPr
  · exact h0
  · exact h0
  · exact hLin (e 1) p
  · exact h0
  · exact h0
  · exact hPr
  · exact hRa
  · exact hZ
  · exact h0
  · exact h0
  · rfl
  · exact hDiff
  · exact h0

/-- Smooth periodic Schwartz profiles with compact time and uniform compact
horizontal support give a nonseparable weak test. The value, time derivative,
and adjoint fields are the physical layer L² profiles, and the signed modes
are their actual circle Fourier coefficients. -/
theorem rayleigh_smooth_periodic_test_admissible (Pr Ra : ℝ) (i : Fin 4) (a b : ℝ)
    (p : RayleighSmoothPeriodicTest a b) :
    ∃ ψ : RayleighContinuousWeakTest Pr Ra i a b,
      (∀ t, ψ.value t = rayleighPeriodicProfileLayer (p.profile t)) ∧
      (∀ t, ψ.timeDerivative t = rayleighPeriodicProfileLayer (p.timeDerivative t)) ∧
      (∀ t k, ψ.adjoint t k = rayleighPeriodicProfileLayer
        (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
          (p.verticalSecondDerivative t) k)) := by
  obtain ⟨K, _, hK⟩ := p.compactSupport
  have h0a : p.profile a = 0 := by
    ext x z
    rw [hK a x (Or.inl (fun ha => (lt_irrefl a) ha.1))]
    rfl
  have h0b : p.profile b = 0 := by
    ext x z
    rw [hK b x (Or.inl (fun hb => (lt_irrefl b) hb.2))]
    rfl
  have hAdj (j : ℤ) (t : ℝ) (k : Fin 5) :
      rayleighLayerSlice j (rayleighPeriodicProfileLayer
        (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
          (p.verticalSecondDerivative t) k)) =ᵐ[μH] fun x =>
          starRingEnd ℂ (rayleighLayerAdjointTests Pr Ra ((j : ℝ) * Real.pi) i
            (rayleighPeriodicProfileMode j (p.profile t)) k x) := by
    have h := rayleigh_periodic_profile_layer_mode j
      (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
        (p.verticalSecondDerivative t) k)
    rwa [periodicProfileAdjoint_mode Pr Ra i j _ _ _ (p.hasVerticalDerivative t)
      (p.hasVerticalSecondDerivative t) k] at h
  let ψ : RayleighContinuousWeakTest Pr Ra i a b := {
    value := fun t => rayleighPeriodicProfileLayer (p.profile t)
    timeDerivative := fun t => rayleighPeriodicProfileLayer (p.timeDerivative t)
    adjoint := fun t k => rayleighPeriodicProfileLayer
      (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
        (p.verticalSecondDerivative t) k)
    mode := fun j t => rayleighPeriodicProfileMode j (p.profile t)
    modeTimeDerivative := fun j t => rayleighPeriodicProfileMode j (p.timeDerivative t)
    continuousTimeDerivative := rayleighPeriodicProfileLayer.continuous.comp_continuousOn p.continuousTimeDerivative
    continuousAdjoint := fun k => rayleighPeriodicProfileLayer.continuous.comp_continuousOn
      (periodicProfileAdjoint_continuous Pr Ra i k _ _ _ p.continuousProfile
        p.continuousVerticalDerivative p.continuousVerticalSecondDerivative)
    continuousMode := fun j => (rayleighPeriodicProfileMode j).continuous.comp_continuousOn p.continuousProfile
    continuousModeTimeDerivative := fun j => (rayleighPeriodicProfileMode j).continuous.comp_continuousOn
      p.continuousTimeDerivative
    hasModeTimeDerivative := fun j t ht =>
      rayleigh_periodic_profile_mode_hasDerivAt j _ _ t (p.hasTimeDerivative t ht)
    modeLeft := fun j => by rw [h0a, map_zero]
    modeRight := fun j => by rw [h0b, map_zero]
    valueMode := fun j t _ => rayleigh_periodic_profile_layer_mode j (p.profile t)
    timeDerivativeMode := fun j t _ => rayleigh_periodic_profile_layer_mode j (p.timeDerivative t)
    adjointMode := fun j t _ k => hAdj j t k
  }
  exact ⟨ψ, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The actual Cartesian weak equations hold in physical spacetime integrals
against any compact test in the smooth periodic profile class. -/
theorem rayleigh_continuous_layer_weak_smooth_periodic_integral (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (p : RayleighSmoothPeriodicTest a b) :
    (∫ t in a..b,
      (∫ x : X, ∫ z : Circle₂,
        starRingEnd ℂ (v t.toNNReal i.castSucc x z) * rayleighPeriodicProfileLayer (p.timeDerivative t) x z ∂ν ∂μH) +
      ∑ k : Fin 5, ∫ x : X, ∫ z : Circle₂,
        starRingEnd ℂ (v t.toNNReal k x z) * rayleighPeriodicProfileLayer
          (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
            (p.verticalSecondDerivative t) k) x z ∂ν ∂μH) = 0 := by
  obtain ⟨ψ, _, hD, hA⟩ := rayleigh_smooth_periodic_test_admissible Pr Ra i a b p
  simpa only [hD, hA] using rayleigh_continuous_layer_weak_nonseparable_integral Pr Ra v F hF i a b ha hab ψ

/-- A smooth horizontal compactly supported function has its usual
continuous inclusion into the Schwartz profile space. Its topology on
each fixed compact support controls the Schwartz seminorms. -/
theorem rayleigh_compact_profile_to_schwartz_exists (K : TopologicalSpace.Compacts X) :
    ∃ L : 𝓓_{K}(X, C(Circle₂, ℂ)) →L[ℝ] RayleighPeriodicTestProfile,
      ∀ f x, L f x = f x := by
  let L : 𝓓_{K}(X, C(Circle₂, ℂ)) →ₗ[ℝ] RayleighPeriodicTestProfile := {
    toFun := fun f => f.compact_supp.toSchwartzMap f.contDiff
    map_add' := fun f g => by ext x z; rfl
    map_smul' := fun r f => by ext x z; rfl
  }
  obtain ⟨R, hR⟩ := K.isCompact.bddAbove_image (f := fun x : X => ‖x‖) continuous_norm.continuousOn
  refine ⟨⟨L, ?_⟩, fun _ _ => rfl⟩
  apply WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℝ X C(Circle₂, ℂ) ⊤ K)
    (schwartz_withSeminorms ℝ X C(Circle₂, ℂ)) L
  refine Seminorm.IsBounded.of_real ?_
  intro n
  rcases n with ⟨k, j⟩
  refine ⟨{j}, (max R 0)^k, fun f => ?_⟩
  change SchwartzMap.seminorm ℝ k j (L f) ≤ (max R 0)^k *
    ({j} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ X C(Circle₂, ℂ) ⊤ K) f
  rw [Finset.sup_singleton]
  apply SchwartzMap.seminorm_le_bound ℝ k j (L f) (by positivity)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ _
  by_cases hx : x ∈ K
  · have hxR : ‖x‖ ≤ max R 0 := (hR (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxR _)
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
      (norm_nonneg _) (pow_nonneg (le_max_right _ _) _)
  · simp only [f.iteratedFDeriv_zero_on_compl hx, Pi.zero_apply, norm_zero, mul_zero]
    positivity

/-- Continuous curves in the fixed-horizontal-compact smooth test space
supply the four Schwartz-continuous profiles. The time derivative is
checked in physical horizontal L¹ before taking any vertical coefficient. -/
theorem rayleigh_smooth_periodic_test_of_fixed_support (K : TopologicalSpace.Compacts X)
    (L : 𝓓_{K}(X, C(Circle₂, ℂ)) →L[ℝ] RayleighPeriodicTestProfile)
    (hL : ∀ f x, L f x = f x)
    (a b : ℝ) (p pt pz pzz : ℝ → 𝓓_{K}(X, C(Circle₂, ℂ)))
    (hp : ContinuousOn p (Icc a b)) (hpt : ContinuousOn pt (Icc a b))
    (hpz : ContinuousOn pz (Icc a b)) (hpzz : ContinuousOn pzz (Icc a b))
    (hTimeSupport : ∀ t, t ∉ Ioo a b → p t = 0)
    (hTime : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (L (p s)).toLp 1)
        ((L (pt t)).toLp 1) t)
    (hVert : ∀ t x (z : ℝ), HasDerivAt (fun y : ℝ => p t x (y : Circle₂)) (pz t x (z : Circle₂)) z)
    (hVert₂ : ∀ t x (z : ℝ), HasDerivAt (fun y : ℝ => pz t x (y : Circle₂))
      (pzz t x (z : Circle₂)) z) :
    ∃ q : RayleighSmoothPeriodicTest a b,
      (∀ t, q.profile t = L (p t)) ∧
      (∀ t, q.timeDerivative t = L (pt t)) ∧
      (∀ t, q.verticalDerivative t = L (pz t)) ∧
      (∀ t, q.verticalSecondDerivative t = L (pzz t)) := by
  have hSupport : ∃ K' : Set X, IsCompact K' ∧ ∀ t x,
      t ∉ Ioo a b ∨ x ∉ K' → L (p t) x = 0 := by
    refine ⟨K, K.isCompact, fun t x hx => ?_⟩
    rcases hx with ht | hx
    · rw [hTimeSupport t ht, map_zero]
      rfl
    · rw [hL]
      exact (p t).zero_on_compl hx
  let q : RayleighSmoothPeriodicTest a b := {
    profile := fun t => L (p t)
    timeDerivative := fun t => L (pt t)
    verticalDerivative := fun t => L (pz t)
    verticalSecondDerivative := fun t => L (pzz t)
    compactSupport := hSupport
    continuousProfile := L.continuous.comp_continuousOn hp
    continuousTimeDerivative := L.continuous.comp_continuousOn hpt
    continuousVerticalDerivative := L.continuous.comp_continuousOn hpz
    continuousVerticalSecondDerivative := L.continuous.comp_continuousOn hpzz
    hasTimeDerivative := hTime
    hasVerticalDerivative := fun t x z => by simpa only [hL] using hVert t x z
    hasVerticalSecondDerivative := fun t x z => by simpa only [hL] using hVert₂ t x z
  }
  exact ⟨q, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩


end Coelestis.ContinuumMechanics
