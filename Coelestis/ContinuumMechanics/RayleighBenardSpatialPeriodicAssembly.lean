import Coelestis.ContinuumMechanics.RayleighBenardSpatialMomentumAssembly
import Mathlib.Analysis.Calculus.FDeriv.Extend


/-!
# FL-20 · Complete periodic Cartesian Fourier evolution

The Fourier decomposition separates the horizontal mean from the active
and transverse sectors. All sectors admit strongly continuous velocity,
temperature and pressure fields on the reflected layer. The actual
Cartesian Fourier modes attain the initial data and solve momentum, heat
and pressure at every index. The pressure gradient is fixed by Poisson,
which reduces uniqueness of velocity and temperature to a bounded
linear ODE at each frequency and injectivity of the Hilbert basis.
-/

set_option autoImplicit false

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal lp Topology

namespace Coelestis.ContinuumMechanics

open private hilbert_fourier_flow rayleighFourierMultiplier rayleighLayerPressureMultiplier_bound
  from Coelestis.ContinuumMechanics.RayleighBenardProductTorus

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Orthogonal restriction of a Fourier field to horizontal-mean and
nonzero-horizontal frequencies, recovering the original field by addition. -/
theorem rayleigh_benard_spatial_horizontal_split (f : SpatialLayer) :
    ∃ fActive fMean : SpatialLayer, fActive + fMean = f ∧
      ∀ j : Fin 3 → ℤ,
        (j 0 = 0 ∧ j 1 = 0 → mFourierBasis.repr fActive j = 0 ∧
          mFourierBasis.repr fMean j = mFourierBasis.repr f j) ∧
        (j 0 ≠ 0 ∨ j 1 ≠ 0 → mFourierBasis.repr fActive j = mFourierBasis.repr f j ∧
          mFourierBasis.repr fMean j = 0) := by
  let basis := mFourierBasis (d := Fin 3)
  let mask : (Fin 3 → ℤ) → ℂ := fun j => if j 0 = 0 ∧ j 1 = 0 then 1 else 0
  have hMask (j : Fin 3 → ℤ) : ‖mask j‖ ≤ 1 := by
    by_cases hj : j 0 = 0 ∧ j 1 = 0 <;> simp [mask, hj]
  let fMean := basis.repr.symm (rayleighFourierMultiplier mask 1 zero_le_one hMask (basis.repr f))
  let fActive := f - fMean
  have hMean (j : Fin 3 → ℤ) : basis.repr fMean j = mask j * basis.repr f j := by
    simp only [fMean, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hActive (j : Fin 3 → ℤ) : basis.repr fActive j = basis.repr f j - mask j * basis.repr f j := by
    simp only [fActive, map_sub, lp.coeFn_sub, Pi.sub_apply, hMean]
  refine ⟨fActive, fMean, sub_add_cancel _ _, ?_⟩
  intro j
  change (j 0 = 0 ∧ j 1 = 0 → basis.repr fActive j = 0 ∧
      basis.repr fMean j = basis.repr f j) ∧
    (j 0 ≠ 0 ∨ j 1 ≠ 0 → basis.repr fActive j = basis.repr f j ∧ basis.repr fMean j = 0)
  rw [hActive, hMean]
  constructor
  · intro hj
    simp [mask, hj]
  · intro hj
    have hnot : ¬ (j 0 = 0 ∧ j 1 = 0) := fun h => hj.elim (fun hx => hx h.1) (fun hy => hy h.2)
    simp [mask, hnot]

/-- A scalar angular-frequency heat multiplier acts strongly continuously
on the full doubled product torus and recovers its initial field. Restricting
the datum to horizontal-mean modes yields the corresponding mean shear or
thermal solution, while preserving each coefficient that vanishes. -/
theorem rayleigh_benard_spatial_scalar_heat (step₁ step₂ D : ℝ) (hD : 0 ≤ D)
    (f : SpatialLayer) :
    ∃ F : ℝ≥0 → SpatialLayer, Continuous F ∧ F 0 = f ∧
      ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        mFourierBasis.repr (F t) j =
          (Real.exp (-(D * q) * t) : ℂ) * mFourierBasis.repr f j := by
  let basis := mFourierBasis (d := Fin 3)
  let q := fun j => let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
    x ^ 2 + y ^ 2 + z ^ 2
  let C := fun (t : ℝ≥0) j => (Real.exp (-(D * q j) * t) : ℂ) * basis.repr f j
  have hC (j : Fin 3 → ℤ) : Continuous fun t : ℝ≥0 => C t j := by
    dsimp only [C]
    fun_prop
  have hS : Summable (fun j => ‖basis.repr f j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (basis.repr f)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hG (t : ℝ≥0) (j : Fin 3 → ℤ) : ‖C t j‖ ^ 2 ≤ ‖basis.repr f j‖ ^ 2 * Real.exp (0 * t) := by
    have hq : 0 ≤ q j := by
      change 0 ≤ (rayleighSpatialWavenumbers step₁ step₂ j).1 ^ 2 +
        (rayleighSpatialWavenumbers step₁ step₂ j).2.1 ^ 2 +
        (rayleighSpatialWavenumbers step₁ step₂ j).2.2 ^ 2
      positivity
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hD hq)) t.2)
    dsimp only [C]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      zero_mul, Real.exp_zero, mul_one]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) he) 2
  obtain ⟨F, hF, hFrep, _⟩ := hilbert_fourier_flow basis C hC _ hS
    (fun _ => sq_nonneg _) 0 le_rfl hG
  refine ⟨F, hF, ?_, hFrep⟩
  apply basis.repr.injective
  ext j
  rw [hFrep]
  simp [C]

/-- Mean-horizontal modes on the reflected torus give two independent
Neumann shear evolutions and the Dirichlet thermal evolution. The horizontal
mean vertical velocity is zero and pressure balances vertical buoyancy. -/
theorem rayleigh_benard_spatial_mean_modes (z Pr Ra : ℝ)
    (U₀ V₀ T₀ : ℂ) (hThermal : z = 0 → T₀ = 0) (t : ℝ) :
    let q := z ^ 2
    let U := fun s : ℝ => (Real.exp (-(Pr * q) * s) : ℂ) * U₀
    let V := fun s : ℝ => (Real.exp (-(Pr * q) * s) : ℂ) * V₀
    let T := fun s : ℝ => (Real.exp (-q * s) : ℂ) * T₀
    let P := (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T t
    HasDerivAt U (-((Pr * q : ℝ) : ℂ) * U t) t ∧
    HasDerivAt V (-((Pr * q : ℝ) : ℂ) * V t) t ∧
    HasDerivAt T (-(q : ℂ) * T t) t ∧
    -(Complex.I * (z : ℂ)) * P + ((Pr * Ra : ℝ) : ℂ) * T t = 0 ∧
    -(q : ℂ) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t := by
  dsimp only
  have hDiff (a : ℝ) (b : ℂ) :
      HasDerivAt (fun s : ℝ => (Real.exp (-a * s) : ℂ) * b)
        (-(a : ℂ) * ((Real.exp (-a * t) : ℂ) * b)) t := by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-a * τ)) (Real.exp (-a * t) * -a) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-a)).exp
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he).mul_const b).congr_deriv ?_
    change ((Real.exp (-a * t) * -a : ℝ) : ℂ) * b = _
    push_cast
    ring
  refine ⟨hDiff (Pr * z ^ 2) U₀, hDiff (Pr * z ^ 2) V₀, hDiff (z ^ 2) T₀, ?_, ?_⟩
  · by_cases hz : z = 0
    · simp [hz, hThermal hz]
    · have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      push_cast
      calc
        _ = ((Pr : ℂ) * (Ra : ℂ) * Complex.exp (-((z : ℂ) ^ 2 * (t : ℂ))) * T₀) *
            (Complex.I * Complex.I + 1) := by field_simp [hzC]
        _ = 0 := by rw [Complex.I_mul_I]; ring
  · by_cases hz : z = 0
    · simp [hz]
    · have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      push_cast
      field_simp [hzC]

set_option maxHeartbeats 850000 in
/-- The three-dimensional horizontal-mean sector on the same reflected
torus accepts arbitrary mean tangential velocities and temperature with the
plate-compatible zero vertical temperature coefficient. Its pressure is the
periodic hydrostatic pressure in the fixed zero-mean gauge. -/
theorem rayleigh_benard_spatial_horizontal_mean_torus_ivp (step₁ step₂ Pr Ra : ℝ)
    (hPr : 0 < Pr) (u₀ v₀ θ₀ : SpatialLayer)
    (hSupport : ∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr θ₀ j = 0)
    (hThermal : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr θ₀ j = 0) :
    ∃ (u v θ p : ℝ≥0 → SpatialLayer) (U V T P : (Fin 3 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ), mFourierBasis.repr (u t) j = U j t ∧
        mFourierBasis.repr (v t) j = V j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = P j t) ∧
      (∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) → ∀ t,
        U j t = 0 ∧ V j t = 0 ∧ T j t = 0 ∧ P j t = 0) ∧
      ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → ∀ t,
        let z := Real.pi * (j 2 : ℝ)
        let q := z ^ 2
        HasDerivAt (U j) (-((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (V j) (-((Pr * q : ℝ) : ℂ) * V j t) t ∧
        HasDerivAt (T j) (-(q : ℂ) * T j t) t ∧
        -(Complex.I * (z : ℂ)) * P j t + ((Pr * Ra : ℝ) : ℂ) * T j t = 0 ∧
        -(q : ℂ) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  obtain ⟨u, hu, hu₀, hU⟩ := rayleigh_benard_spatial_scalar_heat step₁ step₂ Pr hPr.le u₀
  obtain ⟨v, hv, hv₀, hV⟩ := rayleigh_benard_spatial_scalar_heat step₁ step₂ Pr hPr.le v₀
  obtain ⟨θ, hθ, hθ₀, hT⟩ := rayleigh_benard_spatial_scalar_heat step₁ step₂ 1 zero_le_one θ₀
  let basis := mFourierBasis (d := Fin 3)
  let z := fun j : Fin 3 → ℤ => Real.pi * (j 2 : ℝ)
  let q := fun j : Fin 3 → ℤ => (step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (z j) ^ 2
  let U := fun j t => (Real.exp (-(Pr * q j) * t) : ℂ) * basis.repr u₀ j
  let V := fun j t => (Real.exp (-(Pr * q j) * t) : ℂ) * basis.repr v₀ j
  let T := fun j t => (Real.exp (-q j * t) : ℂ) * basis.repr θ₀ j
  let c := fun j => ((-(Pr * Ra * z j / (z j) ^ 2) : ℝ) : ℂ) * Complex.I
  have hc (j : Fin 3 → ℤ) : ‖c j‖ ≤ |Pr * Ra| / Real.pi := by
    let i : Fin 2 → ℤ := ![0, j 2]
    have h := rayleighLayerPressureMultiplier_bound 0 Pr Ra i
    have hi₁ : i 1 = j 2 := rfl
    simpa only [rayleighLayerPressureMultiplier, rayleighLayerHorizontal, rayleighLayerVertical,
      hi₁, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add, c, z] using h
  let L := rayleighFourierMultiplier c (|Pr * Ra| / Real.pi) (by positivity) hc
  let p := fun t => basis.repr.symm (L (basis.repr (θ t)))
  let P := fun j t => c j * T j t
  have hp : Continuous p := basis.repr.symm.continuous.comp (L.continuous.comp (basis.repr.continuous.comp hθ))
  have hTC (t : ℝ≥0) (j : Fin 3 → ℤ) : basis.repr (θ t) j = T j t := by
    simpa only [one_mul, T, q, z, basis, rayleighSpatialWavenumbers] using hT t j
  refine ⟨u, v, θ, p, U, V, T, P, hu, hv, hθ, hp, hu₀, hv₀, hθ₀, ?_, ?_, ?_⟩
  · intro t j
    refine ⟨hU t j, hV t j, hTC t j, ?_⟩
    change basis.repr (basis.repr.symm (L (basis.repr (θ t)))) j = c j * T j t
    rw [LinearIsometryEquiv.apply_symm_apply]
    change c j * basis.repr (θ t) j = c j * T j t
    rw [hTC]
  · intro j hj t
    obtain ⟨huZ, hvZ, hθZ⟩ := hSupport j hj
    change basis.repr u₀ j = 0 at huZ
    change basis.repr v₀ j = 0 at hvZ
    change basis.repr θ₀ j = 0 at hθZ
    simp [U, V, T, P, huZ, hvZ, hθZ]
  · intro j hj₀ hj₁ t
    have hq : q j = (z j) ^ 2 := by simp [q, hj₀, hj₁]
    have hZ (h : z j = 0) : basis.repr θ₀ j = 0 := by
      apply hThermal j
      have hn : (j 2 : ℝ) = 0 := (mul_eq_zero.mp h).resolve_left Real.pi_ne_zero
      exact Int.cast_eq_zero.mp hn
    obtain ⟨huD, hvD, hθD, hP0, hP1⟩ :=
      rayleigh_benard_spatial_mean_modes (z j) Pr Ra
        (basis.repr u₀ j) (basis.repr v₀ j) (basis.repr θ₀ j) hZ t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [U, hq, Complex.ofReal_neg] using huD
    · simpa only [V, hq, Complex.ofReal_neg] using hvD
    · simpa only [T, hq] using hθD
    · simpa only [P, T, c, hq] using hP0
    · simpa only [P, T, c, hq] using hP1

private noncomputable def rayleighSpatialModeGenerator (x y z Pr Ra : ℝ) :
    (ℂ × ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ × ℂ) := by
  let q := x ^ 2 + y ^ 2 + z ^ 2
  let P : ℂ := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I
  let L₁ : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ _
  let R₁ : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) := ContinuousLinearMap.snd ℂ ℂ _
  let L₂ : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp R₁
  let R₂ : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.snd ℂ ℂ _).comp R₁
  let L₃ : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp R₂
  let L₄ : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp R₂
  exact
    ((-(Complex.I * (x : ℂ)) * P) • L₄ - ((Pr * q : ℝ) : ℂ) • L₁).prod
      (((-(Complex.I * (y : ℂ)) * P) • L₄ - ((Pr * q : ℝ) : ℂ) • L₂).prod
        (((-(Complex.I * (z : ℂ)) * P) • L₄ - ((Pr * q : ℝ) : ℂ) • L₃ +
          ((Pr * Ra : ℝ) : ℂ) • L₄).prod (L₃ - (q : ℂ) • L₄)))

private theorem rayleighSpatialModeGenerator_apply (x y z Pr Ra : ℝ) (r : ℂ × ℂ × ℂ × ℂ) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let P : ℂ := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I
    rayleighSpatialModeGenerator x y z Pr Ra r =
      (-(Complex.I * (x : ℂ)) * (P * r.2.2.2) - ((Pr * q : ℝ) : ℂ) * r.1,
        -(Complex.I * (y : ℂ)) * (P * r.2.2.2) - ((Pr * q : ℝ) : ℂ) * r.2.1,
        -(Complex.I * (z : ℂ)) * (P * r.2.2.2) - ((Pr * q : ℝ) : ℂ) * r.2.2.1 +
          ((Pr * Ra : ℝ) : ℂ) * r.2.2.2, r.2.2.1 - (q : ℂ) * r.2.2.2) := by
  simp [rayleighSpatialModeGenerator, mul_assoc]

/-- A continuous solution on nonnegative times is determined by a bounded
linear generator and its initial datum. The ODE is required only at strictly
positive time. Its right derivative at zero follows from continuity. -/
theorem rayleigh_linear_positive_time_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E) (f g : ℝ → E)
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf' : ∀ t > 0, HasDerivAt f (L (f t)) t)
    (hg' : ∀ t > 0, HasDerivAt g (L (g t)) t)
    (h₀ : f 0 = g 0) :
    Set.EqOn f g (Set.Ici 0) := by
  have hRight (u : ℝ → E) (hu : ContinuousOn u (Set.Ici 0))
      (hu' : ∀ t > 0, HasDerivAt u (L (u t)) t) :
      HasDerivWithinAt u (L (u 0)) (Set.Ici 0) 0 := by
    have hcont : ContinuousWithinAt u (Set.Ioi 0) 0 :=
      (hu 0 (Set.self_mem_Ici)).mono Set.Ioi_subset_Ici_self
    have hlim : Filter.Tendsto (fun t => deriv u t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L (u 0))) := by
      apply (L.continuous.continuousAt.tendsto.comp hcont).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hu' t ht).deriv.symm
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hu' t ht).differentiableAt.differentiableWithinAt) hcont self_mem_nhdsWithin hlim
  have hFrom (u : ℝ → E) (hu : ContinuousOn u (Set.Ici 0))
      (hu' : ∀ t > 0, HasDerivAt u (L (u t)) t) (T : ℝ) :
      ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt u (L (u s)) (Set.Ici s) s := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact hRight u hu hu'
    · exact (hu' s h).hasDerivWithinAt
  intro t ht
  exact ODE_solution_unique (v := fun _ => L) (fun _ => L.lipschitzWith)
    (hf.mono Set.Icc_subset_Ici_self) (hFrom f hf hf' t)
    (hg.mono Set.Icc_subset_Ici_self) (hFrom g hg hg' t) h₀ ⟨ht, le_rfl⟩

/-- The pressure-eliminated Cartesian equations determine their four
coefficients on the full time line. -/
theorem rayleigh_benard_spatial_momentum_unique_mode (x y z Pr Ra : ℝ)
    (U V W T U' V' W' T' : ℝ → ℂ)
    (hInit : U 0 = U' 0 ∧ V 0 = V' 0 ∧ W 0 = W' 0 ∧ T 0 = T' 0)
    (hE : ∀ t, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T t
      HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U t) t ∧
      HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V t) t ∧
      HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W t +
        ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
      HasDerivAt T (W t - (q : ℂ) * T t) t)
    (hE' : ∀ t, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T' t
      HasDerivAt U' (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U' t) t ∧
      HasDerivAt V' (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V' t) t ∧
      HasDerivAt W' (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W' t +
        ((Pr * Ra : ℝ) : ℂ) * T' t) t ∧
      HasDerivAt T' (W' t - (q : ℂ) * T' t) t) :
    U = U' ∧ V = V' ∧ W = W' ∧ T = T' := by
  let L := rayleighSpatialModeGenerator x y z Pr Ra
  let F := fun t => (U t, V t, W t, T t)
  let G := fun t => (U' t, V' t, W' t, T' t)
  have hF (t : ℝ) : HasDerivAt F (L (F t)) t := by
    rw [show L (F t) = _ from rayleighSpatialModeGenerator_apply x y z Pr Ra (F t)]
    exact (hE t).1.prodMk ((hE t).2.1.prodMk ((hE t).2.2.1.prodMk (hE t).2.2.2))
  have hG (t : ℝ) : HasDerivAt G (L (G t)) t := by
    rw [show L (G t) = _ from rayleighSpatialModeGenerator_apply x y z Pr Ra (G t)]
    exact (hE' t).1.prodMk ((hE' t).2.1.prodMk ((hE' t).2.2.1.prodMk (hE' t).2.2.2))
  have h₀ : F 0 = G 0 := Prod.ext hInit.1 (Prod.ext hInit.2.1 (Prod.ext hInit.2.2.1 hInit.2.2.2))
  have hFG : F = G :=
    ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => L.lipschitzWith.lipschitzOnWith)
      (fun t => ⟨hF t, Set.mem_univ _⟩) (fun t => ⟨hG t, Set.mem_univ _⟩) h₀
  exact ⟨funext fun t => congrArg Prod.fst (congrFun hFG t),
    funext fun t => congrArg (fun r => r.2.1) (congrFun hFG t),
    funext fun t => congrArg (fun r => r.2.2.1) (congrFun hFG t),
    funext fun t => congrArg (fun r => r.2.2.2) (congrFun hFG t)⟩


/-- At one Cartesian frequency, continuity and the pressure-eliminated
equations at positive times determine velocity and temperature. -/
theorem rayleigh_benard_spatial_momentum_unique_positive_time (x y z Pr Ra : ℝ)
    (U V W T U' V' W' T' : ℝ → ℂ)
    (hInit : U 0 = U' 0 ∧ V 0 = V' 0 ∧ W 0 = W' 0 ∧ T 0 = T' 0)
    (hCont : ContinuousOn U (Set.Ici 0) ∧ ContinuousOn V (Set.Ici 0) ∧
      ContinuousOn W (Set.Ici 0) ∧ ContinuousOn T (Set.Ici 0))
    (hCont' : ContinuousOn U' (Set.Ici 0) ∧ ContinuousOn V' (Set.Ici 0) ∧
      ContinuousOn W' (Set.Ici 0) ∧ ContinuousOn T' (Set.Ici 0))
    (hE : ∀ t > 0, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T t
      HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U t) t ∧
      HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V t) t ∧
      HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W t +
        ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
      HasDerivAt T (W t - (q : ℂ) * T t) t)
    (hE' : ∀ t > 0, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T' t
      HasDerivAt U' (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U' t) t ∧
      HasDerivAt V' (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V' t) t ∧
      HasDerivAt W' (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W' t +
        ((Pr * Ra : ℝ) : ℂ) * T' t) t ∧
      HasDerivAt T' (W' t - (q : ℂ) * T' t) t) :
    Set.EqOn U U' (Set.Ici 0) ∧ Set.EqOn V V' (Set.Ici 0) ∧
      Set.EqOn W W' (Set.Ici 0) ∧ Set.EqOn T T' (Set.Ici 0) := by
  let L := rayleighSpatialModeGenerator x y z Pr Ra
  let F := fun t => (U t, V t, W t, T t)
  let G := fun t => (U' t, V' t, W' t, T' t)
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (L (F t)) t := by
    rw [show L (F t) = _ from rayleighSpatialModeGenerator_apply x y z Pr Ra (F t)]
    exact (hE t ht).1.prodMk ((hE t ht).2.1.prodMk ((hE t ht).2.2.1.prodMk (hE t ht).2.2.2))
  have hG (t : ℝ) (ht : 0 < t) : HasDerivAt G (L (G t)) t := by
    rw [show L (G t) = _ from rayleighSpatialModeGenerator_apply x y z Pr Ra (G t)]
    exact (hE' t ht).1.prodMk ((hE' t ht).2.1.prodMk ((hE' t ht).2.2.1.prodMk (hE' t ht).2.2.2))
  have h₀ : F 0 = G 0 := Prod.ext hInit.1 (Prod.ext hInit.2.1 (Prod.ext hInit.2.2.1 hInit.2.2.2))
  have hFc : ContinuousOn F (Set.Ici 0) :=
    hCont.1.prodMk (hCont.2.1.prodMk (hCont.2.2.1.prodMk hCont.2.2.2))
  have hGc : ContinuousOn G (Set.Ici 0) :=
    hCont'.1.prodMk (hCont'.2.1.prodMk (hCont'.2.2.1.prodMk hCont'.2.2.2))
  have hFG := rayleigh_linear_positive_time_unique (L.restrictScalars ℝ) F G hFc hGc hF hG h₀
  exact ⟨fun t ht => congrArg Prod.fst (hFG ht),
    fun t ht => congrArg (fun r => r.2.1) (hFG ht),
    fun t ht => congrArg (fun r => r.2.2.1) (hFG ht),
    fun t ht => congrArg (fun r => r.2.2.2) (hFG ht)⟩

/-- Pressure Poisson determines the pressure gradient at every Fourier
frequency. The constant pressure coefficient has zero gradient, so the
zero-mean Fourier gauge gives the same state evolution. -/
theorem rayleigh_benard_spatial_pressure_gradient (x y z Pr Ra : ℝ) (T P : ℂ)
    (h : (-((x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T
    (x : ℂ) * P = (x : ℂ) * Q ∧
    (y : ℂ) * P = (y : ℂ) * Q ∧
    (z : ℂ) * P = (z : ℂ) * Q := by
  let q := x ^ 2 + y ^ 2 + z ^ 2
  let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T
  change (-(q : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T at h
  change (x : ℂ) * P = (x : ℂ) * Q ∧ (y : ℂ) * P = (y : ℂ) * Q ∧ (z : ℂ) * P = (z : ℂ) * Q
  by_cases hq : q = 0
  · have hxSq : x ^ 2 = 0 := by dsimp only [q] at hq; nlinarith [sq_nonneg y, sq_nonneg z]
    have hySq : y ^ 2 = 0 := by dsimp only [q] at hq; nlinarith [sq_nonneg x, sq_nonneg z]
    have hzSq : z ^ 2 = 0 := by dsimp only [q] at hq; nlinarith [sq_nonneg x, sq_nonneg y]
    have hx : x = 0 := eq_zero_of_pow_eq_zero hxSq
    have hy : y = 0 := eq_zero_of_pow_eq_zero hySq
    have hz : z = 0 := eq_zero_of_pow_eq_zero hzSq
    simp [hx, hy, hz]
  · have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    have hQ : -(q : ℂ) * Q = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T := by
      dsimp only [Q]
      push_cast
      field_simp [hqc]
    have hP : P = Q := mul_left_cancel₀ (neg_ne_zero.mpr hqc) (h.trans hQ.symm)
    simp [hP]

/-- The Cartesian Fourier formulation of the linear Boussinesq equations,
with signed vertical wavenumber on the reflected periodic layer. -/
def RayleighSpatialCartesianModes (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ) : Prop :=
  ∀ j : Fin 3 → ℤ, ∀ t,
    let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
    let q := x ^ 2 + y ^ 2 + z ^ 2
    HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
    HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
    HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
      ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
    HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
    (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t

set_option maxHeartbeats 1000000 in
/-- Velocity and temperature coefficients are unique in the full
Cartesian Fourier evolution class. The pressure gauge does not enter
the four-component initial-value system. -/
theorem rayleigh_benard_spatial_cartesian_modes_unique (step₁ step₂ Pr Ra : ℝ)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hInit : ∀ j, U j 0 = U' j 0 ∧ V j 0 = V' j 0 ∧ W j 0 = W' j 0 ∧ T j 0 = T' j 0)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U' V' W' T' P') :
    ∀ j, U j = U' j ∧ V j = V' j ∧ W j = W' j ∧ T j = T' j := by
  intro j
  let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let q := x ^ 2 + y ^ 2 + z ^ 2
  have hGauge (A B C D E : (Fin 3 → ℤ) → ℝ → ℂ)
      (hODE : RayleighSpatialCartesianModes step₁ step₂ Pr Ra A B C D E) (t : ℝ) :
      let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * D j t
      HasDerivAt (A j) (-(Complex.I * (x : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * A j t) t ∧
      HasDerivAt (B j) (-(Complex.I * (y : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * B j t) t ∧
      HasDerivAt (C j) (-(Complex.I * (z : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * C j t +
        ((Pr * Ra : ℝ) : ℂ) * D j t) t ∧
      HasDerivAt (D j) (C j t - (q : ℂ) * D j t) t := by
    let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * D j t
    have hP : -(q : ℂ) * E j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * D j t :=
      (hODE j t).2.2.2.2
    obtain ⟨hx, hy, hz⟩ := rayleigh_benard_spatial_pressure_gradient x y z Pr Ra (D j t) (E j t) hP
    have hEq (k : ℝ) (hk : (k : ℂ) * E j t = (k : ℂ) * Q) :
        -(Complex.I * (k : ℂ)) * E j t = -(Complex.I * (k : ℂ)) * Q := by
      calc
        _ = -Complex.I * ((k : ℂ) * E j t) := by ring
        _ = -Complex.I * ((k : ℂ) * Q) := congrArg (-Complex.I * ·) hk
        _ = _ := by ring
    change HasDerivAt (A j) (-(Complex.I * (x : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * A j t) t ∧
      HasDerivAt (B j) (-(Complex.I * (y : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * B j t) t ∧
      HasDerivAt (C j) (-(Complex.I * (z : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * C j t +
        ((Pr * Ra : ℝ) : ℂ) * D j t) t ∧
      HasDerivAt (D j) (C j t - (q : ℂ) * D j t) t
    rw [← hEq x hx, ← hEq y hy, ← hEq z hz]
    exact ⟨(hODE j t).1, (hODE j t).2.1, (hODE j t).2.2.1, (hODE j t).2.2.2.1⟩
  exact rayleigh_benard_spatial_momentum_unique_mode x y z Pr Ra
    (U j) (V j) (W j) (T j) (U' j) (V' j) (W' j) (T' j)
    (hInit j) (hGauge U V W T P h) (hGauge U' V' W' T' P' h')

set_option maxHeartbeats 850000 in
/-- If two strong L² fields have Cartesian Fourier trajectories with the
same initial velocity and temperature, their velocity and temperature
fields agree. -/
theorem rayleigh_benard_spatial_cartesian_fields_unique (step₁ step₂ Pr Ra : ℝ)
    (u v w θ u' v' w' θ' : ℝ≥0 → SpatialLayer)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hInit : u 0 = u' 0 ∧ v 0 = v' 0 ∧ w 0 = w' 0 ∧ θ 0 = θ' 0)
    (hRepr : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
      mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t)
    (hRepr' : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u' t) j = U' j t ∧ mFourierBasis.repr (v' t) j = V' j t ∧
      mFourierBasis.repr (w' t) j = W' j t ∧ mFourierBasis.repr (θ' t) j = T' j t)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U' V' W' T' P') :
    u = u' ∧ v = v' ∧ w = w' ∧ θ = θ' := by
  let b := mFourierBasis (d := Fin 3)
  have hEq₀ (j : Fin 3 → ℤ) : U j 0 = U' j 0 ∧ V j 0 = V' j 0 ∧
      W j 0 = W' j 0 ∧ T j 0 = T' j 0 := by
    obtain ⟨hu, hv, hw, hθ⟩ := hRepr 0 j
    obtain ⟨hu', hv', hw', hθ'⟩ := hRepr' 0 j
    refine ⟨hu.symm.trans ?_, hv.symm.trans ?_, hw.symm.trans ?_, hθ.symm.trans ?_⟩
    · rwa [hInit.1]
    · rwa [hInit.2.1]
    · rwa [hInit.2.2.1]
    · rwa [hInit.2.2.2]
  have hEq := rayleigh_benard_spatial_cartesian_modes_unique step₁ step₂ Pr Ra
    U V W T P U' V' W' T' P' hEq₀ h h'
  have hState (f g : ℝ≥0 → SpatialLayer) (B C : (Fin 3 → ℤ) → ℝ → ℂ)
      (hf : ∀ t j, b.repr (f t) j = B j t) (hg : ∀ t j, b.repr (g t) j = C j t)
      (hBC : ∀ j, B j = C j) : f = g := by
    funext t
    apply b.repr.injective
    ext j
    rw [hf, hg, hBC]
  exact ⟨hState u u' U U' (fun t j => (hRepr t j).1) (fun t j => (hRepr' t j).1)
      (fun j => (hEq j).1),
    hState v v' V V' (fun t j => (hRepr t j).2.1) (fun t j => (hRepr' t j).2.1)
      (fun j => (hEq j).2.1),
    hState w w' W W' (fun t j => (hRepr t j).2.2.1) (fun t j => (hRepr' t j).2.2.1)
      (fun j => (hEq j).2.2.1),
    hState θ θ' T T' (fun t j => (hRepr t j).2.2.2) (fun t j => (hRepr' t j).2.2.2)
      (fun j => (hEq j).2.2.2)⟩

set_option maxHeartbeats 1600000 in
/-- The complete three-dimensional Fourier initial-value solution on the
reflected periodic layer, combining horizontal-mean shear and temperature
with the nonzero-horizontal Cartesian solution. The hypotheses express
initial solenoidality and the vanishing vertical-zero coefficients of the
odd physical variables. -/
theorem rayleigh_benard_spatial_periodic_fourier_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 →
      mFourierBasis.repr w₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0)
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
        mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = P j t ∧
        (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0) ∧
      RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P := by
  obtain ⟨uA₀, uM₀, hu₀, huS⟩ := rayleigh_benard_spatial_horizontal_split u₀
  obtain ⟨vA₀, vM₀, hv₀, hvS⟩ := rayleigh_benard_spatial_horizontal_split v₀
  obtain ⟨θA₀, θM₀, hθ₀, hθS⟩ := rayleigh_benard_spatial_horizontal_split θ₀
  let x := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  have hAxes (j : Fin 3 → ℤ) (h₀ : j 0 = 0) (h₁ : j 1 = 0) : x j = 0 ∧ y j = 0 := by
    simp [x, y, rayleighSpatialWavenumbers, h₀, h₁]
  have hwM (j : Fin 3 → ℤ) (h₀ : j 0 = 0) (h₁ : j 1 = 0) :
      mFourierBasis.repr w₀ j = 0 := by
    by_cases hz : j 2 = 0
    · exact (hOdd j hz).1
    · have hNz : z j ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hz)
      have h := hDiv j
      change (x j : ℂ) * mFourierBasis.repr u₀ j + (y j : ℂ) * mFourierBasis.repr v₀ j +
        (z j : ℂ) * mFourierBasis.repr w₀ j = 0 at h
      obtain ⟨hx, hy⟩ := hAxes j h₀ h₁
      simp only [hx, hy, Complex.ofReal_zero, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hNz)
  have hDA (j : Fin 3 → ℤ) :
      (x j : ℂ) * mFourierBasis.repr uA₀ j + (y j : ℂ) * mFourierBasis.repr vA₀ j +
        (z j : ℂ) * mFourierBasis.repr w₀ j = 0 := by
    by_cases h : j 0 = 0 ∧ j 1 = 0
    · simp [((huS j).1 h).1, ((hvS j).1 h).1, hwM j h.1 h.2]
    · have hb : j 0 ≠ 0 ∨ j 1 ≠ 0 := not_and_or.mp h
      rw [((huS j).2 hb).1, ((hvS j).2 hb).1]
      exact hDiv j
  have hθA (j : Fin 3 → ℤ) (hj : (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0) :
      mFourierBasis.repr θA₀ j = 0 := by
    by_cases h : j 0 = 0 ∧ j 1 = 0
    · exact ((hθS j).1 h).1
    · rw [((hθS j).2 (not_and_or.mp h)).1]
      exact (hOdd j (hj.resolve_left h)).2
  have hθM (j : Fin 3 → ℤ) (hj : j 2 = 0) : mFourierBasis.repr θM₀ j = 0 := by
    by_cases h : j 0 = 0 ∧ j 1 = 0
    · rw [((hθS j).1 h).2]
      exact (hOdd j hj).2
    · exact ((hθS j).2 (not_and_or.mp h)).2
  obtain ⟨ua, va, w, θa, pa, Ua, Va, W, Ta, Pa, hua, hva, hw, hθa, hpa, hua₀, hva₀, hw₀, hθa₀,
    hFa, hZeroa, hEa⟩ :=
    rayleigh_benard_spatial_momentum_ivp_preserves_support step₁ step₂ Pr Ra hs₁ hs₂ hPr
      uA₀ vA₀ w₀ θA₀ (fun j h₀ h₁ => ⟨((huS j).1 ⟨h₀,h₁⟩).1,
        ((hvS j).1 ⟨h₀,h₁⟩).1, hwM j h₀ h₁⟩)
      (fun j hz => (hOdd j hz).1) hθA hDA
  obtain ⟨um, vm, θm, pm, Um, Vm, Tm, Pm, hum, hvm, hθm, hpm, hum₀, hvm₀, hθm₀, hFm, hZerom, hEm⟩ :=
    rayleigh_benard_spatial_horizontal_mean_torus_ivp step₁ step₂ Pr Ra hPr uM₀ vM₀ θM₀
      (fun j h => ⟨((huS j).2 h).2, ((hvS j).2 h).2, ((hθS j).2 h).2⟩) hθM
  let u := fun t => ua t + um t
  let v := fun t => va t + vm t
  let θ := fun t => θa t + θm t
  let p := fun t => pa t + pm t
  let U := fun j t => Ua j t + Um j t
  let V := fun j t => Va j t + Vm j t
  let T := fun j t => Ta j t + Tm j t
  let P := fun j t => Pa j t + Pm j t
  refine ⟨u, v, w, θ, p, U, V, W, T, P, hua.add hum, hva.add hvm, hw, hθa.add hθm, hpa.add hpm,
    by simpa only [u, hua₀, hum₀] using hu₀,
    by simpa only [v, hva₀, hvm₀] using hv₀, hw₀,
    by simpa only [θ, hθa₀, hθm₀] using hθ₀, ?_, ?_⟩
  · intro t j
    obtain ⟨huF, hvF, hwF, hθF, hpF, hdF⟩ := hFa t j
    obtain ⟨huM, hvM, hθM, hpM⟩ := hFm t j
    refine ⟨?_, ?_, hwF, ?_, ?_, ?_⟩
    · simp only [u, U, map_add, lp.coeFn_add, Pi.add_apply, huF, huM]
    · simp only [v, V, map_add, lp.coeFn_add, Pi.add_apply, hvF, hvM]
    · simp only [θ, T, map_add, lp.coeFn_add, Pi.add_apply, hθF, hθM]
    · simp only [p, P, map_add, lp.coeFn_add, Pi.add_apply, hpF, hpM]
    · have he : (x j : ℂ) * Um j t + (y j : ℂ) * Vm j t = 0 := by
        by_cases h : j 0 = 0 ∧ j 1 = 0
        · obtain ⟨hx, hy⟩ := hAxes j h.1 h.2
          simp [hx, hy]
        · obtain ⟨huZ, hvZ, _, _⟩ := hZerom j (not_and_or.mp h) t
          simp [huZ, hvZ]
      change (x j : ℂ) * Ua j t + (y j : ℂ) * Va j t + (z j : ℂ) * W j t = 0 at hdF
      change (x j : ℂ) * U j t + (y j : ℂ) * V j t + (z j : ℂ) * W j t = 0
      dsimp only [U, V]
      linear_combination hdF + he
  · intro j t
    by_cases h : j 0 = 0 ∧ j 1 = 0
    · have hU : U j = Um j := funext fun r => by simp [U, (hZeroa j h.1 h.2 r).1]
      have hV : V j = Vm j := funext fun r => by simp [V, (hZeroa j h.1 h.2 r).2.1]
      have hW : W j = fun _ => 0 := funext fun r => (hZeroa j h.1 h.2 r).2.2.1
      have hT : T j = Tm j := funext fun r => by simp [T, (hZeroa j h.1 h.2 r).2.2.2.1]
      have hP : P j = Pm j := funext fun r => by simp [P, (hZeroa j h.1 h.2 r).2.2.2.2]
      dsimp only
      rw [hU, hV, hW, hT, hP]
      obtain ⟨huD, hvD, hθD, hPz, hPP⟩ := hEm j h.1 h.2 t
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [rayleighSpatialWavenumbers, h.1, h.2] using huD
      · simpa [rayleighSpatialWavenumbers, h.1, h.2] using hvD
      · have hWz : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t := hasDerivAt_const _ _
        change HasDerivAt (fun _ : ℝ => (0 : ℂ))
          (-(Complex.I * ((Real.pi * (j 2 : ℝ) : ℝ) : ℂ)) * Pm j t -
            (((Pr * _) : ℝ) : ℂ) * 0 + ((Pr * Ra : ℝ) : ℂ) * Tm j t) t
        rw [mul_zero, sub_zero, hPz]
        exact hWz
      · simpa [rayleighSpatialWavenumbers, h.1, h.2] using hθD
      · simpa [rayleighSpatialWavenumbers, h.1, h.2] using hPP
    · have hb : j 0 ≠ 0 ∨ j 1 ≠ 0 := not_and_or.mp h
      have hU : U j = Ua j := funext fun r => by simp [U, (hZerom j hb r).1]
      have hV : V j = Va j := funext fun r => by simp [V, (hZerom j hb r).2.1]
      have hT : T j = Ta j := funext fun r => by simp [T, (hZerom j hb r).2.2.1]
      have hP : P j = Pa j := funext fun r => by simp [P, (hZerom j hb r).2.2.2]
      dsimp only
      rw [hU, hV, hT, hP]
      exact hEa j hb t

/-- The Cartesian Fourier equations imposed at strictly positive times. -/
def RayleighSpatialCartesianModesAfterZero (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ) : Prop :=
  ∀ j : Fin 3 → ℤ, ∀ t > 0,
    let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
    let q := x ^ 2 + y ^ 2 + z ^ 2
    HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
    HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
    HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
      ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
    HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
    (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
/-- The Cartesian modes are unique on nonnegative time under the
positive-time equations and continuity at the initial date. -/
theorem rayleigh_benard_spatial_cartesian_modes_unique_after_zero (step₁ step₂ Pr Ra : ℝ)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hInit : ∀ j, U j 0 = U' j 0 ∧ V j 0 = V' j 0 ∧ W j 0 = W' j 0 ∧ T j 0 = T' j 0)
    (hCont : ∀ j, ContinuousOn (U j) (Set.Ici 0) ∧ ContinuousOn (V j) (Set.Ici 0) ∧
      ContinuousOn (W j) (Set.Ici 0) ∧ ContinuousOn (T j) (Set.Ici 0))
    (hCont' : ∀ j, ContinuousOn (U' j) (Set.Ici 0) ∧ ContinuousOn (V' j) (Set.Ici 0) ∧
      ContinuousOn (W' j) (Set.Ici 0) ∧ ContinuousOn (T' j) (Set.Ici 0))
    (h : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U' V' W' T' P') :
    ∀ j, Set.EqOn (U j) (U' j) (Set.Ici 0) ∧ Set.EqOn (V j) (V' j) (Set.Ici 0) ∧
      Set.EqOn (W j) (W' j) (Set.Ici 0) ∧ Set.EqOn (T j) (T' j) (Set.Ici 0) := by
  intro j
  let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let q := x ^ 2 + y ^ 2 + z ^ 2
  have hGauge (A B C D E : (Fin 3 → ℤ) → ℝ → ℂ)
      (hODE : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra A B C D E) (t : ℝ) (ht : 0 < t) :
      let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * D j t
      HasDerivAt (A j) (-(Complex.I * (x : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * A j t) t ∧
      HasDerivAt (B j) (-(Complex.I * (y : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * B j t) t ∧
      HasDerivAt (C j) (-(Complex.I * (z : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * C j t +
        ((Pr * Ra : ℝ) : ℂ) * D j t) t ∧
      HasDerivAt (D j) (C j t - (q : ℂ) * D j t) t := by
    let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * D j t
    have hP : -(q : ℂ) * E j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * D j t :=
      (hODE j t ht).2.2.2.2
    obtain ⟨hx, hy, hz⟩ := rayleigh_benard_spatial_pressure_gradient x y z Pr Ra (D j t) (E j t) hP
    have hEq (k : ℝ) (hk : (k : ℂ) * E j t = (k : ℂ) * Q) :
        -(Complex.I * (k : ℂ)) * E j t = -(Complex.I * (k : ℂ)) * Q := by
      calc
        _ = -Complex.I * ((k : ℂ) * E j t) := by ring
        _ = -Complex.I * ((k : ℂ) * Q) := congrArg (-Complex.I * ·) hk
        _ = _ := by ring
    change HasDerivAt (A j) (-(Complex.I * (x : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * A j t) t ∧
      HasDerivAt (B j) (-(Complex.I * (y : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * B j t) t ∧
      HasDerivAt (C j) (-(Complex.I * (z : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * C j t +
        ((Pr * Ra : ℝ) : ℂ) * D j t) t ∧
      HasDerivAt (D j) (C j t - (q : ℂ) * D j t) t
    rw [← hEq x hx, ← hEq y hy, ← hEq z hz]
    exact ⟨(hODE j t ht).1, (hODE j t ht).2.1, (hODE j t ht).2.2.1, (hODE j t ht).2.2.2.1⟩
  exact rayleigh_benard_spatial_momentum_unique_positive_time x y z Pr Ra
    (U j) (V j) (W j) (T j) (U' j) (V' j) (W' j) (T' j)
    (hInit j) (hCont j) (hCont' j) (hGauge U V W T P h) (hGauge U' V' W' T' P' h')

set_option maxHeartbeats 850000 in
set_option maxHeartbeats 1200000 in
/-- Strongly continuous periodic velocity and temperature fields are
unique when their modal equations hold at strictly positive times. -/
theorem rayleigh_benard_spatial_cartesian_fields_unique_after_zero (step₁ step₂ Pr Ra : ℝ)
    (u v w θ u' v' w' θ' : ℝ≥0 → SpatialLayer)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hCont : Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ)
    (hCont' : Continuous u' ∧ Continuous v' ∧ Continuous w' ∧ Continuous θ')
    (hInit : u 0 = u' 0 ∧ v 0 = v' 0 ∧ w 0 = w' 0 ∧ θ 0 = θ' 0)
    (hRepr : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
      mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t)
    (hRepr' : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u' t) j = U' j t ∧ mFourierBasis.repr (v' t) j = V' j t ∧
      mFourierBasis.repr (w' t) j = W' j t ∧ mFourierBasis.repr (θ' t) j = T' j t)
    (h : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U' V' W' T' P') :
    u = u' ∧ v = v' ∧ w = w' ∧ θ = θ' := by
  let b := mFourierBasis (d := Fin 3)
  have hEq₀ (j : Fin 3 → ℤ) : U j 0 = U' j 0 ∧ V j 0 = V' j 0 ∧
      W j 0 = W' j 0 ∧ T j 0 = T' j 0 := by
    obtain ⟨hu, hv, hw, hθ⟩ := hRepr 0 j
    obtain ⟨hu', hv', hw', hθ'⟩ := hRepr' 0 j
    refine ⟨hu.symm.trans ?_, hv.symm.trans ?_, hw.symm.trans ?_, hθ.symm.trans ?_⟩
    · rwa [hInit.1]
    · rwa [hInit.2.1]
    · rwa [hInit.2.2.1]
    · rwa [hInit.2.2.2]
  have hCoeffCont (f : ℝ≥0 → SpatialLayer) (hf : Continuous f) (A : ℝ → ℂ)
      (j : Fin 3 → ℤ) (hA : ∀ t, b.repr (f t) j = A t) : ContinuousOn A (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : ℝ≥0 => A t)
    have hEqA : (fun t : ℝ≥0 => A t) = fun t : ℝ≥0 => b.repr (f t) j :=
      funext fun t => (hA t).symm
    rw [hEqA]
    exact (lp.evalCLM ℂ (fun _ : Fin 3 → ℤ => ℂ) 2 j).continuous.comp (b.repr.continuous.comp hf)
  have hEq := rayleigh_benard_spatial_cartesian_modes_unique_after_zero step₁ step₂ Pr Ra
    U V W T P U' V' W' T' P' hEq₀
    (fun j => ⟨hCoeffCont u hCont.1 (U j) j (fun t => (hRepr t j).1),
      hCoeffCont v hCont.2.1 (V j) j (fun t => (hRepr t j).2.1),
      hCoeffCont w hCont.2.2.1 (W j) j (fun t => (hRepr t j).2.2.1),
      hCoeffCont θ hCont.2.2.2 (T j) j (fun t => (hRepr t j).2.2.2)⟩)
    (fun j => ⟨hCoeffCont u' hCont'.1 (U' j) j (fun t => (hRepr' t j).1),
      hCoeffCont v' hCont'.2.1 (V' j) j (fun t => (hRepr' t j).2.1),
      hCoeffCont w' hCont'.2.2.1 (W' j) j (fun t => (hRepr' t j).2.2.1),
      hCoeffCont θ' hCont'.2.2.2 (T' j) j (fun t => (hRepr' t j).2.2.2)⟩) h h'
  have hState (f g : ℝ≥0 → SpatialLayer) (B C : (Fin 3 → ℤ) → ℝ → ℂ)
      (hf : ∀ t j, b.repr (f t) j = B j t) (hg : ∀ t j, b.repr (g t) j = C j t)
      (hBC : ∀ j, Set.EqOn (B j) (C j) (Set.Ici 0)) : f = g := by
    funext t
    apply b.repr.injective
    ext j
    rw [hf, hg]
    exact hBC j (show (0 : ℝ) ≤ t from t.2)
  exact ⟨hState u u' U U' (fun t j => (hRepr t j).1) (fun t j => (hRepr' t j).1)
      (fun j => (hEq j).1),
    hState v v' V V' (fun t j => (hRepr t j).2.1) (fun t j => (hRepr' t j).2.1)
      (fun j => (hEq j).2.1),
    hState w w' W W' (fun t j => (hRepr t j).2.2.1) (fun t j => (hRepr' t j).2.2.1)
      (fun j => (hEq j).2.2.1),
    hState θ θ' T T' (fun t j => (hRepr t j).2.2.2) (fun t j => (hRepr' t j).2.2.2)
      (fun j => (hEq j).2.2.2)⟩

end Coelestis.ContinuumMechanics
