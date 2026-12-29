import Coelestis.ContinuumMechanics.RayleighBenardProductTorus

/-!
# FL-20 · Planar product-torus momentum and pressure

The actual planar active-sector initial-value solution is reconstructed in
the Fourier representation of the linear Boussinesq equations. The
velocity coefficients are solenoidal. The pressure multiplier enforces the
horizontal and vertical momentum equations and the pressure Poisson equation
at each active Fourier index.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Coelestis.ContinuumMechanics

local notation "FourierLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- The reconstructed planar Fourier coefficients satisfy both momentum equations,
the heat equation, and the pressure equation with physical horizontal and vertical
wavenumbers. This is the coefficientwise system on the active sector. -/
theorem rayleigh_benard_product_torus_momentum_mode (step Pr Ra : ℝ) (j : Fin 2 → ℤ)
    (hx : rayleighLayerHorizontal step j ≠ 0)
    (A B : ℝ → ℂ) (t : ℝ)
    (hA : let x := rayleighLayerHorizontal step j
      let z := rayleighLayerVertical j
      let q := x ^ 2 + z ^ 2
      let s := (rayleighLayerVelocity step j).2
      HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * B t) t)
    (hB : let x := rayleighLayerHorizontal step j
      let z := rayleighLayerVertical j
      let q := x ^ 2 + z ^ 2
      let s := (rayleighLayerVelocity step j).2
      HasDerivAt B ((s : ℂ) * A t - (q : ℂ) * B t) t) :
    let x := rayleighLayerHorizontal step j
    let z := rayleighLayerVertical j
    let q := x ^ 2 + z ^ 2
    let u := fun s => ((rayleighLayerVelocity step j).1 : ℂ) * A s
    let w := fun s => ((rayleighLayerVelocity step j).2 : ℂ) * A s
    let p := rayleighLayerPressureMultiplier step Pr Ra j * B t
    HasDerivAt u (-(Complex.I * (x : ℂ)) * p - ((Pr * q : ℝ) : ℂ) * u t) t ∧
      HasDerivAt w (-(Complex.I * (z : ℂ)) * p - ((Pr * q : ℝ) : ℂ) * w t +
        ((Pr * Ra : ℝ) : ℂ) * B t) t ∧
      HasDerivAt B (w t - (q : ℂ) * B t) t ∧
      (-(q : ℂ)) * p = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * B t := by
  dsimp only at hA hB ⊢
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  let q := x ^ 2 + z ^ 2
  let a := (rayleighLayerVelocity step j).1
  let s := (rayleighLayerVelocity step j).2
  let c := rayleighLayerPressureMultiplier step Pr Ra j
  have hx' : x ≠ 0 := hx
  have hq : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx') (sq_nonneg z)
  have hd : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have haCoupling : a * (Pr * Ra * s) = -(Pr * Ra * x * z / q) := by
    change (-(z * (x / |x|)) / Real.sqrt q) * (Pr * Ra * (|x| / Real.sqrt q)) = _
    have h : (-(z * (x / |x|)) / Real.sqrt q) * (Pr * Ra * (|x| / Real.sqrt q)) =
        -(Pr * Ra * x * z / Real.sqrt q ^ 2) := by
      field_simp [(abs_pos.mpr hx').ne', hd.ne'] <;> ring
    rw [h, hs]
  have hsCoupling : s * (Pr * Ra * s) = Pr * Ra - Pr * Ra * z ^ 2 / q := by
    have hss : s ^ 2 = x ^ 2 / q := by
      change (|x| / Real.sqrt q) ^ 2 = x ^ 2 / q
      rw [div_pow, sq_abs, hs]
    calc
      _ = Pr * Ra * s ^ 2 := by ring
      _ = _ := by rw [hss]; field_simp [hq.ne']; dsimp only [q]; ring
  have hPressure (l : ℝ) :
      -(Complex.I * (l : ℂ)) * c = ((-(Pr * Ra * z * l / q) : ℝ) : ℂ) := by
    change -(Complex.I * (l : ℂ)) * (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) = _
    push_cast
    calc
      _ = ((Pr : ℂ) * (Ra : ℂ) * (z : ℂ) * (l : ℂ) / (q : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hA' : HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * B t) t := hA
  refine ⟨?_, ?_, hB, ?_⟩
  · change HasDerivAt (fun r => (a : ℂ) * A r)
      (-(Complex.I * (x : ℂ)) * (c * B t) - ((Pr * q : ℝ) : ℂ) * ((a : ℂ) * A t)) t
    refine (hA'.const_mul (a : ℂ)).congr_deriv ?_
    rw [show -(Complex.I * (x : ℂ)) * (c * B t) =
        -(Complex.I * (x : ℂ)) * c * B t by ring, hPressure x]
    have h : (a : ℂ) * ((Pr * Ra * s : ℝ) : ℂ) =
        ((-(Pr * Ra * z * x / q) : ℝ) : ℂ) := by
      exact_mod_cast haCoupling.trans (by ring : -(Pr * Ra * x * z / q) = _)
    push_cast at h ⊢
    linear_combination B t * h
  · change HasDerivAt (fun r => (s : ℂ) * A r)
      (-(Complex.I * (z : ℂ)) * (c * B t) - ((Pr * q : ℝ) : ℂ) * ((s : ℂ) * A t) +
        ((Pr * Ra : ℝ) : ℂ) * B t) t
    refine (hA'.const_mul (s : ℂ)).congr_deriv ?_
    rw [show -(Complex.I * (z : ℂ)) * (c * B t) =
        -(Complex.I * (z : ℂ)) * c * B t by ring, hPressure z]
    have h : (s : ℂ) * ((Pr * Ra * s : ℝ) : ℂ) =
        ((Pr * Ra - Pr * Ra * z ^ 2 / q : ℝ) : ℂ) := by exact_mod_cast hsCoupling
    push_cast at h ⊢
    linear_combination B t * h
  · change (-(q : ℂ)) * (c * B t) = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * B t
    dsimp only [c, rayleighLayerPressureMultiplier]
    change (-(q : ℂ)) * (((( -(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * B t) = _
    push_cast
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    field_simp [hqc]

/-- The active planar torus data determine the evolved Fourier coefficients of
both velocities, the temperature and pressure, with the coefficientwise
momentum, heat and pressure equations. -/
theorem rayleigh_benard_product_torus_momentum_ivp (step Pr Ra : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) (v₀ θ₀ : FourierLayer)
    (hSupport : ∀ j : Fin 2 → ℤ, j 0 = 0 ∨ j 1 = 0 →
      mFourierBasis.repr v₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0) :
    ∃ (u w θ p : ℝ≥0 → FourierLayer) (U W T P : (Fin 2 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 2 → ℤ),
        mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (w t) j = W j t ∧
        mFourierBasis.repr (θ t) j = T j t ∧ mFourierBasis.repr (p t) j = P j t ∧
        (rayleighLayerHorizontal step j : ℂ) * U j t +
          (rayleighLayerVertical j : ℂ) * W j t = 0) ∧
      ∀ j : Fin 2 → ℤ, j 0 ≠ 0 → j 1 ≠ 0 → ∀ t,
        let x := rayleighLayerHorizontal step j
        let z := rayleighLayerVertical j
        let q := x ^ 2 + z ^ 2
        HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
          ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
        (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  obtain ⟨A, B, u, w, θ, _, hODE, _, hu, hw, hθ, hθ₀, hFreq⟩ :=
    rayleigh_benard_product_torus_active_ivp step Pr Ra hStep hPr v₀ θ₀ hSupport
  obtain ⟨p, hp, hPressure⟩ := rayleigh_benard_product_torus_pressure step Pr Ra θ hθ
  let U := fun j t => ((rayleighLayerVelocity step j).1 : ℂ) * A j t
  let W := fun j t => ((rayleighLayerVelocity step j).2 : ℂ) * A j t
  let P := fun j t => rayleighLayerPressureMultiplier step Pr Ra j * B j t
  refine ⟨u, w, θ, p, U, W, B, P, hu, hw, hθ, hp, hθ₀, ?_, ?_⟩
  · intro t j
    obtain ⟨hU, hW, hT, hD⟩ := hFreq t j
    refine ⟨hU, hW, hT, (hPressure t j).trans ?_, ?_⟩
    · change _ = rayleighLayerPressureMultiplier step Pr Ra j * B j t
      rw [hT]
    · simpa only [hU, hW] using hD
  · intro j hj₀ hj₁ t
    have hx : rayleighLayerHorizontal step j ≠ 0 :=
      mul_ne_zero hStep.ne' (Int.cast_ne_zero.mpr hj₀)
    exact rayleigh_benard_product_torus_momentum_mode step Pr Ra j hx (A j) (B j) t
      (hODE j hj₀ hj₁ t).1 (hODE j hj₀ hj₁ t).2

end Coelestis.ContinuumMechanics
