import Coelestis.ContinuumMechanics.RayleighBenardThreeDimensionalTorus

/-!
# FL-20 · Three-dimensional periodic Cartesian momentum

The initial velocity is specified in Cartesian components on a layer with two
periodic horizontal coordinates and a reflected vertical coordinate. The
Fourier divergence constraint gives the active longitudinal amplitude and the
independent transverse amplitude. Their strongly continuous evolutions attain
the Cartesian initial fields and solve every nonzero-horizontal Fourier
momentum, heat and pressure equation, including the vertically constant
transverse modes. The horizontal mean has its separate shear and thermal
evolution.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal lp

namespace Coelestis.ContinuumMechanics

open private rayleighFourierMultiplier from Coelestis.ContinuumMechanics.RayleighBenardProductTorus

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

set_option maxHeartbeats 650000 in
/-- Project physical velocity data in the nonzero-horizontal sector to
longitudinal and transverse amplitudes. The vertical-zero coefficient of
the vertical velocity vanishes in the odd plate sector. -/
theorem rayleigh_benard_spatial_initial_amplitudes (step₁ step₂ : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (u₀ v₀ w₀ : SpatialLayer)
    (hMean : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr w₀ j = 0)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr w₀ j = 0)
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ a₀ b₀ : SpatialLayer,
      (∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → mFourierBasis.repr a₀ j = 0) ∧
      (∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → mFourierBasis.repr b₀ j = 0) ∧
      ∀ j : Fin 3 → ℤ,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let l := rayleighLongitudinalPolarization x y z
        let r := rayleighTransversePolarization x y
        mFourierBasis.repr u₀ j = (l.1 : ℂ) * mFourierBasis.repr a₀ j +
          (r.1 : ℂ) * mFourierBasis.repr b₀ j ∧
        mFourierBasis.repr v₀ j = (l.2.1 : ℂ) * mFourierBasis.repr a₀ j +
          (r.2.1 : ℂ) * mFourierBasis.repr b₀ j ∧
        mFourierBasis.repr w₀ j = (l.2.2 : ℂ) * mFourierBasis.repr a₀ j := by
  let basis := mFourierBasis (d := Fin 3)
  let x := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let l := fun j => rayleighLongitudinalPolarization (x j) (y j) (z j)
  let r := fun j => rayleighTransversePolarization (x j) (y j)
  have hξ (j : Fin 3 → ℤ) (hj : ¬ (j 0 = 0 ∧ j 1 = 0)) : 0 < x j ^ 2 + y j ^ 2 := by
    by_cases h₀ : j 0 = 0
    · have h₁ : j 1 ≠ 0 := fun h => hj ⟨h₀, h⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero hs₂.ne' (Int.cast_ne_zero.mpr h₁)))
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero hs₁.ne' (Int.cast_ne_zero.mpr h₀))) (sq_nonneg _)
  have hOne (j : Fin 3 → ℤ) :
      ‖((l j).1 : ℂ)‖ ≤ 1 ∧ ‖((l j).2.1 : ℂ)‖ ≤ 1 ∧ ‖((l j).2.2 : ℂ)‖ ≤ 1 ∧
      ‖((r j).1 : ℂ)‖ ≤ 1 ∧ ‖((r j).2.1 : ℂ)‖ ≤ 1 := by
    by_cases hj : j 0 = 0 ∧ j 1 = 0
    · have hx : x j = 0 := by simp [x, rayleighSpatialWavenumbers, hj.1]
      have hy : y j = 0 := by simp [y, rayleighSpatialWavenumbers, hj.2]
      simp [l, r, rayleighLongitudinalPolarization, rayleighTransversePolarization, hx, hy]
    · obtain ⟨_, _, hll, hrr, _, _, _, _⟩ :=
        rayleigh_benard_solenoidal_polarizations (x j) (y j) (z j) (hξ j hj)
      change (l j).1 ^ 2 + (l j).2.1 ^ 2 + (l j).2.2 ^ 2 = 1 at hll
      change (r j).1 ^ 2 + (r j).2.1 ^ 2 + (0 : ℝ) ^ 2 = 1 at hrr
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (l j).2.1, sq_nonneg (l j).2.2]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (l j).1, sq_nonneg (l j).2.2]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (l j).1, sq_nonneg (l j).2.1]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (r j).2.1]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (r j).1]) zero_le_one⟩
  let mulF (c : (Fin 3 → ℤ) → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) (f : SpatialLayer) :=
    rayleighFourierMultiplier c 1 zero_le_one hc (basis.repr f)
  let aa := mulF (fun j => ((l j).1 : ℂ)) (fun j => (hOne j).1) u₀ +
    mulF (fun j => ((l j).2.1 : ℂ)) (fun j => (hOne j).2.1) v₀ +
    mulF (fun j => ((l j).2.2 : ℂ)) (fun j => (hOne j).2.2.1) w₀
  let bb := mulF (fun j => ((r j).1 : ℂ)) (fun j => (hOne j).2.2.2.1) u₀ +
    mulF (fun j => ((r j).2.1 : ℂ)) (fun j => (hOne j).2.2.2.2) v₀
  refine ⟨basis.repr.symm aa, basis.repr.symm bb, ?_, ?_, ?_⟩
  · intro j hj
    change basis.repr (basis.repr.symm aa) j = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    change ((l j).1 : ℂ) * basis.repr u₀ j + ((l j).2.1 : ℂ) * basis.repr v₀ j +
      ((l j).2.2 : ℂ) * basis.repr w₀ j = 0
    rcases hj with h | h
    · obtain ⟨hu, hv, hw⟩ := hMean j h.1 h.2
      change basis.repr u₀ j = 0 at hu
      change basis.repr v₀ j = 0 at hv
      change basis.repr w₀ j = 0 at hw
      simp [hu, hv, hw]
    · have hz : z j = 0 := by simp [z, rayleighSpatialWavenumbers, h]
      have hw := hOdd j h
      change basis.repr w₀ j = 0 at hw
      simp [l, rayleighLongitudinalPolarization, hz, hw]
  · intro j hj₀ hj₁
    change basis.repr (basis.repr.symm bb) j = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    obtain ⟨hu, hv, _⟩ := hMean j hj₀ hj₁
    change basis.repr u₀ j = 0 at hu
    change basis.repr v₀ j = 0 at hv
    change ((r j).1 : ℂ) * basis.repr u₀ j + ((r j).2.1 : ℂ) * basis.repr v₀ j = 0
    simp [hu, hv]
  · intro j
    change basis.repr u₀ j = ((l j).1 : ℂ) * basis.repr (basis.repr.symm aa) j +
      ((r j).1 : ℂ) * basis.repr (basis.repr.symm bb) j ∧
      basis.repr v₀ j = ((l j).2.1 : ℂ) * basis.repr (basis.repr.symm aa) j +
        ((r j).2.1 : ℂ) * basis.repr (basis.repr.symm bb) j ∧
      basis.repr w₀ j = ((l j).2.2 : ℂ) * basis.repr (basis.repr.symm aa) j
    simp only [LinearIsometryEquiv.apply_symm_apply]
    by_cases hj : j 0 = 0 ∧ j 1 = 0
    · obtain ⟨hu, hv, hw⟩ := hMean j hj.1 hj.2
      change basis.repr u₀ j = 0 at hu
      change basis.repr v₀ j = 0 at hv
      change basis.repr w₀ j = 0 at hw
      have ha : aa j = 0 := by
        change ((l j).1 : ℂ) * basis.repr u₀ j + ((l j).2.1 : ℂ) * basis.repr v₀ j +
          ((l j).2.2 : ℂ) * basis.repr w₀ j = 0
        simp [hu, hv, hw]
      have hb : bb j = 0 := by
        change ((r j).1 : ℂ) * basis.repr u₀ j + ((r j).2.1 : ℂ) * basis.repr v₀ j = 0
        simp [hu, hv]
      simp [hu, hv, hw, ha, hb]
    · exact rayleigh_benard_solenoidal_coefficient_decomposition (x j) (y j) (z j) (hξ j hj)
        (basis.repr u₀ j) (basis.repr v₀ j) (basis.repr w₀ j) (hDiv j)

/-- Reconstruct all Cartesian momentum equations at a nonzero horizontal
frequency from the longitudinal, transverse and temperature mode equations. -/
theorem rayleigh_benard_spatial_momentum_mode (x y z Pr Ra : ℝ)
    (hξ : 0 < x ^ 2 + y ^ 2) (A B T : ℝ → ℂ) (t : ℝ)
    (hA : let k := Real.sqrt (x ^ 2 + y ^ 2)
      let q := k ^ 2 + z ^ 2
      let s := k / Real.sqrt q
      HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * T t) t)
    (hB : HasDerivAt B (((-(Pr * (x ^ 2 + y ^ 2 + z ^ 2)) : ℝ) : ℂ) * B t) t)
    (hT : let k := Real.sqrt (x ^ 2 + y ^ 2)
      let q := k ^ 2 + z ^ 2
      let s := k / Real.sqrt q
      HasDerivAt T ((s : ℂ) * A t - (q : ℂ) * T t) t) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let U := fun t => (l.1 : ℂ) * A t + (r.1 : ℂ) * B t
    let V := fun t => (l.2.1 : ℂ) * A t + (r.2.1 : ℂ) * B t
    let W := fun t => (l.2.2 : ℂ) * A t
    let P := (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T t
    HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U t) t ∧
    HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V t) t ∧
    HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W t +
      ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
    HasDerivAt T (W t - (q : ℂ) * T t) t ∧
    (-(q : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t := by
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  let q := x ^ 2 + y ^ 2 + z ^ 2
  let s := k / Real.sqrt q
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  let p := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I
  have hkSq : k ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hξ.le
  have hq : 0 < q := add_pos_of_pos_of_nonneg hξ (sq_nonneg _)
  have hqEq : k ^ 2 + z ^ 2 = q := congrArg (· + z ^ 2) hkSq
  change HasDerivAt A (((-(Pr * (k ^ 2 + z ^ 2)) : ℝ) : ℂ) * A t +
    ((Pr * Ra * (k / Real.sqrt (k ^ 2 + z ^ 2)) : ℝ) : ℂ) * T t) t at hA
  change HasDerivAt T (((k / Real.sqrt (k ^ 2 + z ^ 2) : ℝ) : ℂ) * A t -
    ((k ^ 2 + z ^ 2 : ℝ) : ℂ) * T t) t at hT
  rw [hqEq] at hA hT
  have hAz : HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * T t) t := hA
  have hB' : HasDerivAt B (((-(Pr * q) : ℝ) : ℂ) * B t) t := hB
  have hz : l.2.2 = s := by change k / Real.sqrt (k ^ 2 + z ^ 2) = _; rw [hqEq]
  obtain ⟨_, _, _, _, _, hx, hy, hw⟩ := rayleigh_benard_solenoidal_polarizations x y z hξ
  change k / Real.sqrt (k ^ 2 + z ^ 2) * l.1 = -(z * x / (k ^ 2 + z ^ 2)) at hx
  change k / Real.sqrt (k ^ 2 + z ^ 2) * l.2.1 = -(z * y / (k ^ 2 + z ^ 2)) at hy
  change k / Real.sqrt (k ^ 2 + z ^ 2) * l.2.2 = 1 - z ^ 2 / (k ^ 2 + z ^ 2) at hw
  rw [hqEq] at hx hy hw
  have hPressure (d : ℝ) :
      -(Complex.I * (d : ℂ)) * p = ((-(Pr * Ra * z * d / q) : ℝ) : ℂ) := by
    dsimp only [p]
    push_cast
    calc
      _ = ((Pr : ℂ) * (Ra : ℂ) * (z : ℂ) * (d : ℂ) / (q : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hHoriz (a b d : ℝ) (ha : s * a = -(z * d / q)) :
      HasDerivAt (fun τ => (a : ℂ) * A τ + (b : ℂ) * B τ)
        (-(Complex.I * (d : ℂ)) * (p * T t) -
          ((Pr * q : ℝ) : ℂ) * ((a : ℂ) * A t + (b : ℂ) * B t)) t := by
    refine ((hAz.const_mul (a : ℂ)).add (hB'.const_mul (b : ℂ))).congr_deriv ?_
    rw [show -(Complex.I * (d : ℂ)) * (p * T t) =
      -(Complex.I * (d : ℂ)) * p * T t by ring, hPressure d]
    have h : (a : ℂ) * ((Pr * Ra * s : ℝ) : ℂ) =
        ((-(Pr * Ra * z * d / q) : ℝ) : ℂ) := by
      exact_mod_cast (show a * (Pr * Ra * s) = -(Pr * Ra * z * d / q) by
        calc
          _ = Pr * Ra * (s * a) := by ring
          _ = _ := by rw [ha]; ring)
    push_cast at h ⊢
    linear_combination T t * h
  refine ⟨hHoriz l.1 r.1 x hx, hHoriz l.2.1 r.2.1 y hy, ?_, ?_, ?_⟩
  · change HasDerivAt (fun τ => (l.2.2 : ℂ) * A τ)
      (-(Complex.I * (z : ℂ)) * (p * T t) -
        ((Pr * q : ℝ) : ℂ) * ((l.2.2 : ℂ) * A t) + ((Pr * Ra : ℝ) : ℂ) * T t) t
    refine (hAz.const_mul (l.2.2 : ℂ)).congr_deriv ?_
    rw [show -(Complex.I * (z : ℂ)) * (p * T t) =
      -(Complex.I * (z : ℂ)) * p * T t by ring, hPressure z]
    have h : (l.2.2 : ℂ) * ((Pr * Ra * s : ℝ) : ℂ) =
        ((Pr * Ra - Pr * Ra * z * z / q : ℝ) : ℂ) := by
      exact_mod_cast (show l.2.2 * (Pr * Ra * s) = Pr * Ra - Pr * Ra * z * z / q by
        calc
          _ = Pr * Ra * (k / Real.sqrt q * l.2.2) := by dsimp only [s]; ring
          _ = _ := by rw [hw]; ring)
    push_cast at h ⊢
    linear_combination T t * h
  · change HasDerivAt T ((l.2.2 : ℂ) * A t - (q : ℂ) * T t) t
    rw [hz]
    exact hT
  · change (-(q : ℂ)) * (p * T t) = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t
    dsimp only [p]
    push_cast
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    field_simp [hqc]

set_option maxHeartbeats 1200000 in
/-- The Cartesian momentum trajectory from nonzero-horizontal data remains
in that sector. It therefore has zero horizontal-mean pressure, velocity
and temperature throughout the evolution. -/
theorem rayleigh_benard_spatial_momentum_ivp_preserves_support (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hMean : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr w₀ j = 0)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr w₀ j = 0)
    (hThermal : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr θ₀ j = 0)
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
      (∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → ∀ t,
        U j t = 0 ∧ V j t = 0 ∧ W j t = 0 ∧ T j t = 0 ∧ P j t = 0) ∧
      ∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
        HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
          ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
        (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  obtain ⟨a₀, b₀, hA₀s, hB₀s, hCart⟩ :=
    rayleigh_benard_spatial_initial_amplitudes step₁ step₂ hs₁ hs₂ u₀ v₀ w₀ hMean hOdd hDiv
  obtain ⟨A, T, u, v, w, θ, p, hIn, hAxis, hODE, _, hu, hv, hw, hθ, hp, hθ₀, hOut⟩ :=
    rayleigh_benard_spatial_torus_ivp step₁ step₂ Pr Ra hs₁ hs₂ hPr a₀ b₀ θ₀
      (fun j h => ⟨hA₀s j h, hThermal j h⟩) hB₀s
  let x := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let q := fun j => x j ^ 2 + y j ^ 2 + z j ^ 2
  let l := fun j => rayleighLongitudinalPolarization (x j) (y j) (z j)
  let r := fun j => rayleighTransversePolarization (x j) (y j)
  let B := fun j t => (Real.exp (-(Pr * q j) * t) : ℂ) * mFourierBasis.repr b₀ j
  let U := fun j t => ((l j).1 : ℂ) * A j t + ((r j).1 : ℂ) * B j t
  let V := fun j t => ((l j).2.1 : ℂ) * A j t + ((r j).2.1 : ℂ) * B j t
  let W := fun j t => ((l j).2.2 : ℂ) * A j t
  let P := fun j t => ((-(Pr * Ra * z j / q j) : ℝ) : ℂ) * Complex.I * T j t
  have hB₀ (j : Fin 3 → ℤ) : B j 0 = mFourierBasis.repr b₀ j := by
    simp [B]
  have hC (t : ℝ≥0) (j : Fin 3 → ℤ) :
      mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
      mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
      mFourierBasis.repr (p t) j = P j t ∧
      (x j : ℂ) * U j t + (y j : ℂ) * V j t + (z j : ℂ) * W j t = 0 := by
    obtain ⟨hU, hV, hW, hT, hP, _, hD⟩ := hOut t j
    refine ⟨hU, hV, hW, hT, hP, ?_⟩
    change mFourierBasis.repr (u t) j = U j t at hU
    change mFourierBasis.repr (v t) j = V j t at hV
    change mFourierBasis.repr (w t) j = W j t at hW
    rw [← hU, ← hV, ← hW]
    exact hD
  have hU₀ : u 0 = u₀ := by
    apply mFourierBasis.repr.injective
    ext j
    have h := (hC 0 j).1
    change mFourierBasis.repr (u 0) j = U j 0 at h
    rw [h]
    dsimp only [U]
    rw [(hIn j).1, hB₀ j]
    exact (hCart j).1.symm
  have hV₀ : v 0 = v₀ := by
    apply mFourierBasis.repr.injective
    ext j
    have h := (hC 0 j).2.1
    change mFourierBasis.repr (v 0) j = V j 0 at h
    rw [h]
    dsimp only [V]
    rw [(hIn j).1, hB₀ j]
    exact (hCart j).2.1.symm
  have hW₀ : w 0 = w₀ := by
    apply mFourierBasis.repr.injective
    ext j
    have h := (hC 0 j).2.2.1
    change mFourierBasis.repr (w 0) j = W j 0 at h
    rw [h]
    dsimp only [W]
    rw [(hIn j).1]
    exact (hCart j).2.2.symm
  have hZeroMean (j : Fin 3 → ℤ) (hj₀ : j 0 = 0) (hj₁ : j 1 = 0) (t : ℝ) :
      U j t = 0 ∧ V j t = 0 ∧ W j t = 0 ∧ T j t = 0 ∧ P j t = 0 := by
    obtain ⟨hAz, hTz⟩ := hAxis j (Or.inl ⟨hj₀, hj₁⟩) t
    have hBz : B j t = 0 := by simp [B, hB₀s j hj₀ hj₁]
    simp [U, V, W, P, hAz, hTz, hBz]
  refine ⟨u, v, w, θ, p, U, V, W, T, P, hu, hv, hw, hθ, hp, hU₀, hV₀, hW₀, hθ₀, hC,
    hZeroMean, ?_⟩
  intro j hj t
  have hξ : 0 < x j ^ 2 + y j ^ 2 := by
    rcases hj with h | h
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero hs₁.ne' (Int.cast_ne_zero.mpr h))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero hs₂.ne' (Int.cast_ne_zero.mpr h)))
  have hB : HasDerivAt (B j) (((-(Pr * q j) : ℝ) : ℂ) * B j t) t := by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-(Pr * q j) * τ))
        (Real.exp (-(Pr * q j) * t) * -(Pr * q j)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-(Pr * q j))).exp
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he).mul_const
      (mFourierBasis.repr b₀ j)).congr_deriv ?_
    dsimp [B]
    push_cast
    ring
  apply rayleigh_benard_spatial_momentum_mode (x j) (y j) (z j) Pr Ra hξ
    (A j) (B j) (T j) t ?_ hB ?_
  · by_cases hz : j 2 = 0
    · have hAz : A j = fun _ => 0 := funext fun s => (hAxis j (Or.inr hz) s).1
      have hTz : T j t = 0 := (hAxis j (Or.inr hz) t).2
      simpa only [hAz, hTz, mul_zero, add_zero, sub_zero] using (hasDerivAt_const t (0 : ℂ))
    · exact (hODE j hj hz t).1
  · by_cases hz : j 2 = 0
    · have hAz : A j t = 0 := (hAxis j (Or.inr hz) t).1
      have hTz : T j = fun _ => 0 := funext fun s => (hAxis j (Or.inr hz) s).2
      simpa only [hAz, hTz, mul_zero, add_zero, sub_zero] using (hasDerivAt_const t (0 : ℂ))
    · exact (hODE j hj hz t).2

set_option maxHeartbeats 650000 in
/-- The nonzero-horizontal three-dimensional periodic initial-value solution
attains its Cartesian velocity and temperature data in (L^2). The actual
Fourier coefficients solve all momentum and heat equations, including
the independent, vertically constant transverse modes. -/
theorem rayleigh_benard_spatial_momentum_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hMean : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr w₀ j = 0)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr w₀ j = 0)
    (hThermal : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr θ₀ j = 0)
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
      ∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
        HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
          ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
        (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  obtain ⟨u, v, w, θ, p, U, V, W, T, P, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀,
      hFreq, _, hODE⟩ :=
    rayleigh_benard_spatial_momentum_ivp_preserves_support step₁ step₂ Pr Ra hs₁ hs₂ hPr
      u₀ v₀ w₀ θ₀ hMean hOdd hThermal hDiv
  exact ⟨u, v, w, θ, p, U, V, W, T, P, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀, hFreq, hODE⟩

end Coelestis.ContinuumMechanics
