import Coelestis.ContinuumMechanics.RayleighBenardProductTorus
import Coelestis.ContinuumMechanics.RayleighBenardSolenoidalGeometry

/-!
# FL-20 · Three-dimensional nonzero-horizontal Fourier synthesis

Two horizontal periodic coordinates and the reflected vertical coordinate
form a product torus. The longitudinal velocity and temperature coefficients
evolve by the two-component Boussinesq equations, while the transverse
coefficients diffuse independently. The longitudinal and transverse
polarizations reconstruct the Cartesian velocity. The pressure is obtained
by a bounded Fourier multiplier. Horizontal-mean data have their separate
heat evolution.
-/

set_option autoImplicit false

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology lp

namespace Coelestis.ContinuumMechanics

open private normalized_real_mode_ivp hilbert_fourier_flow rayleighFourierMultiplier
  rayleighLayerPressureMultiplier_bound from Coelestis.ContinuumMechanics.RayleighBenardProductTorus

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Physical wavenumbers obtained from the three unit-circle coordinates. -/
noncomputable def rayleighSpatialWavenumbers (step₁ step₂ : ℝ) (j : Fin 3 → ℤ) : ℝ × ℝ × ℝ :=
  (step₁ * (j 0 : ℝ), step₂ * (j 1 : ℝ), Real.pi * (j 2 : ℝ))

set_option maxHeartbeats 1200000 in
/-- The nonzero-horizontal Fourier dynamics on a three-dimensional product torus,
from arbitrary longitudinal, transverse and temperature data in their indicated
sectors. The coefficientwise Cartesian velocity is solenoidal. -/
theorem rayleigh_benard_spatial_torus_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr)
    (a₀ b₀ θ₀ : SpatialLayer)
    (hActive : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr a₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0)
    (hTransverse : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → mFourierBasis.repr b₀ j = 0) :
    ∃ (A T : (Fin 3 → ℤ) → ℝ → ℂ) (u v w θ p : ℝ≥0 → SpatialLayer),
      (∀ j, A j 0 = mFourierBasis.repr a₀ j ∧ T j 0 = mFourierBasis.repr θ₀ j) ∧
      (∀ j, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → ∀ t, A j t = 0 ∧ T j t = 0) ∧
      (∀ j, (j 0 ≠ 0 ∨ j 1 ≠ 0) → j 2 ≠ 0 → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let k := Real.sqrt (x ^ 2 + y ^ 2)
        let q := k ^ 2 + z ^ 2
        let s := k / Real.sqrt q
        HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
          ((Pr * Ra * s : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) ((s : ℂ) * A j t - (q : ℂ) * T j t) t) ∧
      (∀ j t, 0 ≤ t →
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤
          (‖mFourierBasis.repr a₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
            Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) ∧
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧ θ 0 = θ₀ ∧
      ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        let l := rayleighLongitudinalPolarization x y z
        let r := rayleighTransversePolarization x y
        let B := (Real.exp (-(Pr * q) * t) : ℂ) * mFourierBasis.repr b₀ j
        mFourierBasis.repr (u t) j = (l.1 : ℂ) * A j t + (r.1 : ℂ) * B ∧
        mFourierBasis.repr (v t) j = (l.2.1 : ℂ) * A j t + (r.2.1 : ℂ) * B ∧
        mFourierBasis.repr (w t) j = (l.2.2 : ℂ) * A j t ∧
        mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T j t ∧
        (j 0 = 0 → j 1 = 0 → B = 0) ∧
        (x : ℂ) * mFourierBasis.repr (u t) j + (y : ℂ) * mFourierBasis.repr (v t) j +
          (z : ℂ) * mFourierBasis.repr (w t) j = 0 := by
  let basis := mFourierBasis (d := Fin 3)
  let v0 := basis.repr a₀
  let t0 := basis.repr θ₀
  let b0 := basis.repr b₀
  let x := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := fun j => (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let k := fun j => Real.sqrt (x j ^ 2 + y j ^ 2)
  let q := fun j => x j ^ 2 + y j ^ 2 + z j ^ 2
  let l := fun j => rayleighLongitudinalPolarization (x j) (y j) (z j)
  let r := fun j => rayleighTransversePolarization (x j) (y j)
  let c := |Pr * Ra + 1|
  let E := fun j => ‖v0 j‖ ^ 2 + ‖t0 j‖ ^ 2
  have hkSq (j : Fin 3 → ℤ) : k j ^ 2 = x j ^ 2 + y j ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hEq (j : Fin 3 → ℤ) : 0 ≤ q j := by dsimp [q]; positivity
  have hE : Summable E := by
    have h₁ := (lp.memℓp v0).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have h₂ := (lp.memℓp t0).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [E, ENNReal.toReal_ofNat, Real.rpow_two] using h₁.add h₂
  have hEpos (j : Fin 3 → ℤ) : 0 ≤ E j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hOne (j : Fin 3 → ℤ) :
      ∃ A T : ℝ → ℂ, A 0 = v0 j ∧ T 0 = t0 j ∧
        ((j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → ∀ t, A t = 0 ∧ T t = 0) ∧
        Continuous A ∧ Continuous T ∧
        ((j 0 ≠ 0 ∨ j 1 ≠ 0) → j 2 ≠ 0 → ∀ t,
          let s := k j / Real.sqrt (k j ^ 2 + z j ^ 2)
          HasDerivAt A (((-(Pr * (k j ^ 2 + z j ^ 2)) : ℝ) : ℂ) * A t +
            ((Pr * Ra * s : ℝ) : ℂ) * T t) t ∧
          HasDerivAt T ((s : ℂ) * A t - ((k j ^ 2 + z j ^ 2 : ℝ) : ℂ) * T t) t) ∧
        (∀ t ≥ 0, ‖A t‖ ^ 2 + ‖T t‖ ^ 2 ≤ E j * Real.exp ((c - 2 * min Pr 1 * q j) * t)) := by
    by_cases hAxis : (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0
    · obtain ⟨hA, hB⟩ := hActive j hAxis
      refine ⟨fun _ => 0, fun _ => 0, hA.symm, hB.symm, fun _ _ => ⟨rfl, rfl⟩,
        continuous_const, continuous_const, ?_, ?_⟩
      · rintro (h₀ | h₁) h₂
        · exact (hAxis.elim (fun h => h₀ h.1) h₂).elim
        · exact (hAxis.elim (fun h => h₁ h.2) h₂).elim
      · change v0 j = 0 at hA
        change t0 j = 0 at hB
        simp [E, hA, hB]
    · have hk : 0 < k j := by
        apply Real.sqrt_pos.mpr
        by_cases h₀ : j 0 = 0
        · have h₁ : j 1 ≠ 0 := fun hz => hAxis (Or.inl ⟨h₀, hz⟩)
          have hy : y j ≠ 0 := mul_ne_zero hs₂.ne' (Int.cast_ne_zero.mpr h₁)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
        · have hx : x j ≠ 0 := mul_ne_zero hs₁.ne' (Int.cast_ne_zero.mpr h₀)
          exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
      have heq : k j ^ 2 + ((j 2).natAbs : ℝ) ^ 2 * Real.pi ^ 2 =
          k j ^ 2 + z j ^ 2 := by
        have hz : ((j 2).natAbs : ℝ) = |(j 2 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hz, sq_abs]
        dsimp only [z, rayleighSpatialWavenumbers]
        ring
      have hq : k j ^ 2 + (((j 2).natAbs : ℝ) * Real.pi) ^ 2 = k j ^ 2 + z j ^ 2 := by
        rw [mul_pow, heq]
      obtain ⟨Ar, Tr, hr₀, htr₀, hR, hEr⟩ :=
        normalized_real_mode_ivp (k j) Pr Ra (v0 j).re (t0 j).re hk (j 2).natAbs
      obtain ⟨Ai, Ti, hi₀, hti₀, hI, hEi⟩ :=
        normalized_real_mode_ivp (k j) Pr Ra (v0 j).im (t0 j).im hk (j 2).natAbs
      dsimp only at hR hI hEr hEi
      rw [hq] at hR hI hEr hEi
      let A := fun t => (Ar t : ℂ) + (Ai t : ℂ) * Complex.I
      let T := fun t => (Tr t : ℂ) + (Ti t : ℂ) * Complex.I
      have hD (t : ℝ) :
          let Q := k j ^ 2 + z j ^ 2
          let s := k j / Real.sqrt Q
          HasDerivAt A (((-(Pr * Q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * T t) t ∧
          HasDerivAt T ((s : ℂ) * A t - (Q : ℂ) * T t) t := by
        dsimp only
        have combine {R I : ℝ → ℝ} {ρ ι : ℝ} (hρ : HasDerivAt R ρ t) (hι : HasDerivAt I ι t) :
            HasDerivAt (fun t => (R t : ℂ) + (I t : ℂ) * Complex.I)
              ((ρ : ℂ) + (ι : ℂ) * Complex.I) t :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hρ).add
            ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hι).mul_const Complex.I)
        exact ⟨(combine (hR t).1 (hI t).1).congr_deriv (by dsimp [A, T]; push_cast; ring),
          (combine (hR t).2 (hI t).2).congr_deriv (by dsimp [A, T]; push_cast; ring)⟩
      refine ⟨A, T, by simp [A, hr₀, hi₀, Complex.re_add_im],
        by simp [T, htr₀, hti₀, Complex.re_add_im], fun h _ => (hAxis h).elim,
        continuous_iff_continuousAt.mpr (fun t => (hD t).1.continuousAt),
        continuous_iff_continuousAt.mpr (fun t => (hD t).2.continuousAt),
        fun _ _ t => hD t, ?_⟩
      intro t ht
      change ‖A t‖ ^ 2 + ‖T t‖ ^ 2 ≤ E j *
        Real.exp ((c - 2 * min Pr 1 * (x j ^ 2 + y j ^ 2 + z j ^ 2)) * t)
      rw [← hkSq]
      simp only [A, T, E, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one, sub_zero]
      nlinarith only [hEr t ht, hEi t ht]
  choose A T hA₀ hT₀ hAxis hAC hTC hODE hEnergy using hOne
  have hG (t : ℝ≥0) (j : Fin 3 → ℤ) :
      ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤ E j * Real.exp (c * t) := by
    have hm : 0 ≤ min Pr 1 := le_min hPr.le zero_le_one
    have h₀ : 0 ≤ 2 * min Pr 1 * q j := by positivity
    exact (hEnergy j t t.2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_self _ h₀) t.2)) (hEpos j))
  obtain ⟨AF, hAF, hAFrepr, _⟩ := hilbert_fourier_flow basis (fun t j => A j t)
    (fun j => (hAC j).comp continuous_subtypeVal) E hE hEpos c (abs_nonneg _)
    (fun t j => (le_add_of_nonneg_right (sq_nonneg (‖T j t‖))).trans (hG t j))
  obtain ⟨θ, hθ, hθrepr, _⟩ := hilbert_fourier_flow basis (fun t j => T j t)
    (fun j => (hTC j).comp continuous_subtypeVal) E hE hEpos c (abs_nonneg _)
    (fun t j => (le_add_of_nonneg_left (sq_nonneg (‖A j t‖))).trans (hG t j))
  let B := fun (t : ℝ≥0) j => (Real.exp (-(Pr * q j) * t) : ℂ) * b0 j
  have hB (j : Fin 3 → ℤ) : Continuous (fun t : ℝ≥0 => B t j) := by
    dsimp only [B]
    fun_prop
  have hB₀ (t : ℝ≥0) (j : Fin 3 → ℤ) : ‖B t j‖ ^ 2 ≤ ‖b0 j‖ ^ 2 * Real.exp (0 * t) := by
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hPr.le (hEq j))) t.2)
    dsimp only [B]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero, mul_one]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) he) 2
  have hBsum : Summable (fun j => ‖b0 j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp b0).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  obtain ⟨BF, hBF, hBFrepr, _⟩ := hilbert_fourier_flow basis B hB _
    hBsum (fun _ => sq_nonneg _) 0 le_rfl hB₀
  have hL (j : Fin 3 → ℤ) :
      |(l j).1| ≤ 1 ∧ |(l j).2.1| ≤ 1 ∧ |(l j).2.2| ≤ 1 ∧
      |(r j).1| ≤ 1 ∧ |(r j).2.1| ≤ 1 ∧
      x j * (l j).1 + y j * (l j).2.1 + z j * (l j).2.2 = 0 ∧
      x j * (r j).1 + y j * (r j).2.1 = 0 := by
    by_cases h : 0 < x j ^ 2 + y j ^ 2
    · obtain ⟨hdl, hdr, hll, hrr, _, _, _, _⟩ :=
        rayleigh_benard_solenoidal_polarizations (x j) (y j) (z j) h
      change x j * (l j).1 + y j * (l j).2.1 + z j * (l j).2.2 = 0 at hdl
      change x j * (r j).1 + y j * (r j).2.1 + z j * 0 = 0 at hdr
      change (l j).1 ^ 2 + (l j).2.1 ^ 2 + (l j).2.2 ^ 2 = 1 at hll
      change (r j).1 ^ 2 + (r j).2.1 ^ 2 + (0 : ℝ) ^ 2 = 1 at hrr
      refine ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (l j).2.1, sq_nonneg (l j).2.2]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (l j).1, sq_nonneg (l j).2.2]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (l j).1, sq_nonneg (l j).2.1]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (r j).2.1]) zero_le_one,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (r j).1]) zero_le_one, hdl, ?_⟩
      simpa only [mul_zero, add_zero] using hdr
    · have hx : x j = 0 := by
        have hs : x j ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y j)]
        exact eq_zero_of_pow_eq_zero (le_antisymm hs (sq_nonneg _))
      have hy : y j = 0 := by
        have hs : y j ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x j)]
        exact eq_zero_of_pow_eq_zero (le_antisymm hs (sq_nonneg _))
      simp [l, r, rayleighLongitudinalPolarization, rayleighTransversePolarization, hx, hy]
  let mulField (d : (Fin 3 → ℤ) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ j, ‖d j‖ ≤ D) :=
    fun f : SpatialLayer => basis.repr.symm (rayleighFourierMultiplier d D hD hd (basis.repr f))
  have hMulCont (d : (Fin 3 → ℤ) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ j, ‖d j‖ ≤ D) :
      Continuous (mulField d D hD hd) :=
    basis.repr.symm.continuous.comp ((rayleighFourierMultiplier d D hD hd).continuous.comp basis.repr.continuous)
  have hMulRepr (d : (Fin 3 → ℤ) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ j, ‖d j‖ ≤ D)
      (f : SpatialLayer) (j : Fin 3 → ℤ) :
      basis.repr (mulField d D hD hd f) j = d j * basis.repr f j := by
    simp only [mulField, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hL₁ (j : Fin 3 → ℤ) : ‖((l j).1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hL j).1
  have hL₂ (j : Fin 3 → ℤ) : ‖((l j).2.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hL j).2.1
  have hL₃ (j : Fin 3 → ℤ) : ‖((l j).2.2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hL j).2.2.1
  have hR₁ (j : Fin 3 → ℤ) : ‖((r j).1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hL j).2.2.2.1
  have hR₂ (j : Fin 3 → ℤ) : ‖((r j).2.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hL j).2.2.2.2.1
  let u₁ := mulField (fun j => ((l j).1 : ℂ)) 1 zero_le_one hL₁
  let u₂ := mulField (fun j => ((l j).2.1 : ℂ)) 1 zero_le_one hL₂
  let u₃ := mulField (fun j => ((l j).2.2 : ℂ)) 1 zero_le_one hL₃
  let v₁ := mulField (fun j => ((r j).1 : ℂ)) 1 zero_le_one hR₁
  let v₂ := mulField (fun j => ((r j).2.1 : ℂ)) 1 zero_le_one hR₂
  let cp := fun j => (((-(Pr * Ra * z j / q j) : ℝ) : ℂ) * Complex.I)
  have hcp (j : Fin 3 → ℤ) : ‖cp j‖ ≤ |Pr * Ra| / Real.pi := by
    let i : Fin 2 → ℤ := ![1, j 2]
    have h := rayleighLayerPressureMultiplier_bound (k j) Pr Ra i
    have hi₀ : i 0 = 1 := rfl
    have hi₁ : i 1 = j 2 := rfl
    simpa only [rayleighLayerPressureMultiplier, rayleighLayerHorizontal, rayleighLayerVertical,
      hi₀, hi₁, Int.cast_one, mul_one, hkSq, cp, q, z, rayleighSpatialWavenumbers] using h
  let P := mulField cp (|Pr * Ra| / Real.pi) (by positivity) hcp
  let u := fun t => u₁ (AF t) + v₁ (BF t)
  let v := fun t => u₂ (AF t) + v₂ (BF t)
  let w := fun t => u₃ (AF t)
  let p := fun t => P (θ t)
  have hu : Continuous u := ((hMulCont _ 1 zero_le_one hL₁).comp hAF).add
    ((hMulCont _ 1 zero_le_one hR₁).comp hBF)
  have hv : Continuous v := ((hMulCont _ 1 zero_le_one hL₂).comp hAF).add
    ((hMulCont _ 1 zero_le_one hR₂).comp hBF)
  have hw : Continuous w := (hMulCont _ 1 zero_le_one hL₃).comp hAF
  have hp : Continuous p := (hMulCont cp _ (by positivity) hcp).comp hθ
  have hθ₀ : θ 0 = θ₀ := by
    apply basis.repr.injective
    ext j
    rw [hθrepr]
    exact hT₀ j
  refine ⟨A, T, u, v, w, θ, p, fun j => ⟨hA₀ j, hT₀ j⟩, hAxis, hODE, hEnergy,
    hu, hv, hw, hθ, hp, hθ₀, ?_⟩
  intro t j
  have huR : basis.repr (u t) j = ((l j).1 : ℂ) * A j t + ((r j).1 : ℂ) * B t j := by
    simp only [u, map_add, lp.coeFn_add, Pi.add_apply, u₁, v₁, hMulRepr, hAFrepr, hBFrepr]
  have hvR : basis.repr (v t) j = ((l j).2.1 : ℂ) * A j t + ((r j).2.1 : ℂ) * B t j := by
    simp only [v, map_add, lp.coeFn_add, Pi.add_apply, u₂, v₂, hMulRepr, hAFrepr, hBFrepr]
  have hwR : basis.repr (w t) j = ((l j).2.2 : ℂ) * A j t := by
    simp only [w, u₃, hMulRepr, hAFrepr]
  have hpR : basis.repr (p t) j = cp j * T j t := by simp only [p, P, hMulRepr, hθrepr]
  refine ⟨huR, hvR, hwR, hθrepr t j, hpR, ?_, ?_⟩
  · intro h₀ h₁
    change B t j = 0
    have h := hTransverse j h₀ h₁
    change b0 j = 0 at h
    simp [B, h]
  · change (x j : ℂ) * basis.repr (u t) j + (y j : ℂ) * basis.repr (v t) j +
      (z j : ℂ) * basis.repr (w t) j = 0
    rw [huR, hvR, hwR]
    have hdl : (x j : ℂ) * ((l j).1 : ℂ) + (y j : ℂ) * ((l j).2.1 : ℂ) +
        (z j : ℂ) * ((l j).2.2 : ℂ) = 0 := by exact_mod_cast (hL j).2.2.2.2.2.1
    have hdr : (x j : ℂ) * ((r j).1 : ℂ) + (y j : ℂ) * ((r j).2.1 : ℂ) = 0 := by
      exact_mod_cast (hL j).2.2.2.2.2.2
    linear_combination A j t * hdl + B t j * hdr

end Coelestis.ContinuumMechanics
