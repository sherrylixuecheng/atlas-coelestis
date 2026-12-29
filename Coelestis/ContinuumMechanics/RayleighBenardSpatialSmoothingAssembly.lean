import Coelestis.ContinuumMechanics.RayleighBenardThreeDimensionalTorus
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# FL-20 · Positive-time Fourier regularity on the periodic layer

The Gaussian multiplier of the active evolution gives absolutely summable
polynomially weighted Fourier coefficients on positive-time strips. Absolute
summability gives the continuous representative of an existing L² field.
Weighted coefficient bounds justify two spatial derivatives along each
physical coordinate and time differentiation of the Fourier series.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Gaussian diffusion controls every polynomial frequency weight on the integer line. -/
theorem rayleigh_integer_gaussian_weight (c : ℝ) (hc : 0 < c) (p : ℕ) :
    Summable (fun n : ℤ => (n.natAbs : ℝ) ^ p * Real.exp (-c * (n.natAbs : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine (Real.summable_pow_mul_exp_neg_nat_mul p hc).of_nonneg_of_le
      (fun n => by positivity) ?_
    intro n
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hnSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => norm_num
      | succ n =>
          have h : 1 ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (n.succ : ℝ) by positivity)]
    exact mul_le_mul_of_nonpos_left hnSq (neg_nonpos.mpr hc.le)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [Int.natAbs_natCast] using hn, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hn⟩

set_option maxHeartbeats 650000 in
/-- Every coordinatewise derivative weight has a summable Gaussian majorant on
the Fourier lattice of a three-dimensional product torus. -/
theorem rayleigh_product_gaussian_weight (c₁ c₂ c₃ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (p₁ p₂ p₃ : ℕ) :
    Summable (fun j : ℤ × ℤ × ℤ =>
      (j.1.natAbs : ℝ) ^ p₁ * (j.2.1.natAbs : ℝ) ^ p₂ * (j.2.2.natAbs : ℝ) ^ p₃ *
        Real.exp (-c₁ * (j.1.natAbs : ℝ) ^ 2 - c₂ * (j.2.1.natAbs : ℝ) ^ 2 -
          c₃ * (j.2.2.natAbs : ℝ) ^ 2)) := by
  let M := fun (c : ℝ) (p : ℕ) (j : ℤ) =>
    (j.natAbs : ℝ) ^ p * Real.exp (-c * (j.natAbs : ℝ) ^ 2)
  have h₁ : Summable (M c₁ p₁) := rayleigh_integer_gaussian_weight c₁ hc₁ p₁
  have h₂ : Summable (M c₂ p₂) := rayleigh_integer_gaussian_weight c₂ hc₂ p₂
  have h₃ : Summable (M c₃ p₃) := rayleigh_integer_gaussian_weight c₃ hc₃ p₃
  have hnon (c : ℝ) (p : ℕ) (j : ℤ) : 0 ≤ M c p j := by dsimp [M]; positivity
  have h₂₃ : Summable (fun j : ℤ × ℤ => M c₂ p₂ j.1 * M c₃ p₃ j.2) :=
    h₂.mul_of_nonneg h₃ (hnon _ _) (hnon _ _)
  have h : Summable (fun j : ℤ × ℤ × ℤ => M c₁ p₁ j.1 * (M c₂ p₂ j.2.1 * M c₃ p₃ j.2.2)) :=
    h₁.mul_of_nonneg h₂₃ (hnon _ _) (fun j => mul_nonneg (hnon _ _ _) (hnon _ _ _))
  exact h.congr fun j => by
    simp only [M, sub_eq_add_neg, ← neg_mul, Real.exp_add]
    ring

/-- Along a physical coordinate line, differentiation of an absolutely
summable weighted Fourier series multiplies its coefficients by (iomega). -/
theorem rayleigh_fourier_line_deriv {ι : Type*} (ω : ι → ℝ) (c : ι → ℂ)
    (h₀ : Summable fun j => ‖c j‖)
    (h₁ : Summable fun j => |ω j| * ‖c j‖) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' j, c j * Complex.exp ((ω j * s : ℝ) * Complex.I))
      (∑' j, ((ω j : ℂ) * Complex.I) * (c j * Complex.exp ((ω j * r : ℝ) * Complex.I))) r := by
  have he (j : ι) (s : ℝ) :
      HasDerivAt (fun u : ℝ => Complex.exp ((ω j * u : ℝ) * Complex.I))
        (Complex.exp ((ω j * s : ℝ) * Complex.I) * ((ω j : ℂ) * Complex.I)) s := by
    have h := (hasDerivAt_id s).const_mul (ω j)
    have hm := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h).mul_const Complex.I
    simpa using hm.cexp
  have hNorm (j : ι) (s : ℝ) : ‖Complex.exp ((ω j * s : ℝ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  apply hasDerivAt_tsum h₁ ?_ ?_ (y₀ := r) ?_ r
  · intro j s
    refine ((he j s).const_mul (c j)).congr_deriv ?_
    ring
  · intro j s
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, hNorm,
      Real.norm_eq_abs, mul_one, mul_one]
  · exact .of_norm_bounded h₀ (fun j => by simpa only [norm_mul, hNorm, mul_one] using le_rfl (a := ‖c j‖))

/-- The Laplace Fourier symbol follows from a second differentiation
of the corresponding coordinate Fourier series. -/
theorem rayleigh_fourier_line_second_deriv {ι : Type*} (ω : ι → ℝ) (c : ι → ℂ)
    (h₀ : Summable fun j => ‖c j‖)
    (h₁ : Summable fun j => |ω j| * ‖c j‖)
    (h₂ : Summable fun j => |ω j| ^ 2 * ‖c j‖) (r : ℝ) :
    HasDerivAt
      (deriv fun s : ℝ => ∑' j, c j * Complex.exp ((ω j * s : ℝ) * Complex.I))
      (∑' j, (-(ω j : ℂ) ^ 2) * (c j * Complex.exp ((ω j * r : ℝ) * Complex.I))) r := by
  let d := fun j => ((ω j : ℂ) * Complex.I) * c j
  have hNorm (j : ι) : ‖d j‖ = |ω j| * ‖c j‖ := by
    simp [d, Real.norm_eq_abs]
  have hd₀ : Summable fun j => ‖d j‖ := h₁.congr (fun j => (hNorm j).symm)
  have hd₁ : Summable fun j => |ω j| * ‖d j‖ := h₂.congr (fun j => by rw [hNorm]; ring)
  have h := rayleigh_fourier_line_deriv ω d hd₀ hd₁ r
  have hFun :
      (deriv fun s : ℝ => ∑' j, c j * Complex.exp ((ω j * s : ℝ) * Complex.I)) =
        (fun s : ℝ => ∑' j, d j * Complex.exp ((ω j * s : ℝ) * Complex.I)) := by
    funext s
    rw [(rayleigh_fourier_line_deriv ω c h₀ h₁ s).deriv]
    apply tsum_congr
    intro j
    simp only [d, mul_assoc]
  rw [hFun]
  refine h.congr_deriv ?_
  apply tsum_congr
  intro j
  dsimp [d]
  calc
    _ = (((ω j : ℂ) ^ 2) * (Complex.I * Complex.I)) *
        (c j * Complex.exp ((ω j * r : ℝ) * Complex.I)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

open MeasureTheory UnitAddTorus
open scoped ENNReal lp

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Absolute summability of the Fourier coefficients yields the continuous
representative of the already synthesized L² field. -/
theorem rayleigh_spatial_fourier_continuous_representative (f : SpatialLayer)
    (h : Summable fun j : Fin 3 → ℤ => ‖mFourierBasis.repr f j‖) :
    ∃ F : C(UnitAddTorus (Fin 3), ℂ),
      F.toLp 2 (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))) ℂ = f ∧
      ∀ x, F x = ∑' j : Fin 3 → ℤ, mFourierBasis.repr f j * mFourier j x := by
  let g := fun j : Fin 3 → ℤ => mFourierBasis.repr f j • mFourier j
  have hs : Summable g := .of_norm (by simpa [g, norm_smul, mFourier_norm] using h)
  refine ⟨∑' j, g j, ?_, ?_⟩
  · let L := ContinuousMap.toLp (α := UnitAddTorus (Fin 3)) (E := ℂ) 2
        (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))) ℂ
    have hLp := L.hasSum hs.hasSum
    have hTerm (j : Fin 3 → ℤ) : L (g j) = mFourierCoeff f j • mFourierLp 2 j := by
      dsimp only [g]
      rw [map_smul, mFourierBasis_repr]
      rfl
    exact (hLp.congr_fun (fun j => (hTerm j).symm)).unique (hasSum_mFourier_series_L2 f)
  · intro x
    have hAt := (ContinuousMap.evalCLM ℂ x).hasSum hs.hasSum
    simpa only [g, map_smul, ContinuousMap.evalCLM_apply, smul_eq_mul] using hAt.tsum_eq.symm

set_option maxHeartbeats 650000 in
/-- The wavenumber Gaussian dominates any monomial weight on the actual
three-coordinate Fourier lattice. -/
theorem rayleigh_spatial_gaussian_weight (step₁ step₂ rate : ℝ)
    (h₁ : 0 < step₁) (h₂ : 0 < step₂) (hRate : 0 < rate) (p₁ p₂ p₃ : ℕ) :
    Summable (fun j : Fin 3 → ℤ =>
      ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ *
        Real.exp (-rate *
          ((step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2))) := by
  let e : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ :=
    { toFun := fun j => (j 0, j 1, j 2)
      invFun := fun z => ![z.1, z.2.1, z.2.2]
      left_inv := fun j => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have h := rayleigh_product_gaussian_weight
    (rate * step₁ ^ 2) (rate * step₂ ^ 2) (rate * Real.pi ^ 2)
    (mul_pos hRate (sq_pos_of_pos h₁)) (mul_pos hRate (sq_pos_of_pos h₂))
    (mul_pos hRate (sq_pos_of_pos Real.pi_pos)) p₁ p₂ p₃
  apply (e.summable_iff.mpr h).congr
  intro j
  change _ * Real.exp _ = _ * Real.exp _
  congr 2
  have hAbs (i : Fin 3) : ((j i).natAbs : ℝ) ^ 2 = (j i : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  change -(rate * step₁ ^ 2) * ((j 0).natAbs : ℝ) ^ 2 -
      rate * step₂ ^ 2 * ((j 1).natAbs : ℝ) ^ 2 - rate * Real.pi ^ 2 * ((j 2).natAbs : ℝ) ^ 2 = _
  rw [hAbs 0, hAbs 1, hAbs 2]
  ring

/-- A squared modal diffusion estimate implies a uniform Gaussian bound on
the amplitudes throughout any closed strictly positive time strip. -/
theorem rayleigh_strip_amplitude_majorant (c d M τ H t q : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (ht₁ : τ ≤ t) (ht₂ : t ≤ H) (a b : ℂ)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ M ^ 2 * Real.exp ((c - 2 * d * q) * t)) :
    ‖a‖ ≤ M * Real.exp (c * H / 2) * Real.exp (-(d * τ) * q) ∧
    ‖b‖ ≤ M * Real.exp (c * H / 2) * Real.exp (-(d * τ) * q) := by
  let R := M * Real.exp (c * H / 2) * Real.exp (-(d * τ) * q)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hR2 : R ^ 2 = M ^ 2 * Real.exp (c * H - 2 * d * q * τ) := by
    dsimp only [R]
    rw [mul_assoc, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hh : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ R ^ 2 := by
    rw [hR2]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
    have hC := mul_le_mul_of_nonneg_left ht₂ hc
    have hD := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 2 * d * q by positivity)
    rw [sub_mul]
    exact sub_le_sub hC hD
  constructor
  · simpa only [abs_of_nonneg (norm_nonneg a)] using
      abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg ‖b‖)).trans hh) hR
  · simpa only [abs_of_nonneg (norm_nonneg b)] using
      abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg ‖a‖)).trans hh) hR

/-- An actual Gaussian coefficient bound supplies absolute Fourier
summability with any coordinatewise polynomial weight. -/
theorem rayleigh_spatial_weighted_coefficients (step₁ step₂ rate M : ℝ)
    (h₁ : 0 < step₁) (h₂ : 0 < step₂) (hRate : 0 < rate)
    (G : (Fin 3 → ℤ) → ℂ)
    (hCoeff : ∀ j : Fin 3 → ℤ,
      ‖G j‖ ≤ M * Real.exp (-rate *
        ((step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2)))
    (p₁ p₂ p₃ : ℕ) :
    Summable (fun j : Fin 3 → ℤ =>
      ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ * ‖G j‖) := by
  have hs := (rayleigh_spatial_gaussian_weight step₁ step₂ rate h₁ h₂ hRate p₁ p₂ p₃).mul_left M
  refine hs.of_nonneg_of_le (fun _ => by positivity) ?_
  intro j
  have h := mul_le_mul_of_nonneg_left (hCoeff j)
    (show 0 ≤ ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ *
      ((j 2).natAbs : ℝ) ^ p₃ by positivity)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

/-- The three physical coordinate scales correspond to unit-circle shifts
by dᵢ r / (2π) for a displacement r. The vertical scale is π
and the resulting physical vertical period is two. -/
noncomputable def rayleighSpatialShift (step₁ step₂ : ℝ) (x : UnitAddTorus (Fin 3))
    (i : Fin 3) (r : ℝ) : UnitAddTorus (Fin 3) :=
  x + Pi.single i (((![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * r / (2 * Real.pi) : ℝ) :
    UnitAddCircle)

/-- A physical coordinate shift multiplies a Fourier character by
the expected angular-wavenumber phase. -/
theorem rayleigh_mFourier_spatial_shift (step₁ step₂ : ℝ) (j : Fin 3 → ℤ)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3) (r : ℝ) :
    mFourier j (rayleighSpatialShift step₁ step₂ x i r) =
      mFourier j x * Complex.exp ((((![step₁, step₂, Real.pi] : Fin 3 → ℝ) i *
        (j i : ℝ)) * r : ℝ) * Complex.I) := by
  let d := (![step₁, step₂, Real.pi] : Fin 3 → ℝ) i
  let v : UnitAddTorus (Fin 3) := Pi.single i ((d * r / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have hAdd (a b : UnitAddTorus (Fin 3)) :
      mFourier j (a + b) = mFourier j a * mFourier j b := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply, zsmul_add,
      AddCircle.toCircle_add, Circle.coe_mul]
    rw [Finset.prod_mul_distrib]
  change mFourier j (x + v) = mFourier j x *
    Complex.exp (((d * (j i : ℝ)) * r : ℝ) * Complex.I)
  rw [hAdd]
  congr 1
  change (∏ k : Fin 3, AddCircle.fourier (j k) (v k)) = _
  rw [Finset.prod_eq_single i]
  · have hvi : v i = ((d * r / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
      Pi.single_eq_same _ _
    rw [hvi, AddCircle.fourier_coe_apply]
    apply congrArg Complex.exp
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hp]
  · intro k _ hk
    rw [show v k = 0 from Pi.single_eq_of_ne hk _]
    exact AddCircle.fourier_eval_zero _
  · simp

set_option maxHeartbeats 1000000 in
/-- The continuous Fourier reconstruction has two derivatives along
each physical line when the corresponding weighted coefficients are
absolutely summable. The Laplacian uses the second derivative on each line. -/
theorem rayleigh_spatial_fourier_line_derivatives (step₁ step₂ : ℝ)
    (f : UnitAddTorus (Fin 3) → ℂ) (G : (Fin 3 → ℤ) → ℂ)
    (hf : ∀ x, f x = ∑' j : Fin 3 → ℤ, G j * mFourier j x)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3)
    (h₀ : Summable fun j => ‖G j‖)
    (h₁ : Summable fun j : Fin 3 → ℤ =>
      |(![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)| * ‖G j‖)
    (h₂ : Summable fun j : Fin 3 → ℤ =>
      |(![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)| ^ 2 * ‖G j‖) :
    let ω := fun j : Fin 3 → ℤ => (![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)
    let g := fun r => f (rayleighSpatialShift step₁ step₂ x i r)
    HasDerivAt g (∑' j : Fin 3 → ℤ, ((ω j : ℂ) * Complex.I) * (G j * mFourier j x)) 0 ∧
    HasDerivAt (deriv g) (∑' j : Fin 3 → ℤ, (-(ω j : ℂ) ^ 2) * (G j * mFourier j x)) 0 := by
  let ω := fun j : Fin 3 → ℤ => (![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)
  let c := fun j : Fin 3 → ℤ => G j * mFourier j x
  have hNorm (j : Fin 3 → ℤ) : ‖c j‖ = ‖G j‖ := by
    have hφ : ‖mFourier j x‖ = 1 := by
      change ‖∏ k : Fin 3, AddCircle.fourier (j k) (x k)‖ = 1
      simp only [norm_prod, AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]
    rw [show c j = G j * mFourier j x from rfl, norm_mul, hφ, mul_one]
  have hEq : (fun r => f (rayleighSpatialShift step₁ step₂ x i r)) =
      (fun r : ℝ => ∑' j : Fin 3 → ℤ, c j * Complex.exp ((ω j * r : ℝ) * Complex.I)) := by
    funext r
    rw [hf]
    exact tsum_congr (fun j => by rw [rayleigh_mFourier_spatial_shift]; dsimp only [c, ω]; ring)
  dsimp only
  rw [hEq]
  have hC₀ : Summable fun j => ‖c j‖ := h₀.congr (fun j => (hNorm j).symm)
  have hC₁ : Summable fun j => |ω j| * ‖c j‖ := h₁.congr (fun j => by rw [hNorm])
  have hC₂ : Summable fun j => |ω j| ^ 2 * ‖c j‖ := h₂.congr (fun j => by rw [hNorm])
  constructor
  · simpa only [c, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using
      rayleigh_fourier_line_deriv ω c hC₀ hC₁ 0
  · simpa only [c, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using
      rayleigh_fourier_line_second_deriv ω c hC₀ hC₁ hC₂ 0

set_option maxHeartbeats 1000000 in
/-- A uniform summable bound on the evaluated time derivatives justifies
termwise time differentiation of the Fourier reconstruction on an open strip. -/
theorem rayleigh_spatial_fourier_time_deriv (x : UnitAddTorus (Fin 3))
    (τ H t : ℝ) (ht : t ∈ Set.Ioo τ H) (G D : (Fin 3 → ℤ) → ℝ → ℂ)
    (M : (Fin 3 → ℤ) → ℝ) (hM : Summable M)
    (hG : Summable fun j => ‖G j t‖)
    (hD : ∀ j r, r ∈ Set.Ioo τ H → HasDerivAt (G j) (D j r) r ∧ ‖D j r‖ ≤ M j) :
    HasDerivAt (fun r => ∑' j : Fin 3 → ℤ, G j r * mFourier j x)
      (∑' j : Fin 3 → ℤ, D j t * mFourier j x) t := by
  have hNorm (j : Fin 3 → ℤ) : ‖mFourier j x‖ = 1 := by
    change ‖∏ k : Fin 3, AddCircle.fourier (j k) (x k)‖ = 1
    simp only [norm_prod, AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  let f := fun (j : Fin 3 → ℤ) (r : ℝ) => G j r * mFourier j x
  let d := fun (j : Fin 3 → ℤ) (r : ℝ) => D j r * mFourier j x
  have hF (j : Fin 3 → ℤ) (r : ℝ) (hr : r ∈ Set.Ioo τ H) :
      HasDerivAt (f j) (d j r) r :=
    ((hD j r hr).1).mul_const (mFourier j x)
  have hBound (j : Fin 3 → ℤ) (r : ℝ) (hr : r ∈ Set.Ioo τ H) : ‖d j r‖ ≤ M j := by
    simpa only [d, norm_mul, hNorm, mul_one] using (hD j r hr).2
  have hSum : Summable fun j => f j t := by
    apply Summable.of_norm_bounded hG
    intro j
    simp only [f, norm_mul, hNorm, mul_one, le_rfl]
  exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := d) (t := Set.Ioo τ H) (y₀ := t) (y := t)
    hM isOpen_Ioo isPreconnected_Ioo hF hBound ht hSum ht

set_option maxHeartbeats 900000 in
/-- Diffusive damping in the actual active ODE gives summability for every
spatial derivative weight on a strictly positive time strip. The initial
uniform coefficient bound follows from the Hilbert basis and arbitrary
square-integrable initial amplitudes. -/
theorem rayleigh_spatial_active_amplitude_summability (step₁ step₂ Pr Ra τ H : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (hτ : 0 < τ)
    (a₀ θ₀ : SpatialLayer) (A T : (Fin 3 → ℤ) → ℝ → ℂ)
    (hEnergy : ∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      let q := x ^ 2 + y ^ 2 + z ^ 2
      ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤
        (‖mFourierBasis.repr a₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
          Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) :
    ∀ (t : ℝ) (_ : τ ≤ t) (_ : t ≤ H) (p₁ p₂ p₃ : ℕ),
      Summable (fun j : Fin 3 → ℤ =>
        ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ * ‖A j t‖) ∧
      Summable (fun j : Fin 3 → ℤ =>
        ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ * ‖T j t‖) := by
  intro t ht₁ ht₂ p₁ p₂ p₃
  let d := min Pr 1
  let c := |Pr * Ra + 1|
  let b := mFourierBasis (d := Fin 3)
  let M := ‖b.repr a₀‖ + ‖b.repr θ₀‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hd : 0 < d := lt_min hPr zero_lt_one
  have hPair (j : Fin 3 → ℤ) :
      ‖A j t‖ ≤ M * Real.exp (c * H / 2) * Real.exp (-(d * τ) *
          ((step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2)) ∧
      ‖T j t‖ ≤ M * Real.exp (c * H / 2) * Real.exp (-(d * τ) *
          ((step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2)) := by
    let q := (step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    have hA : ‖b.repr a₀ j‖ ≤ ‖b.repr a₀‖ := lp.norm_apply_le_norm (by norm_num) _ _
    have hT : ‖b.repr θ₀ j‖ ≤ ‖b.repr θ₀‖ := lp.norm_apply_le_norm (by norm_num) _ _
    have he : ‖b.repr a₀ j‖ ^ 2 + ‖b.repr θ₀ j‖ ^ 2 ≤ M ^ 2 := by
      have hASq := pow_le_pow_left₀ (norm_nonneg (b.repr a₀ j)) hA 2
      have hTSq := pow_le_pow_left₀ (norm_nonneg (b.repr θ₀ j)) hT 2
      dsimp only [M]
      nlinarith only [hASq, hTSq, mul_nonneg (norm_nonneg (b.repr a₀)) (norm_nonneg (b.repr θ₀))]
    have hE : ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤ M ^ 2 * Real.exp ((c - 2 * d * q) * t) :=
      (hEnergy j t (hτ.le.trans ht₁)).trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    exact rayleigh_strip_amplitude_majorant c d M τ H t q (abs_nonneg _) hd.le hM hq ht₁ ht₂
      (A j t) (T j t) hE
  exact ⟨rayleigh_spatial_weighted_coefficients step₁ step₂ (d * τ)
      (M * Real.exp (c * H / 2)) hs₁ hs₂ (mul_pos hd hτ) (fun j => A j t)
      (fun j => (hPair j).1) p₁ p₂ p₃,
    rayleigh_spatial_weighted_coefficients step₁ step₂ (d * τ)
      (M * Real.exp (c * H / 2)) hs₁ hs₂ (mul_pos hd hτ) (fun j => T j t)
      (fun j => (hPair j).2) p₁ p₂ p₃⟩

end Coelestis.ContinuumMechanics
