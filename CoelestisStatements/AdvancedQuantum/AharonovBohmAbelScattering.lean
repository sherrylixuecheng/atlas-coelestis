import Mathlib

/-!
# QA-11 · Abel resummation of Aharonov–Bohm partial waves

Use the partial-wave prescription in which the scattering character for
angular momentum m is exp(iπ(|m|−|m−α|)). On the principal flux interval
the orders split into the nonpositive and positive ladders. Abel damping
makes each ladder geometric. Away from the forward point z = 1, their sum
has a finite limit with squared modulus 4 sin²(πα)/|1−z|². Flux is taken
modulo integers in the chosen angular momentum gauge.
The radial scattering construction supplying the partial-wave prescription
and the forward distribution are outside this result.
-/

set_option autoImplicit false
open Complex Filter
open scoped Topology
namespace Coelestis.AdvancedQuantum

/-- Scattering phase prescribed by the flux-shifted cylindrical order. -/
noncomputable def abPlanarCharacter (α : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (((Real.pi * (|(m : ℝ)| - |(m : ℝ) - α|) : ℝ) : ℂ) * I)

/-- Two integer ladders with damping by powers of the radius r. -/
noncomputable def abAbelPartialWaves (α r : ℝ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, (abPlanarCharacter α (-(n : ℤ)) - 1) * ((r : ℂ) * z⁻¹) ^ n) +
  (∑' n : ℕ, (abPlanarCharacter α (n + 1 : ℤ) - 1) * ((r : ℂ) * z) ^ (n + 1))

/-- The principal-flux amplitude away from the forward direction. -/
noncomputable def abAbelAmplitude (α : ℝ) (z : ℂ) : ℂ :=
  2 * I * (Real.sin (Real.pi * Int.fract α) : ℂ) * z / (1 - z)

/-- The regulated signature of both partial-wave ladders has an exact sum. -/
theorem ab_abel_partial_waves_sum {α r : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    abAbelPartialWaves α r z =
      (Complex.exp (-(↑(Real.pi * α) : ℂ) * I) - 1) * (1 - (r : ℂ) * z⁻¹)⁻¹ +
      (Complex.exp ((↑(Real.pi * α) : ℂ) * I) - 1) *
        ((r : ℂ) * z) * (1 - (r : ℂ) * z)⁻¹ := by
  have hm (n : ℕ) : abPlanarCharacter α (-(n : ℤ)) =
      Complex.exp (-(↑(Real.pi * α) : ℂ) * I) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    unfold abPlanarCharacter
    push_cast
    rw [abs_of_nonpos (show -(n : ℝ) ≤ 0 by linarith),
      abs_of_nonpos (show -(n : ℝ) - α ≤ 0 by linarith)]
    congr 1
    push_cast
    ring
  have hp (n : ℕ) : abPlanarCharacter α (n + 1 : ℤ) =
      Complex.exp ((↑(Real.pi * α) : ℂ) * I) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    unfold abPlanarCharacter
    push_cast
    rw [abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by linarith),
      abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 - α by linarith)]
    congr 1
    push_cast
    ring
  have hzm : ‖(r : ℂ) * z⁻¹‖ < 1 := by
    rwa [norm_mul, norm_inv, hz, inv_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have hzp : ‖(r : ℂ) * z‖ < 1 := by
    rwa [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  unfold abAbelPartialWaves
  simp_rw [hm, hp, pow_succ', ← mul_assoc]
  rw [tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hzm, tsum_geometric_of_norm_lt_one hzp]

/-- The normalized away-forward scattering amplitude is the Abel limit. -/
theorem ab_abel_scattering_limit (α : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (hz₁ : z ≠ 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n < 1)
    (hlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => abAbelPartialWaves (Int.fract α) (r n) z) atTop
      (𝓝 (abAbelAmplitude α z)) := by
  let a := Int.fract α
  let cMinus := Complex.exp (-(↑(Real.pi * a) : ℂ) * I) - 1
  let cPlus := Complex.exp ((↑(Real.pi * a) : ℂ) * I) - 1
  let f (u : ℝ) : ℂ := cMinus * (1 - (u : ℂ) * z⁻¹)⁻¹ +
    cPlus * ((u : ℂ) * z) * (1 - (u : ℂ) * z)⁻¹
  have hnz : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  have hden' : 1 - z⁻¹ ≠ 0 := by
    intro h
    have he := (sub_eq_zero.mp h).symm
    have h' := congrArg (fun v : ℂ => v * z) he
    simp [hnz] at h'
    exact hz₁ h'.symm
  have hf : ContinuousAt f (1 : ℝ) := by
    have h₁ : 1 - ((1 : ℝ) : ℂ) * z⁻¹ ≠ 0 := by simpa using hden'
    have h₂ : 1 - ((1 : ℝ) : ℂ) * z ≠ 0 := by simpa using hden
    dsimp [f]
    fun_prop
  have hEq (n : ℕ) : abAbelPartialWaves a (r n) z = f (r n) :=
    ab_abel_partial_waves_sum (Int.fract_nonneg α) (Int.fract_lt_one α).le (hr n) (hr₁ n) hz
  have hPhase : cPlus - cMinus = 2 * I * (Real.sin (Real.pi * a) : ℂ) := by
    dsimp [cMinus, cPlus]
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hValue : f 1 = abAbelAmplitude α z := by
    change f 1 = (2 * I * (Real.sin (Real.pi * a) : ℂ)) * z / (1 - z)
    rw [← hPhase]
    dsimp [f]
    simp only [Complex.ofReal_one, one_mul]
    have hinv : (1 - z⁻¹)⁻¹ = -z / (1 - z) := by
      field_simp [hden', hden, hnz]
      <;> ring
    rw [hinv]
    simp only [div_eq_mul_inv]
    ring
  simpa only [Function.comp_def, ← hEq, hValue] using hf.tendsto.comp hlim

/-- The normalized differential cross section has the characteristic
Aharonov–Bohm dependence away from the forward point. -/
theorem ab_abel_amplitude_modulus (α : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖abAbelAmplitude α z‖ ^ 2 =
      4 * Real.sin (Real.pi * Int.fract α) ^ 2 / ‖1 - z‖ ^ 2 := by
  simp only [abAbelAmplitude, norm_div, norm_mul, Complex.norm_I, RCLike.norm_two, mul_one,
    Complex.norm_real, Real.norm_eq_abs, hz, div_pow, mul_pow, sq_abs]
  norm_num

/-- Integer flux shifts preserve the normalized scattering amplitude in the
principal gauge. -/
theorem ab_abel_amplitude_integer_shift (α : ℝ) (k : ℤ) (z : ℂ) :
    abAbelAmplitude (α + k) z = abAbelAmplitude α z := by
  simp only [abAbelAmplitude, Int.fract_add_intCast]

end Coelestis.AdvancedQuantum
