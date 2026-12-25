import Coelestis.SolidElectronic.WannierContinuousSeedLocalization

/-! # BS-10 · Exponential localization for a dispersive two-orbital band

Witness (W): the rank-one Bloch projector on `ℂ²`
`P(k) = ½ [[1, e^{-ik}], [e^{ik}, 1]]` (the bonding band of a two-site chain with
momentum-dependent hybridization). It is entire, `2π`-periodic, idempotent, bounded by `1`
in the sup norm, and fixes the continuous unit-norm seed `u(k) = (1, e^{ik})`, built from the
Fourier character `e₁` on the unit circle. The projector and the seed are non-constant, so
`wannier_continuous_seed_exponential` is applied to a genuinely `k`-dependent band.

Known answers (K): `P(k) u(k) = u(k)` with `‖u(k)‖ = 1`; and the cell amplitude of the band
component `e^{-ik}` in cell `n = 1` is `wannierStripCoeff (e^{-i·}) 1 = 1`.
-/

open Coelestis.SolidElectronic Complex
open scoped Matrix

/-- The two-orbital projector, continued to complex momenta. -/
private noncomputable def bandP (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, exp (-(I * z)) / 2; exp (I * z) / 2, 1 / 2]

/-- The seed `(1, e^{ik})` on the unit circle. -/
private noncomputable def bandSeed : Fin 2 → C(UnitAddTorus Unit, ℂ) :=
  ![1, ⟨fun θ => fourier (T := 1) 1 (θ ()), (map_continuous _).comp (continuous_apply ())⟩]

private theorem bandSeed_apply (x : ℝ) :
    (fun i => bandSeed i (wannierAngularTorus (fun _ : Unit => x))) = ![1, exp (I * x)] := by
  funext i
  fin_cases i
  · simp [bandSeed]
  · simp only [bandSeed, wannierAngularTorus, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, ContinuousMap.coe_mk]
    erw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp

private theorem bandP_fix (x : ℝ) : bandP x *ᵥ ![1, exp (I * x)] = ![1, exp (I * x)] := by
  have hne := Complex.exp_ne_zero (I * x)
  funext i
  fin_cases i <;>
    simp [bandP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.exp_neg] <;>
    field_simp <;> ring

-- Known answer: the seed is fixed by the projector and has unit sup norm.
private theorem seed_norm (x : ℝ) : ‖(![1, exp (I * x)] : Fin 2 → ℂ)‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i
    · simp
    · simp
  · simpa using norm_le_pi_norm (![1, exp (I * x)] : Fin 2 → ℂ) 0

example (x : ℝ) : bandP x *ᵥ ![1, exp (I * x)] = ![1, exp (I * x)] ∧
    ‖(![1, exp (I * x)] : Fin 2 → ℂ)‖ = 1 :=
  ⟨bandP_fix x, seed_norm x⟩

-- Known answer: the band component `e^{-ik}` lives in cell `n = 1`.
example : wannierStripCoeff (fun z => exp (-(I * z))) 1 = 1 := by
  unfold wannierStripCoeff
  have h : ∀ x : ℝ, exp (-(I * (x : ℂ))) * exp (((1 : ℤ) : ℂ) * I * x) = 1 := by
    intro x
    rw [← Complex.exp_add]
    simp only [Int.cast_one, one_mul]
    ring_nf
    simp
  simp only [h, intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  push_cast
  exact div_self hpi

private theorem bandP_periodic : Function.Periodic bandP (2 * Real.pi : ℂ) := by
  intro z
  have h1 : exp (I * (z + 2 * Real.pi)) = exp (I * z) := by
    rw [mul_add, Complex.exp_add, show I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have h2 : exp (-(I * (z + 2 * Real.pi))) = exp (-(I * z)) := by
    rw [Complex.exp_neg, h1, ← Complex.exp_neg]
  simp only [bandP, h1, h2]

private theorem bandP_idem (x : ℝ) : bandP x * bandP x = bandP x := by
  have hne := Complex.exp_ne_zero (I * x)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bandP, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_neg] <;>
    field_simp <;> ring

private theorem bandP_bound (x : ℝ) (v : Fin 2 → ℂ) : ‖bandP x *ᵥ v‖ ≤ 1 * ‖v‖ := by
  have h0 := norm_le_pi_norm v 0
  have h1 := norm_le_pi_norm v 1
  have he : ‖exp (I * (x : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have he' : ‖exp (-(I * (x : ℂ)))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, he, inv_one]
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  fin_cases i
  · simp only [bandP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    calc ‖1 / 2 * v 0 + exp (-(I * x)) / 2 * v 1‖
        ≤ ‖1 / 2 * v 0‖ + ‖exp (-(I * x)) / 2 * v 1‖ := norm_add_le _ _
      _ = ‖v 0‖ / 2 + ‖v 1‖ / 2 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by simp
          rw [norm_mul, norm_mul, norm_div, norm_div, he', norm_one, h2]; ring
      _ ≤ ‖v‖ := by linarith
  · simp only [bandP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    calc ‖exp (I * x) / 2 * v 0 + 1 / 2 * v 1‖
        ≤ ‖exp (I * x) / 2 * v 0‖ + ‖1 / 2 * v 1‖ := norm_add_le _ _
      _ = ‖v 0‖ / 2 + ‖v 1‖ / 2 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by simp
          rw [norm_mul, norm_mul, norm_div, norm_div, he, norm_one, h2]; ring
      _ ≤ ‖v‖ := by linarith

-- Witness: the localization theorem for the dispersive two-orbital band.
example : ∃ g : ℂ → Fin 2 → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, bandP x *ᵥ g x = g x ∧ ∑ i, ‖g x i‖ ^ 2 = 1) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-d * |(n : ℝ)|) :=
  wannier_continuous_seed_exponential bandP bandSeed 1 1 one_pos one_pos
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [bandP] <;> fun_prop)
    bandP_periodic
    (fun i j z _ => by fin_cases i <;> fin_cases j <;> simp [bandP] <;> fun_prop)
    bandP_idem bandP_bound
    (fun x => by rw [bandSeed_apply]; exact seed_norm x)
    (fun x => by rw [bandSeed_apply]; exact bandP_fix x)
