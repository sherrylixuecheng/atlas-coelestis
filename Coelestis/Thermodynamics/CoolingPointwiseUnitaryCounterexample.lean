import Coelestis.Thermodynamics.CoolingCountableUnitary
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-!
# TH-50.1 · A unitary countable weight protocol with a nonunitary symbol at zero

The almost-everywhere symbol equivalence in TH-35 cannot be strengthened to all frequencies.
The example uses counting measure on integer displacements and finite Laurent polynomials for
all matrix entries. Iterated plane rotations give orthonormal columns for every frequency.
A geometric series gives row completeness away from the half-integers. At zero the matrix is
the unilateral shift, whose first row vanishes.
-/

set_option autoImplicit false
open Finset Filter MeasureTheory

namespace Coelestis.Thermodynamics

private def rotationEntry {R : Type*} [Ring R] (r s : R) : ℕ → ℕ → R
  | 0, 0 => s
  | 0, 1 => r
  | 0, _ + 2 => 0
  | x + 1, 0 => r * rotationEntry r s x 0
  | x + 1, 1 => -s * rotationEntry r s x 0
  | x + 1, y + 2 => rotationEntry r s x (y + 1)

private lemma rotationEntry_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (r s : R) (x y : ℕ) :
    f (rotationEntry r s x y) = rotationEntry (f r) (f s) x y := by
  induction x generalizing y <;> rcases y with _ | _ | y <;>
    simp [rotationEntry, *]

private lemma rotationEntry_shift (x y : ℕ) :
    rotationEntry (1 : ℝ) 0 x y = if y = x + 1 then 1 else 0 := by
  induction x generalizing y <;> rcases y with _ | _ | y <;>
    simp [rotationEntry, *]

private lemma sum_head {f : ℕ → ℝ} {z : ℝ} (h : HasSum (fun n => f (n + 1)) z) :
    HasSum f (z + f 0) := by
  simpa only [sum_range_one] using (hasSum_nat_add_iff (f := f) 1).1 h

private lemma sum_tail {f : ℕ → ℝ} {z : ℝ} (h : HasSum f z) :
    HasSum (fun n => f (n + 1)) (z - f 0) := by
  simpa only [sum_range_one] using (hasSum_nat_add_iff' (f := f) 1).2 h

private lemma rotation_cols (r s : ℝ) (hCircle : r ^ 2 + s ^ 2 = 1) (x x' : ℕ) :
    HasSum (fun y => rotationEntry r s x y * rotationEntry r s x' y)
      (if x = x' then 1 else 0) := by
  induction x generalizing x' with
  | zero =>
    cases x' with
    | zero =>
      have h := sum_head (f := fun y => rotationEntry r s 0 y * rotationEntry r s 0 y)
        (sum_head (f := fun y => rotationEntry r s 0 (y + 1) * rotationEntry r s 0 (y + 1))
          (z := 0) (by simp [rotationEntry]))
      convert h using 1
      simp [rotationEntry]
      nlinarith only [hCircle]
    | succ x' =>
      have h := sum_head (f := fun y => rotationEntry r s 0 y * rotationEntry r s (x' + 1) y)
        (sum_head (f := fun y => rotationEntry r s 0 (y + 1) * rotationEntry r s (x' + 1) (y + 1))
          (z := 0) (by simp [rotationEntry]))
      convert h using 1
      simp [rotationEntry]; ring
  | succ x ih =>
    cases x' with
    | zero =>
      have h := sum_head (f := fun y => rotationEntry r s (x + 1) y * rotationEntry r s 0 y)
        (sum_head (f := fun y => rotationEntry r s (x + 1) (y + 1) * rotationEntry r s 0 (y + 1))
          (z := 0) (by simp [rotationEntry]))
      convert h using 1
      simp [rotationEntry]; ring
    | succ x' =>
      have h := sum_head (f := fun y => rotationEntry r s (x + 1) y * rotationEntry r s (x' + 1) y)
        (sum_head (f := fun y =>
          rotationEntry r s (x + 1) (y + 1) * rotationEntry r s (x' + 1) (y + 1))
          (by simpa only [Nat.add_assoc, rotationEntry] using sum_tail (ih x')))
      convert h using 1
      simp only [rotationEntry, Nat.add_right_cancel_iff]
      linear_combination
        -(rotationEntry r s x 0 * rotationEntry r s x' 0) * hCircle

private lemma rotation_zero (r s : ℝ) (x : ℕ) :
    rotationEntry r s x 0 = s * r ^ x := by
  induction x with
  | zero => simp [rotationEntry]
  | succ x ih => rw [rotationEntry, ih, pow_succ]; ring

private lemma rotation_row_zero_norm (r s : ℝ) (hCircle : r ^ 2 + s ^ 2 = 1)
    (hAbs : |r| < 1) : HasSum (fun x => rotationEntry r s x 0 * rotationEntry r s x 0) 1 := by
  have hSquare : r ^ 2 < 1 := by
    obtain ⟨hLower, hUpper⟩ := abs_lt.mp hAbs
    have hPlus : 0 < 1 + r := by linarith only [hLower]
    nlinarith only [mul_pos (sub_pos.mpr hUpper) hPlus]
  have h := (hasSum_geometric_of_lt_one (sq_nonneg r) hSquare).mul_left (s ^ 2)
  have hValue : s ^ 2 * (1 - r ^ 2)⁻¹ = 1 := by
    rw [show s ^ 2 = 1 - r ^ 2 by linarith]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hSquare.ne')
  rw [hValue] at h
  refine h.congr_fun fun x => ?_
  rw [rotation_zero, ← pow_mul, Nat.mul_comm 2 x, pow_mul]
  ring

private lemma rotation_row_zero_cross (r s : ℝ)
    (hNorm : HasSum (fun x => rotationEntry r s x 0 * rotationEntry r s x 0) 1)
    (y : ℕ) :
    HasSum (fun x => rotationEntry r s x 0 * rotationEntry r s x (y + 1)) 0 := by
  induction y with
  | zero =>
    have h := sum_head
      (f := fun x => rotationEntry r s x 0 * rotationEntry r s x 1)
      ((hNorm.mul_left (r * -s)).congr_fun fun x => by simp only [rotationEntry]; ring)
    convert h using 1
    simp [rotationEntry]; ring
  | succ y ih =>
    have h := sum_head (f := fun x =>
      rotationEntry r s x 0 * rotationEntry r s x (y + 2))
      ((ih.mul_left r).congr_fun fun x => by simp only [rotationEntry]; ring)
    simpa [rotationEntry] using h

private lemma rotation_rows (r s : ℝ) (hCircle : r ^ 2 + s ^ 2 = 1)
    (hAbs : |r| < 1) (y y' : ℕ) :
    HasSum (fun x => rotationEntry r s x y * rotationEntry r s x y')
      (if y = y' then 1 else 0) := by
  have hNorm := rotation_row_zero_norm r s hCircle hAbs
  have hCross := rotation_row_zero_cross r s hNorm
  induction y generalizing y' with
  | zero =>
    cases y' with
    | zero => simpa using hNorm
    | succ y' => simpa using hCross y'
  | succ y ih =>
    rcases y' with _ | _ | y'
    · simpa only [mul_comm, Nat.succ_ne_zero, ite_false] using hCross y
    · cases y with
      | zero =>
        have h := sum_head (f := fun x => rotationEntry r s x 1 * rotationEntry r s x 1)
          ((hNorm.mul_left (s ^ 2)).congr_fun fun x => by simp only [rotationEntry]; ring)
        convert h using 1
        simp [rotationEntry]
        nlinarith only [hCircle]
      | succ y =>
        have h := sum_head (f := fun x =>
          rotationEntry r s x (y + 2) * rotationEntry r s x 1)
          (((hCross y).mul_left (-s)).congr_fun fun x => by simp only [rotationEntry]; ring)
        simpa [rotationEntry] using h
    · cases y with
      | zero =>
        have h := sum_head (f := fun x =>
          rotationEntry r s x 1 * rotationEntry r s x (y' + 2))
          (((hCross y').mul_left (-s)).congr_fun fun x => by simp only [rotationEntry]; ring)
        simpa [rotationEntry] using h
      | succ y =>
        have h := sum_head (f := fun x =>
          rotationEntry r s x (y + 2) * rotationEntry r s x (y' + 2))
          (by simpa only [rotationEntry] using ih (y' + 1))
        simpa [rotationEntry] using h

private abbrev Laurent := AddMonoidAlgebra ℂ ℤ

private noncomputable def intDisplacements : Measure ℝ :=
  Measure.sum (fun n : ℤ => Measure.dirac (n : ℝ))

private noncomputable def displacementCoeffs (p : Laurent) : ℝ → ℂ :=
  Function.extend (fun n : ℤ => (n : ℝ)) p.coeff (fun _ => 0)

private lemma displacementCoeffs_int (p : Laurent) (n : ℤ) :
    displacementCoeffs p (n : ℝ) = p.coeff n :=
  (show Function.Injective (fun n : ℤ => (n : ℝ)) from Int.cast_injective).extend_apply _ _ _

private lemma intDisplacements_integrable (p : Laurent) :
    Integrable (displacementCoeffs p) intDisplacements := by
  unfold intDisplacements
  apply integrable_sum_measure_iff.mpr
  refine ⟨fun n => integrable_dirac (by simp), ?_⟩
  simp only [integral_dirac, displacementCoeffs_int]
  refine summable_of_ne_finset_zero (s := p.coeff.support) fun n hn => ?_
  simp [Finsupp.notMem_support_iff.mp hn]

private noncomputable def atFrequency (ξ : ℝ) : Laurent →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    { toFun := fun n => moChi (-((n.toAdd : ℝ) * ξ))
      map_one' := by simp [mo_chi_zero]
      map_mul' := fun n m => by
        change moChi (-(((n.toAdd + m.toAdd : ℤ) : ℝ) * ξ)) = _
        rw [Int.cast_add, add_mul, neg_add, mo_chi_add] }

private lemma displacement_symbol (p : Laurent) (ξ : ℝ) :
    moMeasSymbol intDisplacements (displacementCoeffs p) ξ = atFrequency ξ p := by
  have hInt : Integrable (fun t => moChi (-(t * ξ)) * displacementCoeffs p t)
      intDisplacements := by
    unfold intDisplacements
    apply integrable_sum_measure_iff.mpr
    refine ⟨fun n => integrable_dirac eNorm_lt_top, ?_⟩
    simp only [integral_dirac, displacementCoeffs_int, norm_mul, mo_chi_norm, one_mul]
    refine summable_of_ne_finset_zero (s := p.coeff.support) fun n hn => ?_
    simp [Finsupp.notMem_support_iff.mp hn]
  rw [moMeasSymbol, intDisplacements, integral_sum_measure hInt]
  simp only [integral_dirac, displacementCoeffs_int]
  rw [tsum_eq_sum (s := p.coeff.support)]
  · simp only [atFrequency, AddMonoidAlgebra.lift_apply', Finsupp.sum, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
  · intro n hn
    simp [Finsupp.notMem_support_iff.mp hn]

private noncomputable def cosineCoeffs : Laurent :=
  AddMonoidAlgebra.single (-1) (1 / 2) + AddMonoidAlgebra.single 1 (1 / 2)

private noncomputable def sineCoeffs : Laurent :=
  AddMonoidAlgebra.single 1 (Complex.I / 2) - AddMonoidAlgebra.single (-1) (Complex.I / 2)

private lemma atFrequency_cos (ξ : ℝ) :
    atFrequency ξ cosineCoeffs = (Real.cos (2 * Real.pi * ξ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [cosineCoeffs, map_add, atFrequency, AddMonoidAlgebra.lift_single, smul_eq_mul]
  norm_num [MonoidHom.coe_mk, OneHom.coe_mk, moChi, neg_mul, mul_neg]
  ring

private lemma atFrequency_sin (ξ : ℝ) :
    atFrequency ξ sineCoeffs = (Real.sin (2 * Real.pi * ξ) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  simp only [sineCoeffs, map_sub, atFrequency, AddMonoidAlgebra.lift_single, smul_eq_mul]
  norm_num [MonoidHom.coe_mk, OneHom.coe_mk, moChi, neg_mul, mul_neg]
  ring

private lemma cosine_abs_lt_one_ae :
    ∀ᵐ ξ : ℝ, |Real.cos (2 * Real.pi * ξ)| < 1 := by
  rw [ae_iff]
  refine measure_mono_null ?_ ((Set.countable_range (fun n : ℤ => (n : ℝ) / 2)).measure_zero volume)
  intro ξ hξ
  change ¬ |Real.cos (2 * Real.pi * ξ)| < 1 at hξ
  have hCos : |Real.cos (2 * Real.pi * ξ)| = 1 :=
    le_antisymm (Real.abs_cos_le_one _) (le_of_not_gt hξ)
  have hSin : Real.sin (2 * Real.pi * ξ) = 0 := by
    have hSquare := Real.sin_sq_add_cos_sq (2 * Real.pi * ξ)
    rw [← sq_abs (Real.cos (2 * Real.pi * ξ)), hCos, one_pow] at hSquare
    exact eq_zero_of_pow_eq_zero (by linarith : Real.sin (2 * Real.pi * ξ) ^ 2 = 0)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hSin
  refine ⟨n, ?_⟩
  apply (mul_left_injective₀ Real.pi_ne_zero)
  linarith only [hn, show (n : ℝ) / 2 * Real.pi = (n : ℝ) * Real.pi / 2 by ring]

/-- Even with an onto protocol and integrable matrix entries, the zero-frequency matrix
can be the unilateral shift, which has no unitary realization on `ℓ²(ℕ)`. -/
theorem mo_meas_lp_unitary_pointwise_counterexample :
    ∃ (ν : Measure ℝ) (_ : SFinite ν) (A : ℝ → Matrix ℕ ℕ ℂ),
      (∀ y x, Integrable (fun t => A t y x) ν) ∧
      (∃ U : lp (fun _ : ℕ => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => MoWeightL2) 2,
        ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ∧
      (∀ y x, moMeasSymbol ν (fun t => A t y x) 0 = if y = x + 1 then 1 else 0) ∧
      ¬ (∃ v : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2,
        ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) 0) := by
  let A : ℝ → Matrix ℕ ℕ ℂ := fun t y x =>
    displacementCoeffs (rotationEntry cosineCoeffs sineCoeffs x y) t
  have : SFinite intDisplacements := by unfold intDisplacements; infer_instance
  have hA : ∀ y x, Integrable (fun t => A t y x) intDisplacements :=
    fun y x => intDisplacements_integrable (rotationEntry cosineCoeffs sineCoeffs x y)
  have hSymbol (ξ : ℝ) (y x : ℕ) :
      moMeasSymbol intDisplacements (fun t => A t y x) ξ =
        Complex.ofReal
          (rotationEntry (Real.cos (2 * Real.pi * ξ)) (Real.sin (2 * Real.pi * ξ)) x y) := by
    change moMeasSymbol intDisplacements
      (displacementCoeffs (rotationEntry cosineCoeffs sineCoeffs x y)) ξ = _
    rw [displacement_symbol]
    change (atFrequency ξ).toRingHom (rotationEntry cosineCoeffs sineCoeffs x y) =
      Complex.ofRealHom (rotationEntry _ _ x y)
    rw [rotationEntry_map, rotationEntry_map]
    change rotationEntry (atFrequency ξ cosineCoeffs) (atFrequency ξ sineCoeffs) x y = _
    rw [atFrequency_cos, atFrequency_sin]
    simp only [Complex.ofRealHom_eq_coe]
  have hUnitary : ∀ᵐ ξ, ∃ v : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol intDisplacements (fun t => A t y x) ξ := by
    filter_upwards [cosine_abs_lt_one_ae] with ξ hAbs
    have hCircle := Real.cos_sq_add_sin_sq (2 * Real.pi * ξ)
    apply mo_lp_unitary_of_orthonormal
    · intro x x'
      have h := Complex.hasSum_ofReal.mpr
        (rotation_cols _ _ hCircle x x')
      simpa only [hSymbol, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h
    · intro y y'
      have h := Complex.hasSum_ofReal.mpr
        (rotation_rows _ _ hCircle hAbs y y')
      simpa only [hSymbol, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h
  have hShift (y x : ℕ) :
      moMeasSymbol intDisplacements (fun t => A t y x) 0 = if y = x + 1 then 1 else 0 := by
    simp only [hSymbol, mul_zero, Real.cos_zero, Real.sin_zero, rotationEntry_shift,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  refine ⟨intDisplacements, inferInstance, A, hA,
    mo_meas_lp_unitary_of_symbol_ae intDisplacements A hA hUnitary, hShift, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨_, hRow⟩ := mo_lp_orthonormal_of_unitary v
  have h := hRow 0 0
  have hZero : HasSum (fun _ : ℕ => (0 : ℂ)) 1 := by
    simpa [hv, hShift, Nat.zero_ne_add_one] using h
  exact zero_ne_one ((hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0).unique hZero)

end Coelestis.Thermodynamics
