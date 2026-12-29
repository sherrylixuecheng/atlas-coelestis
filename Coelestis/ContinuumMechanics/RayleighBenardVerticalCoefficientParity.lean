import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# FL-20 · Normalized sine and cosine coefficient embeddings

The coefficients of the normalized positive sine modes map isometrically
to the odd integer Fourier sequences. Each positive frequency contributes
at two signed indices, with factors −i/√2 and i/√2. The cosine map has
factor 1/√2 at each signed nonzero index and preserves the even constant
mode. Both ranges are exact, by recovering the positive-side coefficients.
-/

set_option autoImplicit false
open scoped lp ENNReal

namespace Coelestis.ContinuumMechanics

local notation "N₂" => ℓ²(ℕ, ℂ)
local notation "Z₂" => ℓ²(ℤ, ℂ)
local notation "ρ" => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private noncomputable def verticalPhase (odd : Bool) : ℂ :=
  if odd then -Complex.I * ρ else ρ

private def verticalFirst (odd : Bool) (f : ℕ → ℂ) : ℂ :=
  if odd then 0 else f 0

private def verticalPositive (odd : Bool) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if odd then f n else f (n + 1)

private noncomputable def verticalLift (odd : Bool) (f : ℕ → ℂ) : ℤ → ℂ
  | .ofNat 0 => verticalFirst odd f
  | .ofNat (n + 1) => verticalPhase odd * verticalPositive odd f n
  | .negSucc n =>
    if odd then -(verticalPhase odd * verticalPositive odd f n)
    else verticalPhase odd * verticalPositive odd f n

private theorem verticalPhase_norm (odd : Bool) :
    ‖verticalPhase odd‖ = (Real.sqrt 2)⁻¹ := by
  cases odd <;> simp [verticalPhase, Complex.norm_real]

private theorem verticalPhase_ne_zero (odd : Bool) : verticalPhase odd ≠ 0 := by
  apply norm_pos_iff.mp
  rw [verticalPhase_norm]
  positivity

private theorem verticalPhase_mul_norm_sq (odd : Bool) (z : ℂ) :
    ‖verticalPhase odd * z‖ ^ 2 = ‖z‖ ^ 2 / 2 := by
  rw [norm_mul, mul_pow, verticalPhase_norm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem verticalPositive_hasSum {f : ℕ → ℂ} {S : ℝ}
    (hf : HasSum (fun n => ‖f n‖ ^ 2) S) (odd : Bool) :
    HasSum (fun n => ‖verticalPositive odd f n‖ ^ 2) (S - ‖verticalFirst odd f‖ ^ 2) := by
  cases odd
  · simpa [verticalPositive, verticalFirst] using (hasSum_nat_add_iff' 1).mpr hf
  · simpa [verticalPositive, verticalFirst] using hf

set_option maxHeartbeats 500000 in
private theorem verticalLift_hasSum {f : ℕ → ℂ} {S : ℝ}
    (hf : HasSum (fun n => ‖f n‖ ^ 2) S) (odd : Bool) :
    HasSum (fun j => ‖verticalLift odd f j‖ ^ 2) S := by
  let D := (S - ‖verticalFirst odd f‖ ^ 2) / 2
  have hHalf : HasSum (fun n => ‖verticalPositive odd f n‖ ^ 2 / 2) D :=
    (verticalPositive_hasSum hf odd).div_const 2
  have hTail : HasSum (fun n : ℕ => ‖verticalLift odd f (Int.ofNat (n + 1))‖ ^ 2) D := by
    simpa only [verticalLift, verticalPhase_mul_norm_sq] using hHalf
  have hNat : HasSum (fun n : ℕ => ‖verticalLift odd f (n : ℤ)‖ ^ 2)
      (D + ‖verticalFirst odd f‖ ^ 2) := by
    simpa only [Finset.sum_range_one, Nat.cast_zero, verticalLift] using
      (hasSum_nat_add_iff (f := fun n : ℕ => ‖verticalLift odd f (n : ℤ)‖ ^ 2) 1).mp hTail
  have hNeg : HasSum (fun n : ℕ => ‖verticalLift odd f (-((n : ℤ) + 1))‖ ^ 2) D := by
    change HasSum (fun n : ℕ => ‖verticalLift odd f (Int.negSucc n)‖ ^ 2) D
    have hn (n : ℕ) : ‖verticalLift odd f (Int.negSucc n)‖ ^ 2 =
        ‖verticalPositive odd f n‖ ^ 2 / 2 := by
      cases odd <;> simp only [verticalLift, Bool.false_eq_true, ite_false, ite_true,
        norm_neg, verticalPhase_mul_norm_sq]
    simpa only [hn] using hHalf
  have hTotal : (D + ‖verticalFirst odd f‖ ^ 2) + D = S := by
    dsimp [D]
    ring
  rw [← hTotal]
  exact HasSum.of_nat_of_neg_add_one hNat hNeg

private theorem lpTwo_hasSum_energy {ι : Type*} (f : ℓ²(ι, ℂ)) :
    HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

private theorem verticalLift_memℓp (odd : Bool) (f : N₂) : Memℓp (verticalLift odd f) 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (verticalLift_hasSum (lpTwo_hasSum_energy f) odd).summable

private noncomputable def verticalIsometry (odd : Bool) : N₂ →ₗᵢ[ℂ] Z₂ where
  toLinearMap :=
    { toFun := fun f => ⟨verticalLift odd f, verticalLift_memℓp odd f⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext j
        change verticalLift odd (⇑f + ⇑g) j =
          verticalLift odd f j + verticalLift odd g j
        cases j with
        | ofNat n =>
          cases n with
          | zero => cases odd <;> simp [verticalLift, verticalFirst]
          | succ n =>
            change verticalPhase odd * verticalPositive odd (⇑f + ⇑g) n =
              verticalPhase odd * verticalPositive odd f n +
                verticalPhase odd * verticalPositive odd g n
            cases odd <;> simp [verticalPositive, mul_add]
        | negSucc n =>
          cases odd <;> simp [verticalLift, verticalPositive, mul_add, add_comm]
      map_smul' := by
        intro c f
        apply lp.ext
        funext j
        change verticalLift odd (c • ⇑f) j = c * verticalLift odd f j
        cases j with
        | ofNat n =>
          cases n with
          | zero => cases odd <;> simp [verticalLift, verticalFirst]
          | succ n =>
            change verticalPhase odd * verticalPositive odd (c • ⇑f) n =
              c * (verticalPhase odd * verticalPositive odd f n)
            cases odd <;> simp [verticalPositive, mul_left_comm]
        | negSucc n =>
          cases odd <;> simp [verticalLift, verticalPositive, mul_left_comm] }
  norm_map' := by
    intro f
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (lpTwo_hasSum_energy (⟨verticalLift odd f, verticalLift_memℓp odd f⟩ : Z₂)).unique
      (verticalLift_hasSum (lpTwo_hasSum_energy f) odd)

private noncomputable def verticalInverse (odd : Bool) (g : ℤ → ℂ) (n : ℕ) : ℂ :=
  if odd then g ((n : ℤ) + 1) / verticalPhase odd
  else match n with
    | 0 => g 0
    | n + 1 => g ((n : ℤ) + 1) / verticalPhase odd

private theorem verticalInverse_memℓp (odd : Bool) (g : Z₂) :
    Memℓp (verticalInverse odd g) 2 := by
  have hg := (lpTwo_hasSum_energy g).summable.comp_injective
    (i := fun n : ℕ => (n : ℤ) + 1)
    (fun a b hab => by exact_mod_cast (add_right_cancel hab : (a : ℤ) = b))
  have hs (c : ℂ) : Summable (fun n : ℕ => ‖g ((n : ℤ) + 1) / c‖ ^ 2) := by
    simpa only [Function.comp_apply, norm_div, div_pow] using (hg.div_const (‖c‖ ^ 2))
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  cases odd with
  | false =>
    apply (summable_nat_add_iff 1).mp
    simpa [verticalInverse] using hs (verticalPhase false)
  | true =>
    simpa [verticalInverse] using hs (verticalPhase true)

private theorem verticalLift_reflect (odd : Bool) (f : ℕ → ℂ) (j : ℤ) :
    verticalLift odd f (-j) = if odd then -verticalLift odd f j else verticalLift odd f j := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => cases odd <;> simp [verticalLift, verticalFirst]
    | succ n => cases odd <;> rfl
  | negSucc n =>
    cases odd
    · rfl
    · change verticalPhase true * verticalPositive true f n =
        -(-(verticalPhase true * verticalPositive true f n))
      exact (neg_neg _).symm

private theorem verticalIsometry_range (odd : Bool) :
    Set.range (verticalIsometry odd) = {g | ∀ j : ℤ, g (-j) = if odd then -g j else g j} := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    exact verticalLift_reflect odd f
  · intro h
    change ∀ j : ℤ, g (-j) = if odd then -g j else g j at h
    refine ⟨⟨verticalInverse odd g, verticalInverse_memℓp odd g⟩, ?_⟩
    apply lp.ext
    funext j
    change verticalLift odd (verticalInverse odd g) j = g j
    have h0 : verticalFirst odd (verticalInverse odd g) = g 0 := by
      cases odd with
      | false => rfl
      | true =>
        have hz : g 0 = -g 0 := by simpa using h 0
        change 0 = g 0
        exact (CharZero.eq_neg_self_iff.mp hz).symm
    have hn (n : ℕ) :
        verticalPhase odd * verticalPositive odd (verticalInverse odd g) n = g ((n : ℤ) + 1) := by
      have hpos : verticalPositive odd (verticalInverse odd g) n =
          g ((n : ℤ) + 1) / verticalPhase odd := by
        cases odd <;> rfl
      rw [hpos, mul_div_cancel₀ (g ((n : ℤ) + 1)) (verticalPhase_ne_zero odd)]
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact h0
      | succ n => exact hn n
    | negSucc n =>
      have hg := h ((n : ℤ) + 1)
      change g (Int.negSucc n) = _ at hg
      rw [hg]
      change (if odd then -(verticalPhase odd * verticalPositive odd (verticalInverse odd g) n)
        else verticalPhase odd * verticalPositive odd (verticalInverse odd g) n) = _
      rw [hn]

/-- The normalized sine coefficients identify ℓ² of positive vertical modes
with all odd integer Fourier coefficients. Index n represents frequency n+1. -/
theorem rayleigh_vertical_sine_coefficient_isometry :
    ∃ E : N₂ →ₗᵢ[ℂ] Z₂,
      (∀ f, E f 0 = 0 ∧ ∀ n : ℕ,
        E f ((n : ℤ) + 1) = (-Complex.I * ρ) * f n ∧
        E f (-((n : ℤ) + 1)) = (Complex.I * ρ) * f n) ∧
      Set.range E = {g | ∀ j : ℤ, g (-j) = -g j} := by
  refine ⟨verticalIsometry true, ?_, ?_⟩
  · intro f
    refine ⟨rfl, fun n => ⟨rfl, ?_⟩⟩
    change -((-Complex.I * ρ) * f n) = (Complex.I * ρ) * f n
    ring
  · exact verticalIsometry_range true

/-- The normalized cosine coefficients identify ℓ² indexed from zero with all
even integer Fourier coefficients. The constant coefficient is unchanged. -/
theorem rayleigh_vertical_cosine_coefficient_isometry :
    ∃ E : N₂ →ₗᵢ[ℂ] Z₂,
      (∀ f, E f 0 = f 0 ∧ ∀ n : ℕ,
        E f ((n : ℤ) + 1) = ρ * f (n + 1) ∧
        E f (-((n : ℤ) + 1)) = ρ * f (n + 1)) ∧
      Set.range E = {g | ∀ j : ℤ, g (-j) = g j} := by
  refine ⟨verticalIsometry false, ?_, ?_⟩
  · intro f
    exact ⟨rfl, fun n => ⟨rfl, rfl⟩⟩
  · exact verticalIsometry_range false

end Coelestis.ContinuumMechanics
