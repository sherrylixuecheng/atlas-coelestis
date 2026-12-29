import Coelestis.Response.ClosedShellTDHFDrivenTangentLimit

/-!
# RS-09 · Quadratic virtual population in driven closed-shell TDHF

In the stationary occupied–virtual basis, the actual nonlinear projector
solution has a quadratic virtual population at weak drive coupling.
The coefficient is the squared Frobenius norm of the retarded Casida
virtual–occupied block. Hermiticity and idempotence give a trace identity
that upgrades the first-order matrix approximation to a cubic population
error on every compact forward time window. Population here is the trace
of the density projector on the virtual sector, in the one-spin convention.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Virtual trace of the density in the reference orbital decomposition. -/
noncomputable def closedShellTDHFVirtualPopulation (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) : ℝ :=
  ∑ p : v, (D (Sum.inr p) (Sum.inr p)).re

/-- Squared Frobenius norm of the virtual–occupied block. -/
noncomputable def closedShellTDHFVirtualOccupiedWeight (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) : ℝ :=
  ∑ p : v, ∑ i : o, ‖D (Sum.inr p) (Sum.inl i)‖ ^ 2

/-- The virtual trace of an orthogonal projector is the sum of the squared
Frobenius norms of its virtual–occupied and virtual–virtual blocks. -/
theorem closedShellTDHF_virtual_population_projector_identity
    (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) (hHerm : D.IsHermitian) (hIdem : D * D = D) :
    closedShellTDHFVirtualPopulation D = closedShellTDHFVirtualOccupiedWeight D +
      ∑ p : v, ∑ q : v, ‖D (Sum.inr p) (Sum.inr q)‖ ^ 2 := by
  have hDiag (p : v) : (D (Sum.inr p) (Sum.inr p)).re =
      ∑ j : o ⊕ v, ‖D (Sum.inr p) j‖ ^ 2 := by
    calc
      (D (Sum.inr p) (Sum.inr p)).re = ((D * D) (Sum.inr p) (Sum.inr p)).re := by
        rw [hIdem]
      _ = _ := by
        simp only [Matrix.mul_apply, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hHerm.apply j (Sum.inr p), Complex.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold closedShellTDHFVirtualPopulation closedShellTDHFVirtualOccupiedWeight
  simp only [hDiag, Fintype.sum_sum_type, Finset.sum_add_distrib]

open private tangent_hasDerivAt from Coelestis.Response.ClosedShellTDHFDrivenTangentLimit

private abbrev M (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ

private theorem abs_double_sum_le {m n : Type*} [Fintype m] [Fintype n]
    (f : m → n → ℝ) (C : ℝ) (h : ∀ i j, |f i j| ≤ C) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * C := by
  calc
    |∑ i, ∑ j, f i j| ≤ ∑ i, |∑ j, f i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : m, ∑ _j : n, C := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by simp [mul_assoc]

private theorem entry_weight_error (d z : ℂ) (η B C : ℝ)
    (hη : |η| ≤ 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hz : ‖z‖ ≤ B) (hError : ‖d - η • z‖ ≤ C * η ^ 2) :
    |‖d‖ ^ 2 - η ^ 2 * ‖z‖ ^ 2| ≤ C * (2 * B + C) * |η| ^ 3 := by
  have hη₀ : 0 ≤ |η| := abs_nonneg _
  have hSq : |η| ^ 2 ≤ |η| := by
    simpa only [pow_two] using mul_le_of_le_one_left hη₀ hη
  have hE : ‖d - η • z‖ ≤ C * |η| ^ 2 := by simpa only [sq_abs] using hError
  have hScaled : ‖η • z‖ ≤ |η| * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hz hη₀
  have hD : ‖d‖ ≤ C * |η| + |η| * B := by
    calc
      ‖d‖ = ‖d - η • z + η • z‖ := by rw [sub_add_cancel]
      _ ≤ ‖d - η • z‖ + ‖η • z‖ := norm_add_le _ _
      _ ≤ C * |η| + |η| * B :=
        add_le_add (hE.trans (mul_le_mul_of_nonneg_left hSq hC)) hScaled
  have hSum : ‖d‖ + ‖η • z‖ ≤ |η| * (2 * B + C) := by
    calc
      ‖d‖ + ‖η • z‖ ≤ C * |η| + |η| * B + |η| * B := add_le_add hD hScaled
      _ = _ := by ring
  have hSquared : ‖η • z‖ ^ 2 = η ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← hSquared, show ‖d‖ ^ 2 - ‖η • z‖ ^ 2 =
    (‖d‖ - ‖η • z‖) * (‖d‖ + ‖η • z‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg d) (norm_nonneg (η • z)))]
  calc
    |‖d‖ - ‖η • z‖| * (‖d‖ + ‖η • z‖) ≤
        (C * |η| ^ 2) * (|η| * (2 * B + C)) :=
      mul_le_mul ((abs_norm_sub_norm_le d (η • z)).trans hE) hSum
        (add_nonneg (norm_nonneg d) (norm_nonneg (η • z))) (mul_nonneg hC (sq_nonneg _))
    _ = _ := by ring

private theorem nil_tangent_entry_sq (d : ℂ) (η C : ℝ)
    (hη : |η| ≤ 1) (hC : 0 ≤ C) (h : ‖d‖ ≤ C * η ^ 2) :
    ‖d‖ ^ 2 ≤ C ^ 2 * |η| ^ 3 := by
  have hb : 0 ≤ C * |η| ^ 2 := mul_nonneg hC (sq_nonneg _)
  have h' : ‖d‖ ≤ C * |η| ^ 2 := by simpa only [sq_abs] using h
  calc
    ‖d‖ ^ 2 ≤ (C * |η| ^ 2) ^ 2 := (sq_le_sq₀ (norm_nonneg d) hb).mpr h'
    _ = (C ^ 2 * |η| ^ 3) * |η| := by ring
    _ ≤ C ^ 2 * |η| ^ 3 :=
      mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg (abs_nonneg _) _)) hη

set_option maxHeartbeats 500000 in
private theorem population_error_of_matrix_error
    (D Z : M o v) (η B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : |η| ≤ 1)
    (hHerm : D.IsHermitian) (hIdem : D * D = D) (hZ : ‖Z‖ ≤ B)
    (hZvv : ∀ p q : v, Z (Sum.inr p) (Sum.inr q) = 0)
    (hError : ‖D - (fromBlocks (1 : Matrix o o ℂ) 0 0 0 + η • Z)‖ ≤ C * η ^ 2) :
    |closedShellTDHFVirtualPopulation D - η ^ 2 * closedShellTDHFVirtualOccupiedWeight Z| ≤
      (((Fintype.card v : ℝ) * (Fintype.card o : ℝ)) * (C * (2 * B + C)) +
        (Fintype.card v : ℝ) ^ 2 * C ^ 2) * |η| ^ 3 := by
  let P : M o v := fromBlocks 1 0 0 0
  have hEntry (i j : o ⊕ v) :
      ‖(D - (P + η • Z)) i j‖ ≤ C * η ^ 2 :=
    (Matrix.norm_apply_le_linfty_opNorm (D - (P + η • Z)) i j).trans hError
  let voError (p : v) (i : o) :=
    ‖D (Sum.inr p) (Sum.inl i)‖ ^ 2 - η ^ 2 * ‖Z (Sum.inr p) (Sum.inl i)‖ ^ 2
  let vvWeight (p q : v) := ‖D (Sum.inr p) (Sum.inr q)‖ ^ 2
  have hVO (p : v) (i : o) : |voError p i| ≤ C * (2 * B + C) * |η| ^ 3 := by
    have hP : P (Sum.inr p) (Sum.inl i) = 0 := rfl
    apply entry_weight_error _ _ η B C hη hB hC
      ((Matrix.norm_apply_le_linfty_opNorm Z (Sum.inr p) (Sum.inl i)).trans hZ)
    simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hP, zero_add] using
      hEntry (Sum.inr p) (Sum.inl i)
  have hVV (p q : v) : |vvWeight p q| ≤ C ^ 2 * |η| ^ 3 := by
    change |‖D (Sum.inr p) (Sum.inr q)‖ ^ 2| ≤ _
    have hP : P (Sum.inr p) (Sum.inr q) = 0 := rfl
    rw [abs_of_nonneg (sq_nonneg _)]
    apply nil_tangent_entry_sq _ η C hη hC
    simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hP, hZvv p q,
      smul_zero, add_zero, sub_zero] using hEntry (Sum.inr p) (Sum.inr q)
  have hPop :
      closedShellTDHFVirtualPopulation D - η ^ 2 * closedShellTDHFVirtualOccupiedWeight Z =
        (∑ p, ∑ i, voError p i) + ∑ p, ∑ q, vvWeight p q := by
    rw [closedShellTDHF_virtual_population_projector_identity D hHerm hIdem, add_comm,
      add_sub_assoc]
    simp only [closedShellTDHFVirtualOccupiedWeight, voError, vvWeight, Finset.mul_sum,
      Finset.sum_sub_distrib]
    exact add_comm _ _
  rw [hPop]
  calc
    |(∑ p, ∑ i, voError p i) + ∑ p, ∑ q, vvWeight p q| ≤
        |∑ p, ∑ i, voError p i| + |∑ p, ∑ q, vvWeight p q| := abs_add_le _ _
    _ ≤ (Fintype.card v : ℝ) * (Fintype.card o : ℝ) * (C * (2 * B + C) * |η| ^ 3) +
          (Fintype.card v : ℝ) * (Fintype.card v : ℝ) * (C ^ 2 * |η| ^ 3) :=
      add_le_add (abs_double_sum_le voError _ hVO) (abs_double_sum_le vvWeight _ hVV)
    _ = _ := by rw [pow_two (Fintype.card v : ℝ)]; simp only [mul_assoc, add_mul]

set_option maxHeartbeats 600000 in
/-- The actual global nonlinear trajectory has retarded Casida virtual
population to quadratic order, with a uniform cubic remainder for signed
real coupling on every finite forward window. -/
theorem closedShellTDHF_driven_virtual_population
    (h0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (e : o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ)
    (h0Herm : h0.IsHermitian) (hERI : IsRealERI g) (hV : V.IsSymm) (ha : Continuous a)
    (hCanon : closedShellFock h0 (fun p q r s => (g p q r s : ℂ))
      (fromBlocks (1 : Matrix o o ℂ) 0 0 0) = diagonal (fun i => (e i : ℂ)))
    (hS : (closedShellTDHFBlockA e g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA e g + closedShellTDHFBlockB g).PosDef) :
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
    ∃ (D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (x y : ℝ → v × o → ℝ),
      let Z (t : ℝ) := closedShellTDHFTangent (x t) (y t)
      IsClosedShellTDHFEnvelopeResponse e g V a x y ∧ D 0 = (fun _ => P) ∧
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
          |closedShellTDHFVirtualPopulation (D η t) -
            η ^ 2 * closedShellTDHFVirtualOccupiedWeight (Z t)| ≤ C * |η| ^ 3 := by
  dsimp only
  have hTangent := closedShellTDHF_driven_tangent_limit h0 g e V a h0Herm hERI hV ha
    hCanon hS hP
  dsimp only at hTangent
  obtain ⟨D, x, y, hResponse, hZero, hActual, hWindow, _⟩ := hTangent
  refine ⟨D, x, y, hResponse, hZero, hActual, ?_⟩
  intro T hT
  let Z (t : ℝ) := closedShellTDHFTangent (x t) (y t)
  have hResp := hResponse
  unfold IsClosedShellTDHFEnvelopeResponse at hResp
  dsimp only at hResp
  have hCont : Continuous Z := continuous_iff_continuousAt.mpr fun t =>
    (tangent_hasDerivAt x y _ _ t (fun i => (hResp.2.2 t i).1)
      (fun i => (hResp.2.2 t i).2)).continuousAt
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hCont.continuousOn
  obtain ⟨C, hC₀, hErr⟩ := hWindow T hT
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  let Cpop := ((Fintype.card v : ℝ) * (Fintype.card o : ℝ)) * (C * (2 * B + C)) +
      (Fintype.card v : ℝ) ^ 2 * C ^ 2
  have hCpop : 0 ≤ Cpop := by dsimp only [Cpop]; positivity
  refine ⟨Cpop, hCpop, ?_⟩
  intro t ht η hη
  have hZ : ‖Z t‖ ≤ B := (hB₀ t ht).trans (le_max_left _ _)
  have hZvv (p q : v) : Z t (Sum.inr p) (Sum.inr q) = 0 := rfl
  exact population_error_of_matrix_error (D η t) (Z t) η B C hB hC₀ hη
    ((hActual η).2.1 t).2.1 ((hActual η).2.1 t).2.2 hZ hZvv (hErr t ht η hη).1

end Coelestis.Response
