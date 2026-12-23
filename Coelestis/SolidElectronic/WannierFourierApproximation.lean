import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib

/-!
# BS-15 · Entire angular Fourier approximations on the Bloch torus

Every continuous scalar orbital on a finite-dimensional unit torus
has uniform approximants whose angular lifts are entire and separately
periodic in every momentum coordinate. This constructs the analytic
seed needed by projection and normalization. Projection of the
approximations preserves independence if the continuous frame has a
uniform lower bound and the projector has a uniform upper bound.
-/

set_option autoImplicit false
open scoped BigOperators Matrix
open Complex Matrix

namespace Coelestis.SolidElectronic

/-- Reduce real angular momenta modulo (2\pi) into the unit torus. -/
noncomputable def wannierAngularTorus {d : Type*} (x : d → ℝ) : UnitAddTorus d :=
  fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- A finite angular Fourier polynomial, evaluated at complex momenta. -/
noncomputable def wannierEntireFourier {d : Type*} [Fintype d]
    (c : (d → ℤ) →₀ ℂ) (z : d → ℂ) : ℂ :=
  ∑ n ∈ c.support, c n * Complex.exp (∑ i, I * (n i : ℂ) * z i)

theorem wannier_entire_fourier_differentiable {d : Type*} [Fintype d]
    (c : (d → ℤ) →₀ ℂ) : Differentiable ℂ (wannierEntireFourier c) := by
  unfold wannierEntireFourier
  apply Differentiable.fun_sum
  intro n _
  apply Differentiable.const_mul
  apply Complex.differentiable_exp.comp
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_apply i).const_mul _

theorem wannier_entire_fourier_periodic {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → ℤ) →₀ ℂ) (j : d) (z : d → ℂ) :
    wannierEntireFourier c (Function.update z j (z j + 2 * Real.pi)) =
      wannierEntireFourier c z := by
  unfold wannierEntireFourier
  apply Finset.sum_congr rfl
  intro n _
  have hsplit (w : d → ℂ) :
      (∑ i, I * (n i : ℂ) * w i) =
        (∑ i ∈ Finset.univ.erase j, I * (n i : ℂ) * w i) + I * n j * w j :=
    (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)).symm
  have hrest :
      (∑ i ∈ Finset.univ.erase j, I * (n i : ℂ) * Function.update z j (z j + 2 * Real.pi) i) =
        ∑ i ∈ Finset.univ.erase j, I * (n i : ℂ) * z i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hperiod :
      (∑ i, I * (n i : ℂ) * Function.update z j (z j + 2 * Real.pi) i) =
        (∑ i, I * (n i : ℂ) * z i) + (n j : ℂ) * (2 * Real.pi * I) := by
    rw [hsplit, hrest, Function.update_self, hsplit z]
    ring
  rw [hperiod, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem wannier_entire_fourier_real {d : Type*} [Fintype d]
    (c : (d → ℤ) →₀ ℂ) (x : d → ℝ) :
    wannierEntireFourier c (fun i => (x i : ℂ)) =
      (c.sum fun n a => a • UnitAddTorus.mFourier n) (wannierAngularTorus x) := by
  simp only [wannierEntireFourier, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [Complex.exp_sum]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  rw [wannierAngularTorus, AddCircle.fourier_coe_apply, Complex.ofReal_div]
  push_cast
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp] <;> ring

/-- The entire approximation can be chosen for each orbital component. -/
theorem wannier_entire_fourier_approximation {d : Type*} [Fintype d]
    (u : C(UnitAddTorus d, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (d → ℤ) →₀ ℂ, ∀ x : d → ℝ,
      ‖wannierEntireFourier c (fun i => (x i : ℂ)) - u (wannierAngularTorus x)‖ < ε := by
  let S := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d)))
  have hu : u ∈ closure (S : Set C(UnitAddTorus d, ℂ)) := by
    change u ∈ S.topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨c, fun x => ?_⟩
  rw [wannier_entire_fourier_real]
  have hnorm := ((c.sum fun n a => a • UnitAddTorus.mFourier n) - u).norm_coe_le_norm
    (wannierAngularTorus x)
  rw [dist_comm, dist_eq_norm] at hdist
  exact hnorm.trans_lt hdist

/-- Projecting an entire approximation to a uniformly independent continuous
frame preserves independence on the real torus. The periodic holomorphic
projector then supplies an analytic composite frame of the same size. -/
theorem wannier_projected_fourier_frame {d ι r : Type*} [Fintype d] [Fintype ι] [Fintype r]
    [DecidableEq d] (P : (d → ℂ) → Matrix ι ι ℂ)
    (U : ι → r → C(UnitAddTorus d, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIdem : ∀ x : d → ℝ, P (fun i => x i) * P (fun i => x i) = P (fun i => x i))
    (hFix : ∀ x : d → ℝ,
      P (fun i => x i) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)))
    (hLower : ∀ (x : d → ℝ) (w : r → ℂ),
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖)
    (hUpper : ∀ (x : d → ℝ) (v : ι → ℂ), ‖P (fun i => x i) *ᵥ v‖ ≤ B * ‖v‖)
    (hPer : ∀ (z : d → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (d → ℂ))
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ W : (d → ℂ) → Matrix ι r ℂ,
      (∀ z j, W (Function.update z j (z j + 2 * Real.pi)) = W z) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => W z i j) s) ∧
      ∀ x : d → ℝ, P (fun i => x i) * W (fun i => x i) = W (fun i => x i) ∧
        ∀ w : r → ℂ, W (fun i => x i) *ᵥ w = 0 → w = 0 := by
  let N := (Fintype.card r : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let ε := A / (2 * B * N)
  have hε : 0 < ε := div_pos hA (by positivity)
  choose c hc using fun i j => wannier_entire_fourier_approximation (U i j) hε
  let V (z : d → ℂ) : Matrix ι r ℂ := fun i j => wannierEntireFourier (c i j) z
  let W (z : d → ℂ) := P z * V z
  refine ⟨W, ?_, ?_, ?_⟩
  · intro z j
    have hV : V (Function.update z j (z j + 2 * Real.pi)) = V z := by
      ext a b
      exact wannier_entire_fourier_periodic (c a b) j z
    simp only [W, hPer, hV]
  · intro i j
    change DifferentiableOn ℂ (fun z => ∑ a, P z i a * V z a j) s
    apply DifferentiableOn.fun_sum
    intro a _
    exact (hHol i a).mul (wannier_entire_fourier_differentiable (c a j)).differentiableOn
  · intro x
    let z : d → ℂ := fun i => x i
    let F : Matrix ι r ℂ := fun i j => U i j (wannierAngularTorus x)
    refine ⟨?_, ?_⟩
    · change P z * (P z * V z) = P z * V z
      rw [← Matrix.mul_assoc, hIdem x]
    · intro w hw
      have hApprox :
          ‖(V z - F) *ᵥ w‖ ≤ N * ε * ‖w‖ := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        change ‖∑ j, (V z i j - F i j) * w j‖ ≤ _
        calc
          _ ≤ ∑ j, ‖(V z i j - F i j) * w j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : r, ε * ‖w‖ := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul]
            exact mul_le_mul (hc i j x).le (norm_le_pi_norm w j) (norm_nonneg _) hε.le
          _ ≤ N * ε * ‖w‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp [N]
            nlinarith [mul_nonneg hε.le (norm_nonneg w)]
      have hError := hUpper x ((V z - F) *ᵥ w)
      have hDiff : P z *ᵥ ((V z - F) *ᵥ w) = -(F *ᵥ w) := by
        have hPF : P z * F = F := hFix x
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mulVec, hPF]
        change W z *ᵥ w - F *ᵥ w = _
        rw [hw, zero_sub]
      rw [hDiff, norm_neg] at hError
      have hFinal := (hLower x w).trans (hError.trans (mul_le_mul_of_nonneg_left hApprox hB.le))
      have hhalf : B * (N * ε * ‖w‖) = A / 2 * ‖w‖ := by
        dsimp [ε]
        field_simp [hB.ne', hN.ne'] <;> ring
      rw [hhalf] at hFinal
      by_contra hn
      nlinarith [mul_pos hA (norm_pos_iff.mpr hn)]

end Coelestis.SolidElectronic
