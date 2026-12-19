import BosonicLean.Fock.Ladder
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# QF-01 · Square-summable mode cutoffs on finite occupation inputs

On an occupation vector the creation outputs for distinct modes are
orthogonal. The square-root weight differs from one at only finitely
many occupied modes, and the annihilation sum is finite. The field
cutoffs therefore converge in Hilbert norm on every finite occupation
superposition for an arbitrary square-summable mode vector. The
continuum spacetime pairing and the closure of this limit operator
are separate questions.
-/

set_option autoImplicit false
open BosonicLean.Fock Filter
open scoped Classical ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {ι : Type*}

/-- Contribution of a mode to the field acting on one number vector. -/
noncomputable def scalarNumberModeField (a : ℂ) (n : ι →₀ ℕ) (i : ι) :
    lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
  lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n + Finsupp.single i 1) (a * sqrtC (n i + 1)) +
    if 0 < n i then lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n - Finsupp.single i 1) (star a * sqrtC (n i)) else 0

/-- One-mode field applied to a finite combination of number vectors. -/
noncomputable def scalarFiniteInputModeField (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) (i : ι) : lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
  ∑ n ∈ v.support, v n • scalarNumberModeField (a i) n i

theorem scalar_number_mode_field_summable (a : lp (fun _ : ι => ℂ) 2)
    (n : ι →₀ ℕ) : Summable (fun i => scalarNumberModeField (a i) n i) := by
  classical
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let V (i : ι) : ℂ →ₗᵢ[ℂ] lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ι →₀ ℕ => ℂ) 2
      (n + Finsupp.single i 1)).toLinearMap.toLinearIsometry (lp.isometry_single (E := fun _ : ι →₀ ℕ => ℂ) (p := 2) _)
  have hV : OrthogonalFamily ℂ (fun _ : ι => ℂ) V := by
    intro i j hij z w
    have hne : n + Finsupp.single i 1 ≠ n + Finsupp.single j 1 := by
      intro e
      exact hij (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) (add_left_cancel e))
    change ⟪lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n + Finsupp.single i 1) z,
      lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n + Finsupp.single j 1) w⟫_ℂ = 0
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hne]
    simp
  have hCreate : Summable (fun i => V i (a i * sqrtC (n i + 1))) := by
    apply (hV.summable_iff_norm_sq_summable _).2
    have hSq : Summable (fun i => ‖a i‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    refine hSq.congr_cofinite ?_
    filter_upwards [n.support.eventually_cofinite_notMem] with i hi
    have hn : n i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hn, sqrtC]
  have hAnnihilate : Summable (fun i =>
      if 0 < n i then lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n - Finsupp.single i 1) (star (a i) * sqrtC (n i))
      else (0 : lp (fun _ : ι →₀ ℕ => ℂ) 2)) := by
    apply (summable_zero : Summable (fun _ : ι => (0 : lp (fun _ : ι →₀ ℕ => ℂ) 2))).congr_cofinite
    filter_upwards [n.support.eventually_cofinite_notMem] with i hi
    simp [Finsupp.notMem_support_iff.mp hi]
  exact hCreate.add hAnnihilate

/-- The finite-mode cutoff net has a Hilbert norm limit on each finite
occupation superposition, regardless of the cardinality of the mode set. -/
theorem scalar_square_summable_smearing (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) :
    HasSum (scalarFiniteInputModeField a v) (∑' i, scalarFiniteInputModeField a v i) := by
  classical
  have h (s : Finset (ι →₀ ℕ)) :
      Summable (fun i => ∑ n ∈ s, v n • scalarNumberModeField (a i) n i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn hs =>
      simpa only [Finset.sum_insert hn] using
        (((scalar_number_mode_field_summable a n).const_smul (v n)).add hs)
  exact (h v.support).hasSum

end Coelestis.QuantumFieldTheory
