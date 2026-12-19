import Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis

/-!
# QA-19 · Inverse unfolding of all magnetic Fourier profiles

For a positive flux integer, Euclidean division selects a unique
residue and cell even for negative Fourier labels. Translating the
representative profile by that cell reconstructs every matched
coefficient function. In the same coordinates the sum of cell norms
equals the sum of real-line norms. The reconstruction is pointwise in
Fourier coordinates. Synthesis in the periodic physical coordinate
and identification of the magnetic differential operator domain remain open.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.AdvancedQuantum

/-- Families of Fourier profiles satisfying the magnetic shift relation. -/
def landauMatchedProfiles (N : ℕ) (L : ℝ) : Submodule ℂ (ℤ → ℝ → ℂ) where
  carrier := {f | ∀ j x, f (j + (N : ℤ)) (x + L) = f j x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg j x => congrArg₂ (· + ·) (hf j x) (hg j x)
  smul_mem' c _ hf j x := congrArg (c * ·) (hf j x)

/-- Restriction to one full-line profile per residue is invertible. -/
def landauMatchedProfileEquiv (N : ℕ) (hN : 0 < N) (L : ℝ) :
    landauMatchedProfiles N L ≃ₗ[ℂ] (Fin N → ℝ → ℂ) := by
  let k : ℤ := N
  have hk : 0 < k := by
    change (0 : ℤ) < (N : ℤ)
    exact_mod_cast hN
  let r (j : ℤ) : Fin N := ⟨(j % k).toNat,
    (Int.toNat_lt_of_ne_zero hN.ne').mpr (Int.emod_lt_of_pos _ hk)⟩
  have hr (j : ℤ) : ((r j).val : ℤ) = j % k :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
  have hrShift (j : ℤ) : r (j + k) = r j := by
    apply Fin.ext
    change ((j + k) % k).toNat = (j % k).toNat
    rw [show j + k = j + k * 1 by ring, Int.add_mul_emod_self_left]
  have hqShift (j : ℤ) : (j + k) / k = j / k + 1 := by
    rw [show j + k = j + k * 1 by ring, Int.add_mul_ediv_left _ _ hk.ne']
  refine
    { toFun := fun f i => f.val (i.val : ℤ)
      invFun := fun u => ⟨fun j x => u (r j) (x - (j / k) • L), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro j x
    change u (r (j + k)) ((x + L) - ((j + k) / k) • L) =
      u (r j) (x - (j / k) • L)
    rw [hrShift, hqShift, add_zsmul, one_zsmul]
    congr 1
    abel
  · intro f
    apply Subtype.ext
    funext j x
    let q := j / k
    let G (a : ℤ) := f.val (j % k + a * k) (x + (a - q) • L)
    have hPeriodic : Function.Periodic G (1 : ℤ) := by
      intro a
      have h₁ : j % k + (a + 1) * k = j % k + a * k + k := by ring
      have h₂ : x + (a + 1 - q) • L = (x + (a - q) • L) + L := by
        rw [show a + 1 - q = (a - q) + 1 by ring, add_zsmul, one_zsmul]
        abel
      simp only [G, h₁, h₂]
      exact f.property _ _
    have hEq := (hPeriodic.int_mul q) 0
    change G (0 + q * 1) = G 0 at hEq
    have hj : j % k + q * k = j := Int.emod_add_ediv_mul j k
    change f.val ((r j).val : ℤ) (x - q • L) = f.val j x
    rw [hr]
    simpa [G, hj, sub_eq_add_neg] using hEq.symm
  · intro u
    funext i x
    have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
    have hi : (i.val : ℤ) < k := by
      change (i.val : ℤ) < (N : ℤ)
      exact_mod_cast i.isLt
    have hir : r (i.val : ℤ) = i := by
      apply Fin.ext
      simp [r, Int.emod_eq_of_lt hi₀ hi]
    change u (r (i.val : ℤ)) (x - ((i.val : ℤ) / k) • L) = u i x
    rw [hir, Int.ediv_eq_zero_of_lt hi₀ hi, zero_zsmul, sub_zero]

/-- Refolding preserves the total cell-summed squared norm. -/
theorem landau_matched_profile_refold_norm (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L)
    (u : Fin N → ℝ → ℂ) :
    (∑ i : Fin N, ∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) L,
      ‖((landauMatchedProfileEquiv N hN L).symm u).val ((i.val : ℤ) - n * (N : ℤ)) x‖ₑ ^ 2) =
    ∑ i : Fin N, ∫⁻ x, ‖u i x‖ₑ ^ 2 := by
  let E := landauMatchedProfileEquiv N hN L
  let f := E.symm u
  apply Finset.sum_congr rfl
  intro i _
  have hi : f.val (i.val : ℤ) = u i := congrFun (E.apply_symm_apply u) i
  rw [landau_torus_matched_residue_norm (N : ℤ) L hL f.val f.property, hi]

end Coelestis.AdvancedQuantum
