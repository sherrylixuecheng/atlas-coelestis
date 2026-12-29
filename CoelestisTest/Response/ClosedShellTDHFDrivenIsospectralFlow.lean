import Coelestis.Response.ClosedShellTDHFDrivenIsospectralFlow
import CoelestisTest.Response.ClosedShellTDHFDrivenProjectorFlow

/-! # RS-09 · A driven two-site phase flip with fractional occupations

The initial density is I/4 plus half a rank-one projector. Its occupations
are 1/4 and 3/4, and its off-diagonal coherence flips from +1/4 to −1/4
under the known two-site drive. The same actual nonlinear-flow theorem
preserves its characteristic polynomial and Pauli interval.
-/

set_option autoImplicit false

open Matrix Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator ComplexOrder

namespace CoelestisTest.Response

open private h g D₀ hContinuous hHermitian densityHermitian densityIdempotent
  explicitFlow explicitInitial explicitDerivative explicitPhaseFlip from
  CoelestisTest.Response.ClosedShellTDHFDrivenProjectorFlow

private abbrev Site := Unit ⊕ Unit
private abbrev Mat := Matrix Site Site ℂ

private noncomputable def mixedInitial : Mat := (1 / 4 : ℝ) • (1 : Mat) + (1 / 2 : ℝ) • D₀

private noncomputable def mixedExplicit (t : ℝ) : Mat :=
  (1 / 4 : ℝ) • (1 : Mat) + (1 / 2 : ℝ) • explicitFlow t

private theorem mixed_nonidempotent : mixedInitial * mixedInitial ≠ mixedInitial := by
  intro hEq
  have hEntry := congrArg (fun X : Mat => X (Sum.inl ()) (Sum.inl ())) hEq
  norm_num [mixedInitial, D₀, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.one_apply, Matrix.smul_apply, Complex.real_smul] at hEntry

private theorem mixed_pauli : mixedInitial.PosSemidef ∧ (1 - mixedInitial).PosSemidef := by
  have hP : D₀.PosSemidef := by
    have hp := posSemidef_self_mul_conjTranspose D₀
    rwa [densityHermitian.eq, densityIdempotent] at hp
  have hIH : (1 - D₀).IsHermitian := (isHermitian_one : (1 : Mat).IsHermitian).sub densityHermitian
  have hII : (1 - D₀) * (1 - D₀) = 1 - D₀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, densityIdempotent]
    abel
  have hQ : (1 - D₀).PosSemidef := by
    have hq := posSemidef_self_mul_conjTranspose (1 - D₀)
    rwa [hIH.eq, hII] at hq
  have hOne : (1 : Mat).PosSemidef := PosSemidef.one
  have hScale1 := hOne.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine ⟨hScale1.add (hP.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)), ?_⟩
  have hComp : 1 - mixedInitial = (1 / 4 : ℝ) • (1 : Mat) + (1 / 2 : ℝ) • (1 - D₀) := by
    ext p q
    simp only [mixedInitial, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hComp]
  exact hScale1.add (hQ.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))

private theorem mixed_initial : mixedExplicit 0 = mixedInitial := by
  simp only [mixedExplicit, explicitInitial, mixedInitial]

private theorem mixed_derivative (t : ℝ) :
    HasDerivAt mixedExplicit (closedShellTDHFField (h t) g (mixedExplicit t)) t := by
  have hFock (X : Mat) : closedShellFock (h t) (fun p q r s => (g p q r s : ℂ)) X = h t := by
    ext p q
    simp [closedShellFock, closedShellTwoElectron, g]
  have hField :
      closedShellTDHFField (h t) g (mixedExplicit t) =
        (1 / 2 : ℝ) • closedShellTDHFField (h t) g (explicitFlow t) := by
    unfold closedShellTDHFField
    rw [hFock, hFock]
    simp only [mixedExplicit, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, Matrix.one_mul, add_sub_add_left_eq_sub, ← smul_sub]
    exact smul_comm (-Complex.I) (1 / 2 : ℝ) (h t * explicitFlow t - explicitFlow t * h t)
  rw [hField]
  exact (((explicitDerivative t).const_smul (1 / 2 : ℝ)).const_add
    ((1 / 4 : ℝ) • (1 : Mat)))

example :
    mixedInitial * mixedInitial ≠ mixedInitial ∧
      ∃ D : ℝ → Mat, D 0 = mixedInitial ∧
        (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
          (D t).IsHermitian ∧ (D t).charpoly = mixedInitial.charpoly ∧
          (D t).PosSemidef ∧ (1 - D t).PosSemidef) ∧
        D 0 (Sum.inr ()) (Sum.inl ()) = (1 / 4 : ℂ) ∧
        D 1 (Sum.inr ()) (Sum.inl ()) = -(1 / 4 : ℂ) := by
  have hERI : IsRealERI g := fun _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨D, U, hStart, _, hFlow, hUnique, _⟩ :=
    closedShellTDHF_driven_isospectral_flow h g mixedInitial hContinuous hHermitian hERI
      mixed_pauli.1.isHermitian
  refine ⟨mixed_nonidempotent, D, hStart, fun t => ?_, ?_, ?_⟩
  · have h := hFlow t
    exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2 mixed_pauli.1 mixed_pauli.2⟩
  · rw [hStart]
    norm_num [mixedInitial, D₀, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul]
  · rw [← hUnique mixedExplicit mixed_initial mixed_derivative]
    have hEntry : (1 : Mat) (Sum.inr ()) (Sum.inl ()) = 0 := by simp [Matrix.one_apply]
    norm_num [mixedExplicit, Matrix.add_apply, Matrix.smul_apply, hEntry,
      explicitPhaseFlip, Complex.real_smul]

end CoelestisTest.Response
