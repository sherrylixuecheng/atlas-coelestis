import Coelestis.Response.ClosedShellTDHFEnergyConservation

/-! # RS-09 · Constant electronic energy with interacting density motion

All real spatial two-electron integrals equal one. The initial occupied
site has electronic energy one. The actual local TDHF solution moves,
with initial lower-left derivative −i, while its electronic energy remains one.
-/

set_option autoImplicit false

open Matrix Set Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace CoelestisTest.Response

private abbrev Site := Unit ⊕ Unit
private abbrev M := Matrix Site Site ℂ

private def h : M := diagonal (Sum.elim (fun _ => 0) (fun _ => 2))
private def g (_ _ _ _ : Site) : ℝ := 1
private def D₀ : M := diagonal (Sum.elim (fun _ => 1) (fun _ => 0))
private noncomputable def F : M := closedShellFock h (fun p q r s => (g p q r s : ℂ)) D₀

private theorem hHermitian : h.IsHermitian := by
  change hᴴ = h
  ext p q
  cases p <;> cases q <;> simp [h, Matrix.conjTranspose_apply]

private theorem densityHermitian : D₀.IsHermitian := by
  change D₀ᴴ = D₀
  ext p q
  cases p <;> cases q <;> simp [D₀, Matrix.conjTranspose_apply]

private theorem densityIdempotent : D₀ * D₀ = D₀ := by
  ext p q
  cases p <;> cases q <;>
    simp [D₀, Matrix.diagonal_mul, Matrix.diagonal_apply]

private theorem fockEntry (p q : Site) : F p q = h p q + 1 := by
  norm_num [F, closedShellFock, closedShellTwoElectron, g, D₀, Matrix.diagonal_apply,
    Fintype.sum_sum_type]

private theorem haveInitialEnergy :
    closedShellEnergy h (fun p q r s => (g p q r s : ℂ)) D₀ = 1 := by
  change (trace ((h + F) * D₀)).re = 1
  norm_num [Matrix.trace, Fintype.sum_sum_type, D₀, Matrix.mul_diagonal, Matrix.add_apply,
    fockEntry, h]

private theorem haveInitialMotion :
    closedShellTDHFField h g D₀ (Sum.inr ()) (Sum.inl ()) = -Complex.I := by
  change ((-Complex.I) • (F * D₀ - D₀ * F)) (Sum.inr ()) (Sum.inl ()) = -Complex.I
  simp [D₀, Matrix.mul_diagonal, Matrix.diagonal_mul, fockEntry, h]

example :
    ∃ (D : ℝ → M) (ε : ℝ), 0 < ε ∧ D 0 = D₀ ∧
      (∀ t ∈ Ioo (-ε) ε,
        HasDerivAt D (closedShellTDHFField h g (D t)) t ∧
        closedShellEnergy h (fun p q r s => (g p q r s : ℂ)) (D t) = 1) ∧
      HasDerivAt (fun t => D t (Sum.inr ()) (Sum.inl ())) (-Complex.I) 0 := by
  have hERI : IsRealERI g := fun _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨D, ε, hε, hStart, hFlow, _⟩ :=
    closedShellTDHF_local_projector_flow h g D₀ hHermitian hERI densityHermitian densityIdempotent
  have hZero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hConserve := closedShellTDHF_energy_conserved h g (fun _ _ _ _ => rfl) D
    (Ioo (-ε) ε) isOpen_Ioo isPreconnected_Ioo (fun t ht => (hFlow t ht).1) hZero
  refine ⟨D, ε, hε, hStart, ?_, ?_⟩
  · intro t ht
    refine ⟨(hFlow t ht).1, ?_⟩
    rw [hConserve t ht, hStart, haveInitialEnergy]
  · let ev : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => X (Sum.inr ()) (Sum.inl ())
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hDeriv := ev.hasFDerivAt.comp_hasDerivAt 0 (hFlow 0 hZero).1
    change HasDerivAt (fun t => D t (Sum.inr ()) (Sum.inl ()))
      (closedShellTDHFField h g (D 0) (Sum.inr ()) (Sum.inl ())) 0 at hDeriv
    rwa [hStart, haveInitialMotion] at hDeriv

end CoelestisTest.Response
