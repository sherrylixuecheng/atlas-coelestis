import Coelestis.Response.ClosedShellTDHFWorkBalance
import Coelestis.Response.ClosedShellTDHFProjectorFlow

/-! # RS-09 · Nonzero work and density motion

A spatially uniform drive adds time times the identity to the one-body
matrix. With all two-electron integrals equal to one, the initial density
has lower-left velocity −i. The drive leaves this motion unchanged while
the electronic energy rises from one at rate two.
-/

set_option autoImplicit false

open Matrix Set Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace CoelestisTest.Response

private abbrev Site := Unit ⊕ Unit
private abbrev M := Matrix Site Site ℂ

private def h₀ : M := diagonal (Sum.elim (fun _ => 0) (fun _ => 2))
private def g (_ _ _ _ : Site) : ℝ := 1
private def D₀ : M := diagonal (Sum.elim (fun _ => 1) (fun _ => 0))
private noncomputable def driven (t : ℝ) : M := h₀ + t • (1 : M)
private noncomputable def eri (p q r s : Site) : ℂ := g p q r s
private noncomputable def F : M := closedShellFock h₀ eri D₀

private theorem hHermitian : h₀.IsHermitian := by
  change h₀ᴴ = h₀
  ext p q
  cases p <;> cases q <;> simp [h₀, Matrix.conjTranspose_apply]

private theorem densityHermitian : D₀.IsHermitian := by
  change D₀ᴴ = D₀
  ext p q
  cases p <;> cases q <;> simp [D₀, Matrix.conjTranspose_apply]

private theorem densityIdempotent : D₀ * D₀ = D₀ := by
  ext p q
  cases p <;> cases q <;> simp [D₀, Matrix.diagonal_mul, Matrix.diagonal_apply]

private theorem densityTrace : trace D₀ = 1 := by
  norm_num [D₀, Matrix.trace, Fintype.sum_sum_type]

private theorem fockEntry (p q : Site) : F p q = h₀ p q + 1 := by
  norm_num [F, closedShellFock, closedShellTwoElectron, eri, g, D₀, Matrix.diagonal_apply,
    Fintype.sum_sum_type]

private theorem initialEnergy : closedShellEnergy (driven 0) eri D₀ = 1 := by
  have hZero : driven 0 = h₀ := by simp [driven]
  rw [hZero]
  change (trace ((h₀ + F) * D₀)).re = 1
  norm_num [Matrix.trace, Fintype.sum_sum_type, D₀, Matrix.mul_diagonal, Matrix.add_apply,
    fockEntry, h₀]

private theorem initialMotion :
    closedShellTDHFField h₀ g D₀ (Sum.inr ()) (Sum.inl ()) = -Complex.I := by
  change ((-Complex.I) • (F * D₀ - D₀ * F)) (Sum.inr ()) (Sum.inl ()) = -Complex.I
  simp [D₀, Matrix.mul_diagonal, Matrix.diagonal_mul, fockEntry, h₀]

private theorem drivenRate (t : ℝ) : HasDerivAt driven (1 : M) t := by
  have hDeriv := (((hasDerivAt_id t).smul_const (1 : M)).const_add h₀)
  rw [one_smul] at hDeriv
  exact hDeriv

private theorem drivenField (t : ℝ) (X : M) :
    closedShellTDHFField (driven t) g X = closedShellTDHFField h₀ g X := by
  have hF : closedShellFock (driven t) eri X =
      closedShellFock h₀ eri X + t • (1 : M) := by
    simp only [driven, closedShellFock]
    abel
  change (-Complex.I) •
      (closedShellFock (driven t) eri X * X - X * closedShellFock (driven t) eri X) =
    (-Complex.I) • (closedShellFock h₀ eri X * X - X * closedShellFock h₀ eri X)
  rw [hF]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  congr 1
  abel

example :
    ∃ (D : ℝ → M) (ε : ℝ), 0 < ε ∧ D 0 = D₀ ∧
      (∀ t ∈ Ico 0 ε,
        HasDerivAt D (closedShellTDHFField (driven t) g (D t)) t ∧
        HasDerivAt (fun s => closedShellEnergy (driven s) eri (D s)) 2 t ∧
        closedShellEnergy (driven t) eri (D t) = 1 + 2 * t) ∧
      HasDerivAt (fun t => D t (Sum.inr ()) (Sum.inl ())) (-Complex.I) 0 := by
  have hERI : IsRealERI g := fun _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨D, ε, hε, hStart, hFlow, _⟩ :=
    closedShellTDHF_local_projector_flow h₀ g D₀ hHermitian hERI densityHermitian densityIdempotent
  have hZero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hDriven (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
      HasDerivAt D (closedShellTDHFField (driven s) g (D s)) s := by
    rw [drivenField]
    exact (hFlow s hs).1
  have hPower (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
      (2 : ℝ) * (trace ((1 : M) * D s)).re = 2 := by
    rw [one_mul, (hFlow s hs).2.2.2, densityTrace, Complex.one_re, mul_one]
  refine ⟨D, ε, hε, hStart, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Ioo (-ε) ε := ⟨(neg_neg_of_pos hε).trans_le ht.1, ht.2⟩
    refine ⟨hDriven t ht', ?_, ?_⟩
    · have hr := closedShellTDHF_energy_work_rate driven (fun _ => (1 : M)) D g
        (fun _ _ _ _ => rfl) t (drivenRate t) (hDriven t ht')
      rw [hPower t ht'] at hr
      exact hr
    · have hSubset : uIcc (0 : ℝ) t ⊆ Ioo (-ε) ε := by
        rw [uIcc_of_le ht.1]
        exact fun s hs => ⟨(neg_neg_of_pos hε).trans_le hs.1, hs.2.trans_lt ht.2⟩
      have hWork := closedShellTDHF_energy_work_balance driven (fun _ => (1 : M)) D g
        (fun _ _ _ _ => rfl) 0 t (fun s _ => drivenRate s) continuousOn_const
        (fun s hs => hDriven s (hSubset hs))
      have hIntegral :
          (∫ s in (0 : ℝ)..t, (2 : ℝ) * (trace ((1 : M) * D s)).re) = 2 * t := by
        rw [intervalIntegral.integral_congr (g := fun _ => (2 : ℝ))
          (fun s hs => hPower s (hSubset hs)), intervalIntegral.integral_const]
        simp [smul_eq_mul, mul_comm]
      change closedShellEnergy (driven t) eri (D t) - closedShellEnergy (driven 0) eri (D 0) =
        (∫ s in (0 : ℝ)..t, (2 : ℝ) * (trace ((1 : M) * D s)).re) at hWork
      rw [hStart, initialEnergy, hIntegral] at hWork
      linarith
  · let ev : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => X (Sum.inr ()) (Sum.inl ())
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hDeriv := ev.hasFDerivAt.comp_hasDerivAt 0 (hFlow 0 hZero).1
    change HasDerivAt (fun t => D t (Sum.inr ()) (Sum.inl ()))
      (closedShellTDHFField h₀ g (D 0) (Sum.inr ()) (Sum.inl ())) 0 at hDeriv
    rwa [hStart, initialMotion] at hDeriv

end CoelestisTest.Response
