import Coelestis.Response.ClosedShellTDHFDrivenWorkBound

/-! # RS-09 · Equality in the rank-weighted driven work bound

For a rank-one initial occupied projector, all ERIs equal to one and a
uniform one-body shift tI, the actual all-time trajectory attains the
bound on [0,1]. The energy change is two, the initial rank is one and
the integrated Euclidean operator norm of the one-body rate is one.
-/

set_option autoImplicit false

open Matrix Set Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace CoelestisTest.Response

open private projector_trace_rank from Coelestis.Response.ClosedShellTDHFDrivenWorkBound

private abbrev Site := Unit ⊕ Unit
private abbrev M := Matrix Site Site ℂ

private def h₀ : M := diagonal (Sum.elim (fun _ => 0) (fun _ => 2))
private def g (_ _ _ _ : Site) : ℝ := 1
private def D₀ : M := diagonal (Sum.elim (fun _ => 1) (fun _ => 0))
private noncomputable def h (t : ℝ) : M := h₀ + t • (1 : M)
private noncomputable def eri (p q r l : Site) : ℂ := g p q r l

private theorem hHermitian (t : ℝ) : (h t).IsHermitian := by
  have hh₀ : h₀.IsHermitian := by
    change h₀ᴴ = h₀
    ext p q
    cases p <;> cases q <;> simp [h₀, Matrix.conjTranspose_apply]
  change (h₀ + t • (1 : M))ᴴ = h₀ + t • (1 : M)
  rw [Matrix.conjTranspose_add, hh₀.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_trivial]

private theorem densityHermitian : D₀.IsHermitian := by
  change D₀ᴴ = D₀
  ext p q
  cases p <;> cases q <;> simp [D₀, Matrix.conjTranspose_apply]

private theorem densityIdempotent : D₀ * D₀ = D₀ := by
  ext p q
  cases p <;> cases q <;> simp [D₀, Matrix.diagonal_mul, Matrix.diagonal_apply]

private theorem densityTrace : trace D₀ = 1 := by
  norm_num [D₀, Matrix.trace, Fintype.sum_sum_type]

private theorem densityRank : D₀.rank = 1 := by
  have hRank := (projector_trace_rank D₀ densityIdempotent).symm
  rw [densityTrace] at hRank
  exact Nat.cast_injective (show (D₀.rank : ℂ) = (1 : ℕ) from hRank)

private theorem hDrive (t : ℝ) : HasDerivAt h (1 : M) t := by
  have hd := ((hasDerivAt_id t).smul_const (1 : M)).const_add h₀
  rw [one_smul] at hd
  exact hd

private theorem opNormOne :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (1 : M) = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  change ‖(1 : Site → ℂ)‖ = 1
  exact norm_one

example :
    ∃ D : ℝ → M, D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t) ∧
      |closedShellEnergy (h 1) eri (D 1) - closedShellEnergy (h 0) eri (D 0)| =
        2 * (D₀.rank : ℝ) * (∫ _u in (0 : ℝ)..1,
          @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (1 : M)) := by
  have hERI : IsRealERI g := fun _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨D, hStart, hFlow, _, _⟩ :=
    closedShellTDHF_driven_work_bound h (fun _ => (1 : M)) g D₀ hDrive continuous_const
      hHermitian hERI densityHermitian densityIdempotent
  have hWork := closedShellTDHF_energy_work_balance h (fun _ => (1 : M)) D g
    (fun _ _ _ _ => rfl) 0 1 (fun u _ => hDrive u) continuousOn_const (fun u _ => (hFlow u).1)
  have hTrace (u : ℝ) : trace (D u) = 1 := by
    rw [projector_trace_rank (D u) (hFlow u).2.2.1, (hFlow u).2.2.2, densityRank, Nat.cast_one]
  have hInt : (∫ u in (0 : ℝ)..1, (2 : ℝ) * (trace ((1 : M) * D u)).re) = 2 := by
    simp [hTrace, intervalIntegral.integral_const, smul_eq_mul]
  change closedShellEnergy (h 1) eri (D 1) - closedShellEnergy (h 0) eri (D 0) =
    (∫ u in (0 : ℝ)..1, (2 : ℝ) * (trace ((1 : M) * D u)).re) at hWork
  rw [hInt] at hWork
  refine ⟨D, hStart, fun t => (hFlow t).1, ?_⟩
  rw [hWork, densityRank, opNormOne, intervalIntegral.integral_const]
  norm_num

end CoelestisTest.Response
