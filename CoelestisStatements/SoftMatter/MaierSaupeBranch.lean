import CoelestisStatements.SoftMatter.MaierSaupeStationarity

/-!
# Equal stationary branches in a two-node Maier–Saupe quadrature (PS-14)

Use the two extrema of P₂ with weights chosen to give zero isotropic mean.
At coupling (8/3) log 2, the zero and positive order parameters 0 and 1/2
are stationary and have the same free energy. The positive branch exchanges
the two normalized weights. The exact equality in this finite quadrature
does not assert global optimality or continuum coexistence.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Weights for the two angular nodes with zero isotropic order. -/
noncomputable def maierSaupeTwoWeights (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 3 else 2 / 3

/-- P₂ evaluated at the poles and the equator. -/
noncomputable def maierSaupeTwoNodes (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -(1 / 2)

/-- Two distinct stationary order parameters with the same free energy. -/
theorem maierSaupe_twoNode_equal_stationary_energy :
    let a : ℝ := 8 * Real.log 2 / 3
    let F := maierSaupeEnergy maierSaupeTwoWeights maierSaupeTwoNodes a
    deriv F 0 = 0 ∧ deriv F (1 / 2) = 0 ∧ F 0 = F (1 / 2) := by
  let x : ℝ := Real.log 2 / 3
  dsimp only
  rw [show 8 * Real.log 2 / 3 = 8 * x by dsimp [x]; ring]
  have hx : 0 < x := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ha : 0 < 8 * x := by positivity
  have hw : ∀ i, 0 < maierSaupeTwoWeights i := by
    intro i
    unfold maierSaupeTwoWeights
    split <;> norm_num
  have hthree : Real.exp (3 * x) = 2 := by
    rw [show 3 * x = Real.log 2 by dsimp [x]; ring, Real.exp_log (by norm_num)]
  have hplus : Real.exp (4 * x) = 4 * Real.exp (-2 * x) := by
    rw [show 4 * x = (3 * x + 3 * x) + (-2 * x) by ring,
      Real.exp_add, Real.exp_add (3 * x), hthree]
    norm_num
  have hbase : Real.exp x = 2 * Real.exp (-2 * x) := by
    calc
      Real.exp x = Real.exp (3 * x + (-2 * x)) := congrArg Real.exp (by ring)
      _ = _ := by rw [Real.exp_add, hthree]
  have hz0 : maierSaupePartition maierSaupeTwoWeights maierSaupeTwoNodes (8 * x) 0 = 1 := by
    norm_num [maierSaupePartition, maierSaupeTwoWeights, maierSaupeTwoNodes, Fin.sum_univ_two]
  have hz1 : maierSaupePartition maierSaupeTwoWeights maierSaupeTwoNodes (8 * x) (1 / 2) =
      Real.exp x := by
    rw [maierSaupePartition, Fin.sum_univ_two]
    change (1 / 3) * Real.exp (8 * x * (1 / 2) * 1) +
      (2 / 3) * Real.exp (8 * x * (1 / 2) * (-(1 / 2))) = Real.exp x
    rw [show 8 * x * (1 / 2) * 1 = 4 * x by ring,
      show 8 * x * (1 / 2) * (-(1 / 2)) = -2 * x by ring, hplus, hbase]
    ring
  refine ⟨(maierSaupe_stationary_iff _ _ _ _ hw ha).mpr ?_,
    (maierSaupe_stationary_iff _ _ _ _ hw ha).mpr ?_, ?_⟩
  · rw [maierSaupeMean, hz0]
    norm_num [maierSaupeTwoWeights, maierSaupeTwoNodes, Fin.sum_univ_two]
  · rw [maierSaupeMean, hz1, eq_div_iff (Real.exp_ne_zero x)]
    rw [Fin.sum_univ_two]
    change (1 / 2) * Real.exp x =
      1 * ((1 / 3) * Real.exp (8 * x * (1 / 2) * 1)) +
        (-(1 / 2)) * ((2 / 3) * Real.exp (8 * x * (1 / 2) * (-(1 / 2))))
    rw [show 8 * x * (1 / 2) * 1 = 4 * x by ring,
      show 8 * x * (1 / 2) * (-(1 / 2)) = -2 * x by ring, hplus, hbase]
    ring
  · simp only [maierSaupeEnergy, hz0, hz1, Real.log_one, Real.log_exp]
    ring

end Coelestis.SoftMatter
