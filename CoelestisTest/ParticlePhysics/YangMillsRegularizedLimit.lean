import Coelestis.ParticlePhysics.YangMillsRegularizedLimit

/-!
# Tests for PP-13: regularised mode sums, Cartan reduction and matching

Witnesses that the hypotheses of the Cartan reduction, the simultaneous diagonalisation and the
matching equivalence can hold together, and known answers: `θ(1) ≥ 1`, the two-plane Seeley–DeWitt
value `-1/6 - 1/6 + 1/2 = 1/6` for unit fields, the diagonal density `½ · 2² = 2`, and the matching
condition at `μ = Λ` giving `1/g₀²`, the lowest torus eigenvalue `b - e` (`= 1` for `b = 1`,
`e = 0`), and a vanishing mode weight for a degenerate proper-time interval.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsRegularizedLimit

open Matrix Coelestis.ParticlePhysics

example : 1 ≤ thetaSum 1 := one_le_thetaSum one_pos

/-- Unit fields in both planes and unit spin coupling: `-1/6 - 1/6 + 1/2 = 1/6`. -/
example : seeleyDeWittA2 (twoPlaneCurvature (k := 1) (fun _ => 1) (fun _ => 1))
    (diagonal fun _ => ((1 : ℝ) : ℂ)) = ((1 / 6 : ℝ) : ℂ) := by
  rw [seeleyDeWittA2_twoPlane]
  norm_num

/-- A single sector with `E = 2` and no field: `½ · 4 = 2`. -/
example : seeleyDeWittA2 (fun _ _ => diagonal (fun _ : Fin 1 => (0 : ℂ))) (diagonal fun _ => 2) =
    2 := by
  rw [seeleyDeWittA2_diagonal (fun _ _ _ => 0) (fun _ => 2)]
  norm_num

/-- The hypotheses of the simultaneous diagonalisation hold for a commuting Hermitian pair. -/
example : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, star U * U = 1 ∧ U * star U = 1 ∧
    ∀ i : Bool, ∃ d : Fin 2 → ℂ,
      star U * (if i then (1 : Matrix (Fin 2) (Fin 2) ℂ) else diagonal ![1, 2]) * U = diagonal d :=
  exists_unitary_simultaneous_diag _ (fun i => by
      cases i
      · simp only [Bool.false_eq_true, ite_false]
        exact isHermitian_diagonal_of_self_adjoint _ (by ext j; fin_cases j <;> simp)
      · simp only [ite_true]; exact isHermitian_one)
    (fun i j => by cases i <;> cases j <;> simp [Commute.one_left, Commute.one_right, Commute.refl])

/-- The hypotheses of the Cartan reduction hold for the trivial background. -/
example : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, star U * U = 1 ∧ U * star U = 1 ∧
    ∃ f : Fin 4 → Fin 4 → Fin 2 → ℂ, ∃ eps : Fin 2 → ℂ,
      (∀ μ ν, star U * (0 : Matrix (Fin 2) (Fin 2) ℂ) * U = diagonal (f μ ν)) ∧
      star U * (1 : Matrix (Fin 2) (Fin 2) ℂ) * U = diagonal eps ∧
      seeleyDeWittA2 (fun _ _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) 1 =
        seeleyDeWittA2 (fun μ ν => diagonal (f μ ν)) (diagonal eps) :=
  covariantlyConstant_cartan_reduction _ _ (fun _ _ => by simp) isHermitian_one
    (fun _ _ _ _ => Commute.refl _) (fun _ _ => Commute.zero_right _)

/-- Matching at `μ = Λ` gives the bare coupling. -/
example (g₀ C Λ : ℝ) (hΛ : 0 < Λ) : effectiveInvCouplingSq g₀ Λ C Λ = 1 / g₀ ^ 2 := by
  rw [effectiveInvCouplingSq_eq_matching g₀ Λ C Λ hΛ hΛ, div_self hΛ.ne', Real.log_one]
  ring

/-- A constant coupling with `b₀ = 0` satisfies the matching condition, so the equivalence
  yields a vanishing beta function. -/
example (g₀ : ℝ) (hg₀ : 0 < g₀) : ∀ μ : ℝ, 0 < μ → μ * 0 = -0 * g₀ ^ 3 / (16 * Real.pi ^ 2) :=
  ((matching_iff_beta (fun _ => g₀) (fun _ => 0) g₀ 1 0 hg₀ one_pos (fun _ _ => hg₀)
    (fun _ _ => hasDerivAt_const _ _)).mp (fun μ _ => by ring)).2


/-- The lowest torus mode has eigenvalue `b - e`. -/
example : torusEigenvalue 1 0 1 (0, 0, 0) = 1 := by
  simp [torusEigenvalue]

/-- A degenerate proper-time interval gives zero weight. -/
example (lam T : ℝ) : modeWeight lam T T = 0 := by
  simp [modeWeight]

end CoelestisTest.ParticlePhysics.YangMillsRegularizedLimit
