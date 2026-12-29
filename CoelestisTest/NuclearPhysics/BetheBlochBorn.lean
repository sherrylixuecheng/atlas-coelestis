import Coelestis.NuclearPhysics.BetheBlochBorn

/-!
# Tests for NP-20.6–NP-20.8 · soft Bethe loss from the first-Born oscillator response

Known answers: on `V = ℝ` with `v = 1`, `m = 1/2`, the least recoil energy for `E = 3` is `9`
(attained at `q = 3`); the Born response of one level with `w = 1`, `E = 1`, dipole form factor
`Q`, `P = 2`, `m = 1`, `v = 1` and cutoff `1` is `ln 2` (`∫_{1/2}^{1} dQ/Q`); the kernel spin term
with `P = 2`, `β = 1`, `W = 4`, cutoff `2` is `-1/2`.
Witness: two levels with weights `1/2, 1/2`, energies `1, 2`, `v = 1`, `m = 2` (so
`2m‖v‖² = 4`), `γ² = 2`, cutoff `1`, `W = 2`, `β = 1/2`, kinematic lower limits and exact dipole
form factors satisfy every hypothesis of the combined theorem.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics

open scoped RealInnerProductSpace

/-- Known answer: `E²/(2m‖v‖²) = 9/(2 · (1/2) · 1) = 9`. -/
example : IsLeast {Q : ℝ | ∃ q : ℝ, ⟪q, (1 : ℝ)⟫ = 3 ∧ Q = ‖q‖ ^ 2 / (2 * (1 / 2))} 9 := by
  have h := bethe_min_recoil_isLeast (1 : ℝ) (1 / 2) 3 one_ne_zero (by norm_num)
  norm_num at h ⊢

/-- Known answer: the single-level dipole Born response below cutoff `1` is `ln 2`. -/
example :
    betheBornSoftLoss 2 1 (fun _ : Unit => 1) (fun _ => 1 / 2) (fun _ Q => Q) = Real.log 2 := by
  have hMin : ∀ _ : Unit, IsLeast {Q : ℝ | ∃ q : ℝ, ⟪q, (1 : ℝ)⟫ = 1 ∧ Q = ‖q‖ ^ 2 / (2 * 1)}
      (1 / 2) := fun _ => by
    have h := bethe_min_recoil_isLeast (1 : ℝ) 1 1 one_ne_zero one_pos
    norm_num at h ⊢
  rw [bethe_born_soft_loss_eq_longitudinal (fun _ : Unit => 1) (fun _ => 1) (fun _ => 1 / 2)
      (fun _ Q => Q) (1 : ℝ) 2 1 1 (fun _ => one_pos) one_ne_zero one_pos one_pos hMin
      (fun _ Q _ => by simp),
    bethe_longitudinal_soft_eq 2 _ 1 (fun _ : Unit => 1) (fun _ => 1) (fun _ => one_pos)
      (by norm_num) one_pos]
  norm_num

/-- Known answer: `∫₀² T (kernel − Rutherford) dT = -(P/2) β² c/W = -1/2`. -/
example :
    (∫ T in (0 : ℝ)..2, T * (betheHardTransfer 2 1 4 T - 2 / 2 / T ^ 2)) = -1 / 2 := by
  rw [bethe_soft_spin_of_kernel 2 1 4 2 (by norm_num)]
  unfold betheSoftSpinCorrection
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Witness: two levels; every hypothesis of the combined theorem holds. -/
example :
    (betheBornSoftLoss (betheMassPrefactor 1 1 1 1 (1 / 2)) 1
          (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1)
          (fun i : Fin 2 => (((i : ℕ) : ℝ) + 1) ^ 2 / (2 * 2 * ‖(1 : ℝ)‖ ^ 2))
          (fun i Q => (1 / 2 : ℝ) * Q / (((i : ℕ) : ℝ) + 1)) +
        betheMassPrefactor 1 1 1 1 (1 / 2) / 2 * (Real.log 2 - (1 / 2) ^ 2) +
        ∫ T in (0 : ℝ)..1,
          T * (betheHardTransfer (betheMassPrefactor 1 1 1 1 (1 / 2)) (1 / 2) 2 T -
            betheMassPrefactor 1 1 1 1 (1 / 2) / 2 / T ^ 2)) +
      (∫ T in (1 : ℝ)..2,
        T * betheHardTransfer (betheMassPrefactor 1 1 1 1 (1 / 2)) (1 / 2) 2 T) =
      betheMassPrefactor 1 1 1 1 (1 / 2) *
        (Real.log (2 * 2 * ‖(1 : ℝ)‖ ^ 2 * 2 * 2 /
          betheMeanExcitation (fun _ : Fin 2 => (1 / 2 : ℝ))
            (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) ^ 2) / 2 - (1 / 2) ^ 2) :=
  bethe_bloch_mass_stopping_of_born_dipole (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1)
    (fun i : Fin 2 => (((i : ℕ) : ℝ) + 1) ^ 2 / (2 * 2 * ‖(1 : ℝ)‖ ^ 2))
    (fun i Q => (1 / 2 : ℝ) * Q / (((i : ℕ) : ℝ) + 1)) (1 : ℝ) 1 1 1 1 (1 / 2) 2 2 2 1
    (by norm_num [Fin.sum_univ_two]) (fun i => by positivity) one_ne_zero (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun i => bethe_min_recoil_isLeast (1 : ℝ) 2 _ one_ne_zero (by norm_num))
    (fun _ _ _ => rfl)
