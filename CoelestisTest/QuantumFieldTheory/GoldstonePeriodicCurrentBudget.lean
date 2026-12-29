import Coelestis.QuantumFieldTheory.GoldstonePeriodicCurrentBudget

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

private def periodTwoShift : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def periodTwoCharacter (x : Bool) : ℂ := if x then -1 else 1

/-- The alternating unit character on the two-site circle is its own unit
Fourier coefficient, and the forward difference has symbol −2. -/
example :
    goldstonePeriodicFourier periodTwoCharacter
      (fun x => periodTwoCharacter (periodTwoShift x) - periodTwoCharacter x) = -2 := by
  have h := goldstone_periodic_current_fourier_divergence periodTwoShift periodTwoCharacter
    periodTwoCharacter 1 (-1) (fun x => by cases x <;> simp [periodTwoShift, periodTwoCharacter])
  rw [show goldstonePeriodicFourier periodTwoCharacter periodTwoCharacter = 1 by
    norm_num [goldstonePeriodicFourier, Fintype.sum_bool, periodTwoCharacter]] at h
  calc
    _ = (-1 : ℂ) - 1 := by simpa only [one_mul, mul_one] using h
    _ = _ := by norm_num

private noncomputable def periodicTestMomentum : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (0 : Fin 3) 1

private noncomputable def periodicTestExcess (n : ℕ) (_ : Unit) : ℝ≥0 :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

/-- The alternating mode at momentum of norm one is an exact conserved
two-site current. Its lattice symbol converges to one from above. -/
example : ∃ ν : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 3)),
    1 ≤ (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 3))).real {(1, periodicTestMomentum)} := by
  have hpNorm : ‖periodicTestMomentum‖ = 1 := by
    rw [periodicTestMomentum, EuclideanSpace.norm_eq]
    simp
  have hpNe : periodicTestMomentum ≠ 0 := by
    intro he
    simp [he] at hpNorm
  let c (n : ℕ) : ℂ := ((-((periodicTestExcess n () : ℝ) + 1) / 2 : ℝ) : ℂ)
  have hSymbol :
      Tendsto (fun n => ‖c n * ((-1 : ℂ) - 1) - (‖periodicTestMomentum‖ : ℂ)‖)
        atTop (𝓝 0) := by
    have hEq (n : ℕ) : c n * ((-1 : ℂ) - 1) - (‖periodicTestMomentum‖ : ℂ) =
        ((periodicTestExcess n () : ℝ) : ℂ) := by
      dsimp only [c]
      rw [hpNorm]
      push_cast
      ring
    have hNonneg (n : ℕ) : 0 ≤ (periodicTestExcess n () : ℝ) := (periodicTestExcess n ()).property
    simp_rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hNonneg _)]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hMoment : ∀ᶠ n in atTop, (∑ i, (periodicTestExcess n i : ℝ) * ‖(1 : ℂ)‖ ^ 2) ≤ 1 := by
    apply Eventually.of_forall
    intro n
    simp only [Fintype.sum_unique, norm_one, one_pow, mul_one]
    change 1 / ((n : ℝ) + 1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨_, ν, _, _, _, hAtom⟩ := goldstone_null_atom_of_periodic_current
    (ι := fun _ => Unit) (X := fun _ => Bool)
    (fun _ => periodicTestMomentum) periodicTestMomentum tendsto_const_nhds hpNe
    periodicTestExcess (fun _ _ => 1) (fun _ _ => 1)
    (fun _ => periodTwoShift) (fun _ => periodTwoCharacter) c (fun _ => -1)
    (fun _ _ => periodTwoCharacter) (fun _ _ => periodTwoCharacter) (fun _ _ _ => 0)
    (fun _ => ∅) (fun _ _ => 0) (b := 1) (K := 1) (M := 1) (C := 1) (D := 0)
    zero_lt_one zero_lt_one (fun n i => by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity)
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => by simp) hMoment
    (fun _ x => by cases x <;> simp [periodTwoCharacter])
    (fun _ x => by cases x <;> simp [periodTwoCharacter, periodTwoShift])
    (fun _ _ x => by cases x <;> simp [periodTwoCharacter])
    (fun _ _ _ => le_rfl)
    (fun n i x => by
      cases i
      cases x <;> simp [hpNorm, c, periodTwoCharacter, periodTwoShift] <;> ring)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ hx => (Finset.notMem_empty _ hx).elim)
    (Eventually.of_forall fun _ => by simp)
    (by simp)
    hSymbol
  exact ⟨ν, by simpa [hpNorm] using hAtom⟩

end Coelestis.QuantumFieldTheory
