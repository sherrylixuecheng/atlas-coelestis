import Coelestis.Elasticity.BurgersPeriodicCircuits

/-! EA-53 tests: lattice-valued closure of a periodic displacement circuit.

The first example is the degenerate case `L = ⊥` with a constant path. The others use
`E = ℝ`, `L = ℤ`, `r = 1/2` and the circuit `q n = n/3 mod ℤ`, which closes after three
steps of `1/3` with nonzero Burgers closure `1 ∈ ℤ`. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example (m : ℕ) : ∃ u : ℕ → ℝ,
    u 0 = (0 : ℝ) ∧ (∀ n, (u n : ℝ ⧸ (⊥ : AddSubgroup ℝ)) = 0) ∧
    (∀ n, ∃! e : ℝ, ‖e‖ < 1 ∧
      (e : ℝ ⧸ (⊥ : AddSubgroup ℝ)) = 0 ∧ e = u (n + 1) - u n) ∧
    u m - 0 ∈ (⊥ : AddSubgroup ℝ) := by
  simpa using burgers_periodic_circuit_lift (⊥ : AddSubgroup ℝ) 1
    (fun a ha hn => (hn (by simpa using ha)).elim) (fun _ => 0) m rfl 0
    (by simp) (fun _ => ⟨0, by simp⟩)

/-- The integer lattice in `ℝ`. -/
private noncomputable def zLattice : AddSubgroup ℝ := AddSubgroup.zmultiples 1

private lemma zLattice_sep (a : ℝ) (ha : a ∈ zLattice) (hne : a ≠ 0) :
    2 * (1 / 2 : ℝ) ≤ ‖a‖ := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hne
  rw [zsmul_eq_mul, mul_one, Real.norm_eq_abs]
  have hInt : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  have hReal : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hInt
  linarith

/-- The sampled circuit `n/3 mod ℤ`. -/
private noncomputable def thirdCircuit (n : ℕ) : ℝ ⧸ zLattice := ((n : ℝ) / 3 : ℝ)

private lemma thirdCircuit_step (n : ℕ) :
    ((1 / 3 : ℝ) : ℝ ⧸ zLattice) = thirdCircuit (n + 1) - thirdCircuit n := by
  rw [thirdCircuit, thirdCircuit, ← QuotientAddGroup.mk_sub]
  congr 1
  push_cast
  ring

private lemma thirdCircuit_closed : thirdCircuit 3 = thirdCircuit 0 := by
  rw [thirdCircuit, thirdCircuit, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, ?_⟩
  norm_num

/-- Uniqueness of short representatives: the only representative of `1/3 mod ℤ` shorter
than `1/2` is `1/3` itself. -/
example (v : ℝ) (hv : ‖v‖ < 1 / 2)
    (hClass : (v : ℝ ⧸ zLattice) = ((1 / 3 : ℝ) : ℝ ⧸ zLattice)) : v = 1 / 3 :=
  burgers_short_representative_unique zLattice (1 / 2) zLattice_sep hv
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num) hClass

/-- Non-vacuity witness with nonzero closure: the lift of the three-step circuit starting at
`0` ends at the lattice vector `1`, so the Burgers closure is the unit lattice vector. -/
example : ∃ lift : ℕ → ℝ, lift 0 = 0 ∧ lift 3 - 0 ∈ zLattice ∧ lift 3 - 0 = 1 := by
  have hThird : ‖(1 / 3 : ℝ)‖ < 1 / 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨lift, h0, hq, hStep, hL⟩ := burgers_periodic_circuit_lift zLattice (1 / 2)
    zLattice_sep thirdCircuit 3 thirdCircuit_closed 0 (by simp [thirdCircuit])
    (fun n => ⟨1 / 3, hThird, thirdCircuit_step n⟩)
  have hInc : ∀ n, lift (n + 1) - lift n = 1 / 3 := fun n => by
    obtain ⟨e, ⟨he1, he2, he3⟩, _⟩ := hStep n
    rw [← he3]
    exact burgers_short_representative_unique zLattice (1 / 2) zLattice_sep he1 hThird
      (by rw [he2, thirdCircuit_step n])
  refine ⟨lift, h0, hL, ?_⟩
  have h1 := hInc 0
  have h2 := hInc 1
  have h3 := hInc 2
  rw [h0] at h1
  norm_num at h1 h2 h3 ⊢
  linarith

end Coelestis.Elasticity
