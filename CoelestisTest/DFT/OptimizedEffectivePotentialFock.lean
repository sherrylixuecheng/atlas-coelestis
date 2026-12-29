import Coelestis.DFT.OptimizedEffectivePotentialFock

/-! # Exchange-only OEP from the Hartree–Fock energy: witness and known answers (DF-20.5)

* Witness for DF-20.5: two lattice sites, `H₀ = 0`, `U = 0`, `v = (0, 1)`, occupied orbital
  `e₀` with energy `v'(0)` for every nearby potential `v'`, and virtual orbital `e₁` with energy
  `1`. The branch is constant, orthonormal and complete, the energy is constant, so every
  hypothesis holds together.
* Known answer: for a single occupied orbital the Hartree and exchange terms cancel exactly
  (no self-interaction), so the energy is the one-body expectation `⟨φ, H₀ φ⟩`.
* Known answer: for the hopping matrix `[[0, 1], [1, 0]]` and the unnormalized orbital `(1, 1)`,
  the energy is `2` for every interaction `U`. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

private def e₀ : Fin 2 → ℝ := ![1, 0]
private def e₁ : Fin 2 → ℝ := ![0, 1]
private def v₀ : Fin 2 → ℝ := ![0, 1]

/-- All hypotheses of DF-20.5 hold together for the two-site constant branch. -/
example : ∀ x : Fin 2,
    ∑ y, oepKernel (fun (_ : Fin 1) (_ : Fin 1) x => e₀ x * e₁ x) (fun _ => v₀ 0) (fun _ => 1)
        x y * v₀ y =
      oepExchangeSource (fun (_ : Fin 1) (_ : Fin 1) x => e₀ x * e₁ x) (fun _ => v₀ 0)
        (fun _ => 1) (oepHxElement (fun _ _ => 0) (fun _ => e₀) fun _ => e₁) x :=
  oep_equation_of_fockEnergy (S := Fin 2) (O := Fin 1) (A := Fin 1)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => rfl) v₀ (fun _ => e₁) (fun _ => 1)
    (fun a x => by fin_cases x <;> simp [e₁, v₀])
    (fun _ _ => e₀) (fun v' _ => v' 0) (fun _ _ _ => 0) (fun w _ => w 0)
    (fun w => Filter.Eventually.of_forall fun t i x => by fin_cases x <;> simp [e₀])
    (fun w => Filter.Eventually.of_forall fun t i j => by
      fin_cases i; fin_cases j; simp [e₀, Fin.sum_univ_two])
    (fun x y => by fin_cases x <;> fin_cases y <;> simp [e₀, e₁])
    (fun _ _ _ => hasDerivAt_const _ _)
    (fun w _ => by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (v₀ 0)
      simpa using this)
    isLocalMin_const
    (fun _ _ => by simp [v₀])

/-- A single occupied orbital has no Hartree–exchange self-interaction. -/
theorem fockEnergy_single_orbital {S : Type*} [Fintype S] (H₀ U : S → S → ℝ)
    (φ : Fin 1 → S → ℝ) :
    oepFockEnergy H₀ U φ = ∑ x, φ 0 x * ∑ y, H₀ x y * φ 0 y := by
  simp [oepFockEnergy, oepDensityMatrix]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  ring

/-- Known answer on the two-site hopping model. -/
example (U : Fin 2 → Fin 2 → ℝ) :
    oepFockEnergy (fun x y : Fin 2 => if x = y then 0 else 1) U
      (fun (_ : Fin 1) => ![1, 1]) = 2 := by
  rw [fockEnergy_single_orbital]
  simp [Fin.sum_univ_two]
  norm_num

end CoelestisTest.DFT
