import Coelestis.ManyBody.FiniteCARHilbertMultiplicity

/-! Finite-mode Hilbert representations include the standard one-mode
Pauli operators, and their matrix coefficients act on actual Hilbert vectors. -/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

private abbrev OneModeHilbert := EuclideanSpace ℂ (FockIndex 1)

private noncomputable def oneMode (a : MajoranaIndex 1) :
    OneModeHilbert →L[ℂ] OneModeHilbert :=
  (majorana a).toEuclideanLin.toContinuousLinearMap

example :
    (∀ a, star (oneMode a) = oneMode a) ∧
    (∀ a, oneMode a * oneMode a = 1) ∧
    (∀ a b, a ≠ b → oneMode a * oneMode b = -(oneMode b * oneMode a)) := by
  constructor
  · intro a
    rw [ContinuousLinearMap.star_eq_adjoint, oneMode,
      ← LinearMap.adjoint_toContinuousLinearMap,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, majorana_conjTranspose]
  constructor
  · intro a
    have hs := congrArg (Matrix.toLpLinAlgEquiv (R := ℂ) (n := FockIndex 1) 2)
      (majorana_mul_self a)
    rw [map_mul, map_one] at hs
    exact ContinuousLinearMap.coe_injective hs
  · intro a b hab
    have hs := congrArg (Matrix.toLpLinAlgEquiv (R := ℂ) (n := FockIndex 1) 2)
      (majorana_mul_comm_of_ne hab.symm)
    rw [map_mul, map_neg, map_mul] at hs
    exact ContinuousLinearMap.coe_injective hs

example (x : OneModeHilbert) (s : FockIndex 1) :
    (oneMode (Sum.inl 0) x) s = x (flip 0 s) := by
  change (∑ t, majorana (Sum.inl (0 : Fin 1)) s t * x t) = x (flip 0 s)
  have hEntry (t : FockIndex 1) :
      majorana (Sum.inl (0 : Fin 1)) s t = if flip 0 s = t then 1 else 0 := by
    rw [majorana, jwString_eq_diagonal, Matrix.diagonal_mul, pauliX, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, flipPerm_apply]
    by_cases h : flip 0 s = t <;> simp [h, stringSign]
  simp_rw [hEntry, ite_mul, one_mul, zero_mul]
  simp

end Coelestis.ManyBody
