import Coelestis.AMOPhysics.OrbitalDipole

/-!
# Checks for the one-electron orbital electric-dipole rule

The trivial initial orbital module admits the rank-one map sending a tensor component
to the same component in the final orbital module, times the initial scalar. This model
checks the hypotheses, a nonzero matched coefficient, and a vanishing mismatched one.
-/

set_option autoImplicit false

namespace CoelestisTest.AMOPhysics

open Coelestis.AMOPhysics PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.StandardSl2Module

private noncomputable def sToP :
    StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ (2 * 0) →ₗ[ℂ]
      StandardSl2Module ℂ (2 * 1) :=
  ((LinearMap.lsmul ℂ (StandardSl2Module ℂ 2)).comp (LinearMap.proj 0)).flip

private theorem sToP_apply (x : StandardSl2Module ℂ 2) (y : StandardSl2Module ℂ 0) :
    sToP x y = y 0 • x := rfl

private theorem sToP_rankOne : IsTensorOperator sToP := by
  constructor
  · intro x
    ext y k
    simp [sToP_apply, ρE]
    split_ifs <;> ring
  · intro x
    ext y k
    simp [sToP_apply, ρF]
  · intro x
    ext y k
    simp [sToP_apply, ρH]
    ring

private theorem sToP_odd : ((-1 : ℂ) ^ (1 : ℕ)) • sToP =
    (-1 : ℂ) • (((-1 : ℂ) ^ (0 : ℕ)) • sToP) := by simp

private theorem sToP_qOne : sToP (vNat 2 0) (vNat 0 0) 0 = 1 := by
  simp [sToP_apply, vNat_apply]

-- The covariance and odd inversion hypotheses coexist with a nonzero s → p coefficient.
example :
    (1 : ℕ) = 0 + 1 ∨ (0 : ℕ) = 1 + 1 :=
  (orbitalDipole_selection_rule (l := 0) (l' := 1) sToP_rankOne sToP_odd 0 0 0
    (by
      change sToP (vNat 2 0) (vNat 0 0) 0 ≠ 0
      rw [sToP_qOne]
      exact one_ne_zero)).1

-- The same q = +1 component has zero amplitude to the p state with m' = 0.
example : sToP (vNat 2 0) (vNat 0 0) 1 = 0 := by
  by_contra hCoeff
  have hWeight :=
    (orbitalDipole_selection_rule (l := 0) (l' := 1) sToP_rankOne sToP_odd 0 0 1 hCoeff).2.1
  norm_num at hWeight

-- The triangle and weight rules alone allow this p → p coefficient.
example {T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ 2 →ₗ[ℂ]
    StandardSl2Module ℂ 2} (hRankOne : IsTensorOperator T)
    (hOdd : (-1 : ℂ) • T = (-1 : ℂ) • ((-1 : ℂ) • T)) :
    T (vNat 2 1) (vNat 2 1) 1 = 0 := by
  by_contra hCoeff
  have hOrbital := (orbitalDipole_selection_rule (l := 1) (l' := 1)
    hRankOne (by simpa using hOdd) 1 1 1 hCoeff).1
  omega

end CoelestisTest.AMOPhysics
