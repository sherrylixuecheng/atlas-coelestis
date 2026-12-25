import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Isolobal fragment replacement in a frontier-orbital model (IC-10)

Hoffmann's analogy compares the number, symmetry, shape, approximate energies
and occupancy of frontier orbitals. This is a conditional one-electron model
with finite real orthonormal orbital bases and a diagonal fragment block.
A bijection pairs the frontier orbitals. Matching symmetry labels and
occupations are assumed independently of the energy comparison. For a fixed
environment, assume exact equality of the paired fragment-to-environment
couplings after choosing compatible orbital phases. This is the model's
coupling assumption on the orbital shapes and symmetry. The environment
block is held fixed. Each paired orbital energy may differ by at most δ.

In the same trial state transported along the pairing, the coupling terms
cancel. The change of the energy expectation is bounded by δ times the
frontier weight. On a normalized state that weight is at most one. This
model does not infer orbital matching from electron counts or predict
molecular stability, geometries or reaction rates. The last section replaces
exact coupling equality by a coupling-error bound ε and adds the resulting
perturbation term to the energy estimate.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open scoped BigOperators

/-- The real one-electron expectation before normalization. The environment
matrix is physically symmetric; its unchanged contribution cancels even
without that hypothesis. The two off-diagonal blocks are transposes. -/
def frontierQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (energy : ι → ℝ) (coupling : ι → κ → ℝ) (environment : κ → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  (∑ i, energy i * x i ^ 2) +
    2 * (∑ i, ∑ j, x i * coupling i j * y j) +
    (∑ j, ∑ k, y j * environment j k * y k)

/-- Replacement preserves the number of modeled frontier electrons in each
symmetry class. With the matched couplings, the one-electron quadratic form
changes by at most the maximum frontier energy error times the trial state's
frontier weight. -/
theorem isolobal_replacement {ι ι' κ S : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq S]
    (pair : ι ≃ ι') (energy : ι → ℝ) (energy' : ι' → ℝ)
    (symmetry : ι → S) (symmetry' : ι' → S) (occupation : ι → Fin 3)
    (occupation' : ι' → Fin 3) (coupling : ι → κ → ℝ) (coupling' : ι' → κ → ℝ)
    (environment : κ → κ → ℝ) (δ : ℝ)
    (hSymmetry : ∀ i, symmetry i = symmetry' (pair i))
    (hOccupation : ∀ i, occupation i = occupation' (pair i))
    (hCoupling : ∀ i j, coupling i j = coupling' (pair i) j)
    (hEnergy : ∀ i, |energy i - energy' (pair i)| ≤ δ)
    (x : ι → ℝ) (y : κ → ℝ) :
    (∀ s : S, (∑ i, if symmetry i = s then (occupation i).val else 0) =
      (∑ i, if symmetry' i = s then (occupation' i).val else 0)) ∧
    |frontierQuadratic energy coupling environment x y -
      frontierQuadratic energy' coupling' environment (x ∘ pair.symm) y| ≤
      δ * ∑ i, x i ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro s
    exact Fintype.sum_equiv pair _ _ (fun i => by rw [hSymmetry i, hOccupation i])
  have hReplace :
      frontierQuadratic energy coupling environment x y -
        frontierQuadratic energy' coupling' environment (x ∘ pair.symm) y =
        ∑ i, (energy i - energy' (pair i)) * x i ^ 2 := by
    unfold frontierQuadratic
    rw [← pair.sum_comp (fun i => energy' i * (x ∘ pair.symm) i ^ 2)]
    rw [← pair.sum_comp (fun i => ∑ j, (x ∘ pair.symm) i * coupling' i j * y j)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, ← hCoupling, sub_mul,
      Finset.sum_sub_distrib]
    ring
  rw [hReplace, Finset.mul_sum]
  calc
    _ ≤ ∑ i, |(energy i - energy' (pair i)) * x i ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, δ * x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
      exact mul_le_mul_of_nonneg_right (hEnergy i) (sq_nonneg (x i))

end Coelestis.Inorganic

/-!
## Replacement with approximately matched couplings

Here the paired fragment-to-environment couplings may differ by at most `ε` instead of being
exactly equal (`hCoupling` above), a quantitative version of "similar shape". In the same
one-electron model the transported trial state gives the difference
`Σ (eᵢ − e'ᵢ) xᵢ² + 2 Σᵢⱼ xᵢ (cᵢⱼ − c'ᵢⱼ) yⱼ`, and the triangle inequality bounds the change of
the energy expectation by `δ Σ xᵢ² + 2 ε (Σ |xᵢ|)(Σ |yⱼ|)`
(`isolobal_replacement_of_coupling_error`); for `ε = 0` this is the bound of IC-10.1. Added by
Claude Opus 5.5 medium (built and verified as `Inorganic.IC10IsolobalCouplingError`, merged into
this module on 2026-12-25).
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open scoped BigOperators

/-- **Isolobal replacement with a coupling error.** With energy errors at most `δ` and coupling
errors at most `ε`, symmetry occupations are preserved and the one-electron quadratic form
changes by at most `δ Σ xᵢ² + 2 ε (Σ |xᵢ|)(Σ |yⱼ|)`. -/
theorem isolobal_replacement_of_coupling_error {ι ι' κ S : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq S]
    (pair : ι ≃ ι') (energy : ι → ℝ) (energy' : ι' → ℝ)
    (symmetry : ι → S) (symmetry' : ι' → S) (occupation : ι → Fin 3)
    (occupation' : ι' → Fin 3) (coupling : ι → κ → ℝ) (coupling' : ι' → κ → ℝ)
    (environment : κ → κ → ℝ) (δ ε : ℝ)
    (hSymmetry : ∀ i, symmetry i = symmetry' (pair i))
    (hOccupation : ∀ i, occupation i = occupation' (pair i))
    (hCouplingError : ∀ i j, |coupling i j - coupling' (pair i) j| ≤ ε)
    (hEnergy : ∀ i, |energy i - energy' (pair i)| ≤ δ)
    (x : ι → ℝ) (y : κ → ℝ) :
    (∀ s : S, (∑ i, if symmetry i = s then (occupation i).val else 0) =
      (∑ i, if symmetry' i = s then (occupation' i).val else 0)) ∧
    |frontierQuadratic energy coupling environment x y -
      frontierQuadratic energy' coupling' environment (x ∘ pair.symm) y| ≤
      δ * ∑ i, x i ^ 2 + 2 * ε * ((∑ i, |x i|) * ∑ j, |y j|) := by
  refine ⟨?_, ?_⟩
  · intro s
    exact Fintype.sum_equiv pair _ _ (fun i => by rw [hSymmetry i, hOccupation i])
  have hReplace :
      frontierQuadratic energy coupling environment x y -
        frontierQuadratic energy' coupling' environment (x ∘ pair.symm) y =
        (∑ i, (energy i - energy' (pair i)) * x i ^ 2) +
          2 * ∑ i, ∑ j, x i * (coupling i j - coupling' (pair i) j) * y j := by
    unfold frontierQuadratic
    rw [← pair.sum_comp (fun i => energy' i * (x ∘ pair.symm) i ^ 2)]
    rw [← pair.sum_comp (fun i => ∑ j, (x ∘ pair.symm) i * coupling' i j * y j)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have hEnergyTerm : |∑ i, (energy i - energy' (pair i)) * x i ^ 2| ≤ δ * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, |(energy i - energy' (pair i)) * x i ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, δ * x i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
        exact mul_le_mul_of_nonneg_right (hEnergy i) (sq_nonneg (x i))
  have hCouplingTerm :
      |∑ i, ∑ j, x i * (coupling i j - coupling' (pair i) j) * y j| ≤
        ε * ((∑ i, |x i|) * ∑ j, |y j|) := by
    calc
      _ ≤ ∑ i, |∑ j, x i * (coupling i j - coupling' (pair i) j) * y j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i * (coupling i j - coupling' (pair i) j) * y j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ε * (|x i| * |y j|) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul]
        calc
          |x i| * |coupling i j - coupling' (pair i) j| * |y j| =
              |coupling i j - coupling' (pair i) j| * (|x i| * |y j|) := by ring
          _ ≤ ε * (|x i| * |y j|) :=
            mul_le_mul_of_nonneg_right (hCouplingError i j)
              (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (y j)))
      _ = ε * ((∑ i, |x i|) * ∑ j, |y j|) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
  have hTwo : (0 : ℝ) ≤ 2 := by norm_num
  rw [hReplace]
  calc
    _ ≤ |∑ i, (energy i - energy' (pair i)) * x i ^ 2| +
          |2 * ∑ i, ∑ j, x i * (coupling i j - coupling' (pair i) j) * y j| :=
      abs_add_le _ _
    _ ≤ δ * ∑ i, x i ^ 2 + 2 * (ε * ((∑ i, |x i|) * ∑ j, |y j|)) := by
      rw [abs_mul, abs_of_nonneg hTwo]
      exact add_le_add hEnergyTerm (mul_le_mul_of_nonneg_left hCouplingTerm hTwo)
    _ = _ := by ring

end Coelestis.Inorganic
