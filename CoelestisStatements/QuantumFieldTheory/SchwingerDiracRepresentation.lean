import Physlib.Relativity.Fermions.Dirac.GammaMatrices
import CoelestisStatements.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib.Tactic

/-!
# QF-03 · Physlib Dirac representation of the Schwinger contraction

The abstract four-dimensional gamma sandwich specializes to Physlib's
chiral-basis Clifford multiplication. The Clifford anticommutators and
coordinate resolutions are proved from the Minkowski frame, rather than
assumed for the contracted numerator. Loop integration and charge
renormalization remain separate.
-/

set_option autoImplicit false

open Fermion Fermion.Dirac
open scoped Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Lorentz-frame labels used by the concrete Dirac representation. -/
abbrev schwingerFrame : Fin 4 ≃ Fin 1 ⊕ Fin 3 :=
  (finSumFinEquiv (m := 1) (n := 3)).symm

/-- Lower-index gamma basis of the metric-weighted sandwich. -/
noncomputable def schwingerFrameGamma (i : Fin 4) : Module.End ℂ Dirac :=
  gammaMatrix (Lorentz.Vector.basis (schwingerFrame i))

/-- Diagonal metric signs in the concrete gamma sandwich. -/
noncomputable def schwingerFrameMetric (i : Fin 4) : ℝ :=
  minkowskiMatrix (schwingerFrame i) (schwingerFrame i)

/-- The abstract contraction becomes a concrete identity for three
Dirac slashes on the actual chiral spinor representation. -/
theorem schwinger_dirac_representation_contraction
    (p q k : Lorentz.Vector) (m x y : ℝ) :
    let P := gammaMatrix p
    let Q := gammaMatrix q
    let G := gammaMatrix k
    qedGammaSandwich schwingerFrameMetric schwingerFrameGamma
      ((((1 - x) • P - y • Q) + m • (1 : Module.End ℂ Dirac)) * G *
        (((1 - y) • Q - x • P) + m • (1 : Module.End ℂ Dirac))) =
      schwingerContractedNumerator P Q G ⟪k, p⟫ₘ ⟪k, q⟫ₘ m x y := by
  let c (v : Lorentz.Vector) (i : Fin 4) := ⟪Lorentz.Vector.basis (schwingerFrame i), v⟫ₘ
  have hCoord (v : Lorentz.Vector) :
      ∑ i, (schwingerFrameMetric i * c v i) • schwingerFrameGamma i = gammaMatrix v := by
    unfold schwingerFrameMetric schwingerFrameGamma c
    rw [Equiv.sum_comp schwingerFrame (fun j =>
      (minkowskiMatrix j j * ⟪Lorentz.Vector.basis j, v⟫ₘ) • gammaMatrix (Lorentz.Vector.basis j))]
    conv_rhs => rw [← Lorentz.Vector.basis.sum_repr v]
    simp only [map_sum, map_smul, Lorentz.Vector.basis_repr_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Lorentz.Vector.minkowskiProduct_basis_left,
      ← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]
  have hUnit : qedGammaSandwich schwingerFrameMetric schwingerFrameGamma (1 : Module.End ℂ Dirac) =
      (4 : ℝ) • (1 : Module.End ℂ Dirac) := by
    unfold qedGammaSandwich schwingerFrameMetric schwingerFrameGamma
    rw [Equiv.sum_comp schwingerFrame (fun j =>
      minkowskiMatrix j j • (gammaMatrix (Lorentz.Vector.basis j) * 1 *
        gammaMatrix (Lorentz.Vector.basis j)))]
    have hSingle (i : Fin 1 ⊕ Fin 3) :
        minkowskiMatrix i i • (gammaMatrix (Lorentz.Vector.basis i) * 1 *
          gammaMatrix (Lorentz.Vector.basis i)) = (1 : Module.End ℂ Dirac) := by
      rw [mul_one, gammaMatrix_mul_self, Lorentz.Vector.minkowskiProduct_basis_left,
        smul_smul, ← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]
      simp [Lorentz.Vector.basis_apply]
    simp only [hSingle, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul (R := ℝ) 4 (1 : Module.End ℂ Dirac)).symm
  exact schwinger_raw_gamma_contraction schwingerFrameMetric schwingerFrameGamma
    (gammaMatrix p) (gammaMatrix q) (gammaMatrix k) (c p) (c q) (c k)
    ⟪k, p⟫ₘ ⟪k, q⟫ₘ m x y hUnit
    (fun i => gammaMatrix_anticomm _ p) (fun i => gammaMatrix_anticomm _ q)
    (fun i => gammaMatrix_anticomm _ k) (hCoord p) (hCoord q) (hCoord k)
    (gammaMatrix_anticomm k p) (gammaMatrix_anticomm k q)

/-- The frame has four diagonal Minkowski directions. -/
theorem schwinger_frame_metric_zero_sum :
    ∑ i : Fin 4, schwingerFrameMetric i = -2 := by
  norm_num [schwingerFrameMetric, minkowskiMatrix.as_diagonal, schwingerFrame,
    finSumFinEquiv, Fin.sum_univ_succ, Fin.addCases]

end Coelestis.QuantumFieldTheory
