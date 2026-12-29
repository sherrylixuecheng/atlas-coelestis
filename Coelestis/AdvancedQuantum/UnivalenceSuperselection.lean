import QFT.Wightman.Framework.Axioms
import Math.Lorentz.Polar.PrincipalSquareRoot

/-!
# QA-06 · Univalence selection rule for mixed field content

Setting: a Poincaré-covariant Wightman family whose field components may have different spin
parities. The central element acts by a diagonal matrix with entries `sign a`.

`wightman_eq_zero_of_univalence_ne_one`: a distribution whose components have total sign
`∏ sign (α i) ≠ 1` vanishes. The case where all signs coincide is the odd-point rule for
half-integer
spin. No locality or spectrum condition is used.

Proof idea: apply covariance to the pair `(-1, 0)`, which acts trivially on spacetime.

Catalogue id QA-06. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition

/-- **QA-06 · Univalence selection rule.** -/
theorem wightman_eq_zero_of_univalence_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (hCov : PoincareCovariant R W)
    (sign : ι → ℂ) (hParity : R.σ ((-1 : SL2C), (-1 : SL2C)) = Matrix.diagonal sign)
    (n : ℕ) (α : Fin n → ι) (hSign : ∏ i, sign (α i) ≠ 1) : W n α = 0 := by
  have hConj : sl2c_conj (-1 : SL2C) = -1 := by
    rw [sl2c_conj_neg, sl2c_conj_one]
  have hLorentz : lorentzOfSL2C (-1 : SL2C) = 1 := by
    rw [← lorentzOfSL2C_one]
    unfold lorentzOfSL2C
    rw [hConj, sl2c_conj_one, spinorPhi_neg_neg]
  ext f
  have hCovariance := hCov n 0 (-1 : SL2C) f f
    (fun x => by simp [poincareAct, hLorentz]) α
  rw [HolomorphicLorentzRep.rep_apply, hConj, hParity] at hCovariance
  have hOther (β : Fin n → ι) (hβα : β ≠ α) :
      (∏ i, Matrix.diagonal sign (α i) (β i)) * W n β f = 0 := by
    have hSome : ∃ i, α i ≠ β i := by
      by_contra! h
      exact hβα (funext h).symm
    obtain ⟨i, hi⟩ := hSome
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne sign hi), zero_mul]
  have hCollapse :
      (∑ β : Fin n → ι, (∏ i, Matrix.diagonal sign (α i) (β i)) * W n β f) =
        (∏ i, sign (α i)) * W n α f := by
    rw [Finset.sum_eq_single α]
    · simp
    · exact fun β _ hβα => hOther β hβα
    · simp
  rw [hCollapse] at hCovariance
  have hZero : ((∏ i, sign (α i)) - 1) * W n α f = 0 := by
    rw [sub_mul, one_mul, ← hCovariance, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hSign)

end Coelestis.AdvancedQuantum
