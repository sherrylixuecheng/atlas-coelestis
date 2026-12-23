import Coelestis.CondensedMatter.IsingMajoranaFactorization
import ToMathlib.Analysis.InnerProductSpace.SingularValues

/-!
# CD-23 · Open-chain Ising energies from a real singular value decomposition

AxQMLib's singular vectors provide the right basis and the left orthonormal
frame on the support of the singular values. Mathlib extends the left
frame to a basis, so the decomposition includes zero frequencies.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators InnerProductSpace

namespace Coelestis.CondensedMatter

/-- Real entrywise singular-value factorization, including rank-deficient matrices. -/
theorem ising_real_coefficient_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let σ := fun j : Fin n => A.toEuclideanLin.singularValues j.val
    ∃ U V : Matrix (Fin n) (Fin n) ℝ,
      (∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0) ∧
      (∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0) ∧
      ∀ i k, A i k = ∑ j, σ j * (U i j * V k j) := by
  classical
  let X := EuclideanSpace ℝ (Fin n)
  let T : X →ₗ[ℝ] X := A.toEuclideanLin
  let e : Fin n ≃ Fin (Module.finrank ℝ X) := finCongr finrank_euclideanSpace_fin.symm
  let vl := fun j => T.svdLeft (e j)
  let vr : OrthonormalBasis (Fin n) ℝ X := T.svdRight.reindex e.symm
  let S : Set (Fin n) := {j | T.singularValues j.val ≠ 0}
  have hvl : Orthonormal ℝ (S.domRestrict vl) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪T.svdLeft (e i.val), T.svdLeft (e j.val)⟫_ℝ = _
    have hi : T.singularValues (e i.val).val ≠ 0 := by
      rw [show (e i.val).val = i.val.val from finCongr_apply_coe _ _]
      exact i.property
    rw [T.inner_svdLeft_svdLeft_full]
    have heq : e i.val = e j.val ↔ i = j :=
      e.injective.eq_iff.trans Subtype.val_injective.eq_iff
    simp [hi, heq]
  obtain ⟨ul, hul⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ X = Fintype.card (Fin n) by simp [X]) hvl
  have hvr (j : Fin n) : vr j = T.svdRight (e j) := by
    simp [vr, OrthonormalBasis.reindex_apply]
  have horth (B : OrthonormalBasis (Fin n) ℝ X) (j k : Fin n) :
      (∑ i, B j i * B k i) = if j = k then 1 else 0 := by
    have hij := (orthonormal_iff_ite.mp B.orthonormal) j k
    change (∑ i, ⟪B j i, B k i⟫_ℝ) = _ at hij
    simpa only [Real.inner_apply] using hij
  refine ⟨fun i j => ul j i, fun i j => vr j i, horth ul, horth vr, ?_⟩
  intro i k
  let f := fun j : Fin (Module.finrank ℝ X) =>
    T.singularValues j.val * (T.svdLeft j i * T.svdRight j k)
  have hcoord (v : X) :
      ⟪v, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = v k := by
    rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  have happ : T (EuclideanSpace.single k (1 : ℝ)) i = A i k := by
    change A.toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) i = _
    rw [Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single_one] <;> rfl
  calc
    _ = ∑ j, f j := by
      have hh := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) i)
        (T.svd_apply (EuclideanSpace.single k (1 : ℝ)))
      simp only [map_sum, map_smul, hcoord, smul_eq_mul] at hh
      change T (EuclideanSpace.single k (1 : ℝ)) i =
        ∑ j, T.singularValues j.val * (T.svdRight j k * T.svdLeft j i) at hh
      rw [happ] at hh
      exact hh.trans (Finset.sum_congr rfl fun j _ => by
        change _ = T.singularValues j.val * (T.svdLeft j i * T.svdRight j k)
        rw [mul_comm (T.svdRight j k)])
    _ = ∑ j, f (e j) := (Equiv.sum_comp e f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (e j).val = j.val := finCongr_apply_coe _ _
      change T.singularValues (e j).val * (T.svdLeft (e j) i * T.svdRight (e j) k) =
        T.singularValues j.val * (ul j i * vr j k)
      rw [he, hvr]
      by_cases hj : T.singularValues j.val = 0
      · simp [hj]
      · rw [hul j hj] <;> rfl

/-- The real coefficients of the ordered left/right Majorana products. -/
noncomputable def isingOpenChainCoefficients {n : ℕ} (h : Fin n → ℝ)
    (J : Fin (n - 1) → ℝ) (left right : Fin (n - 1) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => (if i = k then -h i else 0) +
    ∑ b, if i = right b ∧ k = left b then J b else 0

/-- The exact spectrum and characteristic polynomial of the finite open chain. -/
theorem ising_open_chain_spectrum {n : ℕ} (h : Fin n → ℝ) (J : Fin (n - 1) → ℝ)
    (left right : Fin (n - 1) → Fin n) (hNext : ∀ b, (right b).val = (left b).val + 1)
    (E : ℂ) :
    let A := isingOpenChainCoefficients h J left right
    let ω := fun j : Fin n => (A.toEuclideanLin.singularValues j.val : ℂ)
    let H := (∑ i, (h i : ℂ) • Fermionic.pauliZ i) +
      (∑ b, (J b : ℂ) • (Fermionic.pauliX (left b) * Fermionic.pauliX (right b)))
    ((∃ x : Fermionic.FockIndex n → ℂ, x ≠ 0 ∧ H *ᵥ x = E • x) ↔
      ∃ s : Fin n → ℂ, (∀ j, s j = 1 ∨ s j = -1) ∧ E = ∑ j, ω j * s j) ∧
    H.charpoly = ∏ a : Fin n → Fin 2, (Polynomial.X -
      Polynomial.C (∑ j, ω j * isingModeSign (a j))) := by
  let A := isingOpenChainCoefficients h J left right
  let ω := fun j : Fin n => (A.toEuclideanLin.singularValues j.val : ℂ)
  let H := (∑ i, (h i : ℂ) • Fermionic.pauliZ i) +
    (∑ b, (J b : ℂ) • (Fermionic.pauliX (left b) * Fermionic.pauliX (right b)))
  let Ac : Matrix (Fin n) (Fin n) ℂ := fun i k => (A i k : ℂ)
  have hAc : Ac = (fun i k => (if i = k then -(h i : ℂ) else 0) +
      ∑ b, if i = right b ∧ k = left b then (J b : ℂ) else 0) := by
    funext i k
    simp only [Ac, A, isingOpenChainCoefficients, Complex.ofReal_add, Complex.ofReal_sum]
    rw [apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
  have hH : isingMixedMajorana Ac = H := by
    rw [hAc]
    exact ising_open_chain_mixed_majorana (fun i => (h i : ℂ))
      (fun b => (J b : ℂ)) left right hNext
  obtain ⟨U, V, hU, hV, hA⟩ := ising_real_coefficient_factorization A
  let Uc : Matrix (Fin n) (Fin n) ℂ := fun i j => (U i j : ℂ)
  let Vc : Matrix (Fin n) (Fin n) ℂ := fun i j => (V i j : ℂ)
  have hUc : ∀ j k, ∑ i, Uc i j * Uc i k = if j = k then 1 else 0 := by
    intro j k
    by_cases hjk : j = k <;>
      simpa [Uc, hjk, Complex.ofReal_sum] using congrArg Complex.ofReal (hU j k)
  have hVc : ∀ j k, ∑ i, Vc i j * Vc i k = if j = k then 1 else 0 := by
    intro j k
    by_cases hjk : j = k <;>
      simpa [Vc, hjk, Complex.ofReal_sum] using congrArg Complex.ofReal (hV j k)
  have hf (i k : Fin n) : Ac i k = ∑ j, ω j * (Uc i j * Vc k j) := by
    simpa [Ac, Uc, Vc, ω, Complex.ofReal_sum] using congrArg Complex.ofReal (hA i k)
  exact ⟨by simpa only [hH, H] using ising_mixed_majorana_spectrum Ac Uc Vc ω hUc hVc hf E,
    by simpa only [hH, H] using ising_mixed_majorana_charpoly Ac Uc Vc ω hUc hVc hf⟩

end Coelestis.CondensedMatter
