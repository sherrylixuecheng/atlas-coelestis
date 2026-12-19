import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Coelestis.ManyBody.FermionicDiagonalCanonicalSectors

/-!
# MB-19 · Fermionic pairing sectors from arbitrary CAR matrices

Apply QuantumInfo's square complex SVD to the normal block, including its
kernel. The anomalous block transforms by the conjugate of the right basis.
Transport both CAR identities and obtain all paired bases simultaneously.
The output uses the orthogonal direct sum indexed by singular values, not
a chosen global ordering of the pairs. On the zero fiber the anomalous
unitary may be absorbed by changing the left basis alone.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix InnerProductSpace
namespace Coelestis.ManyBody
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary left and right basis changes preserve both CAR equations when
the anomalous block uses the conjugated right basis. -/
theorem fermionic_rotate_car (U V : Matrix ι ι ℂ) (L R : Matrix.unitaryGroup ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    let D := L.valᴴ * U * R.val
    let B := L.valᴴ * V * (R.valᴴ)ᵀ
    D * Dᴴ + B * Bᴴ = 1 ∧ D * Bᵀ + B * Dᵀ = 0 := by
  have hr : R.val * R.valᴴ = 1 := R.property.2
  have hl : L.valᴴ * L.val = 1 := L.property.1
  have hrt : (R.valᴴ)ᵀ * R.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, hr, Matrix.transpose_one]
  have hc : ((R.valᴴ)ᵀ)ᴴ = R.valᵀ := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have cancel (A B C D E : Matrix ι ι ℂ) (h : B * C = 1) :
      (L.valᴴ * A * B) * (C * (D * E)) = L.valᴴ * (A * D) * E := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B C, h, Matrix.one_mul]
  dsimp only
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hc]
    rw [cancel U _ _ _ _ hr, cancel V _ _ _ _ hrt,
      ← Matrix.add_mul, ← Matrix.mul_add, hn, Matrix.mul_one, hl]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [cancel U _ _ _ _ hr, cancel V _ _ _ _ hrt,
      ← Matrix.add_mul, ← Matrix.mul_add, hp, Matrix.mul_zero, Matrix.zero_mul]

/-- Arbitrary finite CAR pair: two unitary basis changes, nonnegative normal
diagonal and canonical anomalous pairs in each interior singular fiber. -/
theorem fermionic_car_canonical_sectors (U V : Matrix ι ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    ∃ (L R : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ),
      L.valᴴ * U * R.val = Matrix.diagonal (fun i => (p i : ℂ)) ∧
      (∀ i, 0 ≤ p i) ∧
      let W := L.valᴴ * V * (R.valᴴ)ᵀ
      (∀ i, p i ≤ 1) ∧ (∀ i j, p i ≠ p j → W i j = 0) ∧
      ∀ a : ℝ,
        let κ := {i : ι // p i = a}
        let B : Matrix κ κ ℂ := W.submatrix Subtype.val Subtype.val
        (a = 0 → Bᴴ * B = 1) ∧ (a = 1 → B = 0) ∧
        (0 < a → a < 1 →
          ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ κ)),
            ∀ (i j : Fin k) (s t : Fin 2),
              ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
                if i = j then (Real.sqrt (1 - a ^ 2) : ℂ) *
                  (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) s t else 0) := by
  classical
  have hh : (Uᴴ * U).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self U.conjTranspose
  let p := fun i => Real.sqrt (hh.eigenvalues i)
  let D := Matrix.diagonal (fun i => (p i : ℂ))
  obtain ⟨L,R,hsvd⟩ := Matrix.exists_svd_sqrt_eigenvalues U
  change U = L.val * D * R.valᴴ at hsvd
  have hl : L.valᴴ * L.val = 1 := L.property.1
  have hr : R.valᴴ * R.val = 1 := R.property.1
  have he : L.valᴴ * U * R.val = D := by
    rw [hsvd, Matrix.mul_assoc L.valᴴ _ R.val, Matrix.mul_assoc _ R.valᴴ R.val, hr,
      Matrix.mul_one, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  have hd : Dᴴ = D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    simp
  have ht : Dᵀ = D := Matrix.diagonal_transpose _
  have h := fermionic_rotate_car U V L R hn hp
  dsimp only at h
  rw [he, hd, ht] at h
  have hpos (i : ι) : 0 ≤ p i := Real.sqrt_nonneg _
  exact ⟨L, R, p, he, hpos, fermionic_diagonal_canonical_sectors p _ hpos h.1 h.2⟩

end Coelestis.ManyBody
