import Coelestis.ManyBody.FermionicCARCanonical

/-!
# MB-19 · Fermionic Bloch–Messiah decomposition by singular sectors

For a finite square CAR pair, an SVD supplies the two outer unitary
changes. One additional change of the left unitary absorbs the anomalous
zero-sector unitary without altering the normal diagonal. The resulting
anomalous block is identity on that sector, zero on the unit sector,
and a direct sum of canonical skew pairs in orthonormal coordinates
on each interior singular-value fiber.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix InnerProductSpace
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fermionic_absorb_zero_sector
    (p : ι → ℝ) (W : Matrix ι ι ℂ) (hp : ∀ i, 0 ≤ p i)
    (hn : Matrix.diagonal (fun i => (p i : ℂ)) * Matrix.diagonal (fun i => (p i : ℂ)) +
      W * Wᴴ = 1)
    (hs : Matrix.diagonal (fun i => (p i : ℂ)) * Wᵀ +
      W * Matrix.diagonal (fun i => (p i : ℂ)) = 0) :
    ∃ Q : Matrix.unitaryGroup ι ℂ,
      Q.valᴴ * Matrix.diagonal (fun i => (p i : ℂ)) = Matrix.diagonal (fun i => (p i : ℂ)) ∧
      ∀ i j, p i = 0 → (Q.valᴴ * W) i j = (1 : Matrix ι ι ℂ) i j := by
  classical
  let d : ι → ℂ := fun i => p i
  let z : ι → ℂ := fun i => if p i = 0 then 1 else 0
  let n : ι → ℂ := fun i => if p i = 0 then 0 else 1
  let D := Matrix.diagonal d
  let Z := Matrix.diagonal z
  let N := Matrix.diagonal n
  let Q := W * Z + N
  obtain ⟨hsep, _, hgram⟩ := fermionic_pairing_diagonal_sectors p W hp hn hs
  have hZ : Zᴴ = Z := by
    rw [show Z = Matrix.diagonal z from rfl, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : p i = 0 <;> simp [z, hi]
  have hN : Nᴴ = N := by
    rw [show N = Matrix.diagonal n from rfl, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : p i = 0 <;> simp [n, hi]
  have hQ : Qᴴ = Z * Wᴴ + N := by
    simp only [Q, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hZ, hN]
  have hZD : Z * D = 0 := by
    simp only [Z, D, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : p i = 0 <;> simp [Matrix.diagonal_apply, z, d, hi]
  have hND : N * D = D := by
    simp only [N, D, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : p i = 0 <;> simp [Matrix.diagonal_apply, n, d, hi]
  have hZZ : Z * Z = Z := by
    simp only [Z, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : p i = 0 <;> simp [Matrix.diagonal_apply, z, hi]
  have hNN : N * N = N := by
    simp only [N, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : p i = 0 <;> simp [Matrix.diagonal_apply, n, hi]
  have hZN : Z + N = 1 := by
    ext i j
    by_cases hi : p i = 0 <;>
      simp [Z, N, Matrix.diagonal_apply, Matrix.one_apply, z, n, hi]
  have hZWD : Z * Wᴴ * D = 0 := by
    ext i j
    change (Matrix.diagonal z * Wᴴ * Matrix.diagonal d) i j = 0
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    by_cases hi : p i = 0
    · by_cases hj : p j = 0
      · simp [d, hj]
      · simp [hsep j i (by rwa [hi])]
    · simp [z, hi]
  have hNWZ : N * (W * Z) = 0 := by
    ext i j
    change (Matrix.diagonal n * (W * Matrix.diagonal z)) i j = 0
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : p i = 0
    · simp [n, hi]
    · by_cases hj : p j = 0
      · simp [hsep i j (by rwa [hj])]
      · simp [z, hj]
  have hZWtN : Z * Wᴴ * N = 0 := by
    simpa only [Matrix.conjTranspose_mul, hN, hZ, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hNWZ
  have hZW : Z * (Wᴴ * W) = Z := by
    have heq : W * Wᴴ = 1 - D * D := eq_sub_of_add_eq ((add_comm _ _).trans hn)
    rw [hgram, heq, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hZD,
      Matrix.zero_mul, sub_zero]
  have hQW : Qᴴ * W = Z + N * W := by
    rw [hQ, Matrix.add_mul, Matrix.mul_assoc Z, hZW]
  have hQQ : Qᴴ * Q = 1 := by
    rw [hQ, show Q = W * Z + N from rfl, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, hZWtN, hNWZ, hNN,
      ← Matrix.mul_assoc (Z * Wᴴ) W Z, Matrix.mul_assoc Z Wᴴ W,
      hZW, hZZ, add_zero, zero_add, hZN]
  let P : Matrix.unitaryGroup ι ℂ := ⟨Q, hQQ, mul_eq_one_comm.mp hQQ⟩
  refine ⟨P, ?_, ?_⟩
  · change Qᴴ * D = D
    rw [hQ, Matrix.add_mul, hZWD, hND, zero_add]
  · intro i j hi
    change (Qᴴ * W) i j = _
    rw [hQW, Matrix.add_apply]
    change (Matrix.diagonal z) i j + (Matrix.diagonal n * W) i j = _
    rw [Matrix.diagonal_mul]
    simp [Matrix.diagonal_apply, Matrix.one_apply, z, n, hi]

/-- The two unitaries put an arbitrary finite CAR pair into orthogonal
singular sectors. The zero singular sector is exactly the identity
anomalous block, and every interior sector is covered by scalar multiples
of the displayed two-mode skew block. -/
theorem fermionic_bloch_messiah_assembly (U V : Matrix ι ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    ∃ (L R : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ),
      U = L.val * Matrix.diagonal (fun i => (p i : ℂ)) * R.valᴴ ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      let W := L.valᴴ * V * (R.valᴴ)ᵀ
      V = L.val * W * R.valᵀ ∧
      (∀ i j, p i ≠ p j → W i j = 0) ∧
      (∀ i j, p i = 0 → W i j = (1 : Matrix ι ι ℂ) i j) ∧
      ∀ a : ℝ,
        let κ := {i : ι // p i = a}
        let B : Matrix κ κ ℂ := W.submatrix Subtype.val Subtype.val
        (a = 1 → B = 0) ∧
        (0 < a → a < 1 →
          ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ κ)),
            ∀ (i j : Fin k) (s t : Fin 2),
              ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
                if i = j then (Real.sqrt (1 - a ^ 2) : ℂ) *
                  (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) s t else 0) := by
  classical
  obtain ⟨L, R, p, hD, hpos, _⟩ := fermionic_car_canonical_sectors U V hn hp
  let D := Matrix.diagonal (fun i => (p i : ℂ))
  let W := L.valᴴ * V * (R.valᴴ)ᵀ
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hDh : Dᴴ = D := by
    simp [D, Matrix.diagonal_conjTranspose]
  have h := fermionic_rotate_car U V L R hn hp
  change (L.valᴴ * U * R.val) * (L.valᴴ * U * R.val)ᴴ + W * Wᴴ = 1 ∧
    (L.valᴴ * U * R.val) * Wᵀ + W * (L.valᴴ * U * R.val)ᵀ = 0 at h
  change L.valᴴ * U * R.val = D at hD
  rw [hD, hDh, hDt] at h
  obtain ⟨Q, hQD, hQ0⟩ := fermionic_absorb_zero_sector p W hpos h.1 h.2
  let L' := L * Q
  have hL' : L'.valᴴ = Q.valᴴ * L.valᴴ := Matrix.conjTranspose_mul _ _
  have hD' : L'.valᴴ * U * R.val = D := by
    rw [hL', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (L.valᴴ), hD, hQD]
  let W' := L'.valᴴ * V * (R.valᴴ)ᵀ
  have hW' : W' = Q.valᴴ * W := by
    dsimp only [W', W]
    rw [hL']
    simp only [Matrix.mul_assoc]
  have h' := fermionic_rotate_car U V L' R hn hp
  change (L'.valᴴ * U * R.val) * (L'.valᴴ * U * R.val)ᴴ + W' * W'ᴴ = 1 ∧
    (L'.valᴴ * U * R.val) * W'ᵀ + W' * (L'.valᴴ * U * R.val)ᵀ = 0 at h'
  rw [hD', hDh, hDt] at h'
  obtain ⟨hUpper, hSep, hFib⟩ := fermionic_diagonal_canonical_sectors p W' hpos h'.1 h'.2
  have hLL : L'.val * L'.valᴴ = 1 := L'.property.2
  have hRR : R.val * R.valᴴ = 1 := R.property.2
  have hFactor : U = L'.val * D * R.valᴴ := by
    rw [← hD', ← Matrix.mul_assoc L'.val (L'.valᴴ * U), ← Matrix.mul_assoc L'.val L'.valᴴ,
      hLL, Matrix.one_mul, Matrix.mul_assoc U R.val R.valᴴ, hRR, Matrix.mul_one]
  have hR : (R.valᴴ)ᵀ * R.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, hRR, Matrix.transpose_one]
  have hFactorV : V = L'.val * W' * R.valᵀ := by
    dsimp only [W']
    rw [← Matrix.mul_assoc L'.val (L'.valᴴ * V), ← Matrix.mul_assoc L'.val L'.valᴴ,
      hLL, Matrix.one_mul, Matrix.mul_assoc V (R.valᴴ)ᵀ R.valᵀ, hR, Matrix.mul_one]
  refine ⟨L', R, p, hFactor, fun i => ⟨hpos i, hUpper i⟩, hFactorV, hSep, ?_, ?_⟩
  · change ∀ i j, p i = 0 → W' i j = (1 : Matrix ι ι ℂ) i j
    rw [hW']
    exact hQ0
  · intro a
    exact ⟨(hFib a).2.1, (hFib a).2.2⟩

end Coelestis.ManyBody
