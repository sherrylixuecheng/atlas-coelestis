import Coelestis.ManyBody.FermionicSingularSectors
import Coelestis.ManyBody.FermionicPairedBasis

/-!
# MB-19 · Canonical blocks of a fermionic pairing with diagonal normal part

Apply the sector separation theorem to the CAR. Restrict the Gram identity
to each normal singular-value fiber. The zero fiber has a unitary anomalous
block, the unit fiber has zero anomalous block, and each interior fiber has
an anomalous block with an orthonormal basis of two-dimensional pairs of size
√(1−p²). The conclusion covers all occupied fibers at once. The initial
left/right singular-value change of basis is outside the diagonal setting.
-/

set_option autoImplicit false
open Matrix WithLp
open scoped ComplexConjugate InnerProductSpace Matrix
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fermionic_skew_conj_smul (c : ℂ) (B : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    fermionicSkewConj (c • B) x = c • fermionicSkewConj B x := by
  apply WithLp.ofLp_injective 2
  change (c • B) *ᵥ star (ofLp x) = c • (B *ᵥ star (ofLp x))
  exact Matrix.smul_mulVec c B _

open scoped ComplexOrder in
/-- Diagonal normal CAR determine all anomalous singular-value blocks.
The off-diagonal fibers vanish, and interior fibers admit the complete
skew-pair form. -/
theorem fermionic_diagonal_canonical_sectors
    (p : ι → ℝ) (V : Matrix ι ι ℂ) (hp : ∀ i, 0 ≤ p i)
    (hNormal : Matrix.diagonal (fun i => (p i : ℂ)) *
      Matrix.diagonal (fun i => (p i : ℂ)) + V * Vᴴ = 1)
    (hPair : Matrix.diagonal (fun i => (p i : ℂ)) * Vᵀ +
      V * Matrix.diagonal (fun i => (p i : ℂ)) = 0) :
    (∀ i, p i ≤ 1) ∧ (∀ i j, p i ≠ p j → V i j = 0) ∧
    ∀ a : ℝ,
      let κ := {i : ι // p i = a}
      let B : Matrix κ κ ℂ := V.submatrix Subtype.val Subtype.val
      (a = 0 → Bᴴ * B = 1) ∧ (a = 1 → B = 0) ∧
      (0 < a → a < 1 →
        ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ κ)),
          ∀ (i j : Fin k) (s t : Fin 2),
            ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
              if i = j then (Real.sqrt (1 - a ^ 2) : ℂ) *
                (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) s t else 0) := by
  classical
  obtain ⟨hSep, hSkew, hGram⟩ := fermionic_pairing_diagonal_sectors p V hp hNormal hPair
  have hBound (i : ι) : p i ≤ 1 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => (A i i).re) hNormal
    simp only [Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at h
    have hpos : 0 ≤ ((V * Vᴴ) i i).re := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun j _ => by
        change 0 ≤ (V i j * conj (V i j)).re
        rw [Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < p i + 1 by linarith)]
  refine ⟨hBound, hSep, ?_⟩
  intro a
  let κ := {i : ι // p i = a}
  let B : Matrix κ κ ℂ := V.submatrix Subtype.val Subtype.val
  have hBgram : Bᴴ * B = ((1 - a ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) := by
    ext i j
    have hs : (Bᴴ * B) i j = (Vᴴ * V) i.val j.val := by
      simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      calc
        (∑ k : κ, star (V k.val i.val) * V k.val j.val) =
            ∑ k ∈ Finset.univ.filter (fun k => p k = a), star (V k i.val) * V k j.val := by
          apply Finset.sum_bij (fun k _ => k.val)
          · intro k _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩
          · intro k _ l _ hkl
            exact Subtype.ext hkl
          · intro k hk
            exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩
          · intros
            rfl
        _ = _ := by
          apply Finset.sum_filter_of_ne
          intro k _ hne
          by_contra hk
          have hz : V k i.val = 0 := hSep k i.val (by simpa only [i.property] using hk)
          exact hne (by rw [hz, star_zero, zero_mul])
    rw [hs, hGram]
    have h := congrArg (fun A : Matrix ι ι ℂ => A i.val j.val) hNormal
    simp only [Matrix.diagonal_mul_diagonal, Matrix.add_apply] at h
    by_cases hij : i = j
    · subst j
      simpa [Matrix.diagonal_apply_eq, i.property, ← Complex.ofReal_pow, pow_two] using
        (eq_sub_of_add_eq ((add_comm _ _).trans h))
    · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simpa [Matrix.diagonal_apply_ne _ hij', Matrix.one_apply_ne hij', Matrix.one_apply_ne hij]
        using h
  have hBt (ha : 0 < a) : Bᵀ = -B := by
    ext i j
    exact hSkew i.val j.val (i.property.trans j.property.symm) (i.property.symm ▸ ha)
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    change Bᴴ * B = 1
    simpa only [ha, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      Complex.ofReal_one, one_smul] using hBgram
  · intro ha
    change B = 0
    have hZero : Bᴴ * B = 0 := by
      simpa only [ha, one_pow, sub_self, Complex.ofReal_zero, zero_smul] using hBgram
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hZero
  · intro ha ha₁
    have hRad : 0 < 1 - a ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr ha₁) (show 0 < 1 + a by linarith)]
    let c : ℂ := Real.sqrt (1 - a ^ 2)
    have hcSq : c ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by
      dsimp [c]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hRad.le]
    have hc : c ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hRad).ne'
    let A : Matrix κ κ ℂ := c⁻¹ • B
    have hA : Aᴴ * A = 1 := by
      have hcStar : star (c⁻¹) = c⁻¹ := by simp [c]
      dsimp [A]
      rw [Matrix.conjTranspose_smul, hcStar, Matrix.smul_mul, Matrix.mul_smul,
        hBgram, ← hcSq, smul_smul, smul_smul]
      have he : c⁻¹ * c⁻¹ * c ^ 2 = 1 := by field_simp [hc]
      rw [he, one_smul]
    have hAt : Aᵀ = -A := by
      simp only [A, Matrix.transpose_smul, hBt ha, smul_neg]
    have hScale : c • A = B := by
      rw [show c • A = c • (c⁻¹ • B) by rfl, smul_smul, mul_inv_cancel₀ hc, one_smul]
    obtain ⟨k, w, _, hw⟩ := fermionic_skew_unitary_paired_basis A hA hAt
    refine ⟨k, w, fun i j s t => ?_⟩
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    change ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
      if i = j then c * J s t else 0
    calc
      _ = c * ⟪w (i, s), fermionicSkewConj A (w (j, t))⟫_ℂ := by
        rw [← hScale, fermionic_skew_conj_smul, inner_smul_right]
      _ = c * (if i = j then J s t else 0) := congrArg (c * ·) (hw i j s t)
      _ = _ := by split_ifs <;> simp

end Coelestis.ManyBody
