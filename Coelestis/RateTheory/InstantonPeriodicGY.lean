import Coelestis.RateTheory.InstantonPrimedDeterminant
import CoelestisShared.RateTheory.PeriodicJacobi

/-!
# Periodic Gel'fand–Yaglom: the cyclic fluctuation matrix and the monodromy (RT-13)

Theory. For the ring polymer (periodic imaginary time, `n` beads) the fluctuation matrix of
`−m d²/dτ² + W` is the cyclic Jacobi matrix: diagonal `2m/Δτ² + W(τ_k)`, off-diagonal
`−m/Δτ²` including the two corner entries. Its determinant is the periodic Gel'fand–Yaglom
formula: `(Δτ²/m)ⁿ det = tr(T_n ⋯ T_1) − 2`, where `T_j = [[2 + (Δτ²/m) W(jΔτ), −1], [1, 0]]`
is the one-step transfer matrix of the Störmer scheme, i.e. the discrete monodromy. If the
periodic matrix has an exact zero mode, the primed determinant is the `ε`-derivative of
`tr − 2` for `W + ε`.

Setting and assumptions (explicit hypotheses): `n = k + 3 ≥ 3` beads (so that the corner
entries do not coincide with the off-diagonal ones), `m ≠ 0`, `Δτ ≠ 0`, `W : ℝ → ℝ` arbitrary,
beads at `τ_k = (k + 1)Δτ`.

Contents.
* `cyclicTridiag_det`: corner expansion, `det C_n = det T_n − b² det T'_{n−2} − 2(−b)ⁿ`, with
  `T'` the tridiagonal block of the diagonal entries `d 1, …, d (n − 2)`.
* `stormer`: the Störmer scheme with arbitrary initial data `(Y₀, Y₁)`; `stormer_linear`
  (linearity in the data), `gyScheme_eq_stormer`, `stormer_shift` (the data `(1, 0)` give the
  Dirichlet scheme of the shifted potential).
* `transferProd_eq`: the product of transfer matrices has columns the two fundamental schemes.
* `periodic_gelfand_yaglom_discrete`: `(Δτ²/m)ⁿ det = tr(T_n ⋯ T_1) − 2`;
  `periodic_det_fundamental`: the same as `u_n + (v_{n+1} − v_n) − 2` with `u, v` the schemes
  for the data `(1, 1)` and `(0, 1)`.
* `periodicJacobi_isHermitian`, `periodicJacobi_add_const` (`W + ε` adds `ε·1`) and
  `periodic_primedDet_eq_limit`: with an exact zero mode,
  `(m/Δτ²)ⁿ (tr M_ε − 2)/ε → det'` as `ε → 0`.

Not covered: the continuum limit (in `InstantonPeriodicGYLimit`); non-constant shifts.

`cyclicTridiag`, `periodicJacobiMatrix` and `periodicJacobi_isHermitian` are defined and proved in
`CoelestisShared.RateTheory.PeriodicJacobi`, so that both trees share one copy of the proof that
appears in the statement of `periodic_primedDet_eq_limit`.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Case analysis on `Fin` index conditions. -/
local macro "fin_ifs" : tactic => `(tactic| (split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false, false_and, and_false] at *; omega) | (ring_nf; done) | (congr 1; omega) | (simp_all; done) | (exfalso; simp_all; omega) | (simp_all; ring_nf; done)))

/-- **Corner expansion** of the cyclic tridiagonal determinant (`n = k + 3`). -/
theorem cyclicTridiag_det (k : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (cyclicTridiag (k + 3) d b).det = (tridiag (k + 3) d b).det
      - b ^ 2 * (tridiag (k + 1) (fun i => d (i + 1)) b).det - 2 * (-b) ^ (k + 3) := by
  set A := cyclicTridiag (k + 3) d b with hA
  set T := tridiag (k + 3) d b with hT
  set l : Fin (k + 3) := Fin.last (k + 2) with hl
  -- Step 1: row 0.
  have hRow0 : A 0 = T 0 + b • Pi.single l 1 := by
    funext j
    have hj := j.isLt
    simp only [hA, hT, hl, cyclicTridiag, tridiag, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      Fin.ext_iff, Fin.val_last, Fin.val_zero, smul_eq_mul]
    fin_ifs
  have hStep1 : A.det = (updateRow A 0 (T 0)).det + b * (updateRow A 0 (Pi.single l 1)).det := by
    conv_lhs => rw [← updateRow_eq_self A 0, hRow0]
    rw [det_updateRow_add, det_updateRow_smul]
  -- Step 2: last row of `A₁ = updateRow A 0 (T 0)`.
  set A₁ := updateRow A 0 (T 0) with hA₁
  have hRowL : A₁ l = T l + b • Pi.single 0 1 := by
    funext j
    have hj := j.isLt
    have hl0 : l ≠ 0 := by simp [hl, Fin.ext_iff]
    simp only [hA₁, updateRow_apply, hA, hT, hl, cyclicTridiag, tridiag, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero, smul_eq_mul]
    fin_ifs
  have hA₁T : updateRow A₁ l (T l) = T := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    by_cases hil : i = l
    · subst hil; simp
    · rw [updateRow_ne hil]
      by_cases hi0 : i = 0
      · subst hi0; simp [hA₁]
      · simp only [hA₁, updateRow_ne hi0, hA, hT, cyclicTridiag, tridiag]
        have hi0' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
        have hil' : (i : ℕ) ≠ k + 2 := fun h => hil (Fin.ext (by simp [hl, h]))
        fin_ifs
  have hStep2 : A₁.det = T.det + b * (updateRow A₁ l (Pi.single 0 1)).det := by
    conv_lhs => rw [← updateRow_eq_self A₁ l, hRowL]
    rw [det_updateRow_add, det_updateRow_smul, hA₁T]
  -- Step 3: the lower corner cofactor.
  have hStep3 : (updateRow A₁ l (Pi.single 0 1)).det = (-1) ^ (k + 2) * b ^ (k + 2) := by
    rw [det_succ_row _ l, Finset.sum_eq_single 0]
    · have hSub : ((updateRow A₁ l (Pi.single 0 1)).submatrix l.succAbove (0 : Fin (k + 3)).succAbove).det
          = b ^ (k + 2) := by
        rw [hl, Fin.succAbove_last, Fin.succAbove_zero, det_of_isLowerTriangular]
        · have hDiag : ∀ i : Fin (k + 2),
              (updateRow A₁ (Fin.last (k + 2)) (Pi.single 0 1)).submatrix Fin.castSucc Fin.succ i i
                = b := by
            intro i
            have hi := i.isLt
            simp only [submatrix_apply, hA₁, updateRow_apply, hA, hT, cyclicTridiag, tridiag,
              Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc, Fin.val_succ,
              Fin.val_zero]
            fin_ifs
          simp only [hDiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · intro i j hij
          have hij' : (i : ℕ) < j := by
            have := OrderDual.toDual_lt_toDual.1 hij
            exact this
          have hi := i.isLt
          have hj := j.isLt
          simp only [submatrix_apply, hA₁, updateRow_apply, hA, hT, cyclicTridiag, tridiag,
            Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc, Fin.val_succ,
            Fin.val_zero]
          fin_ifs
      rw [hSub, updateRow_self]
      simp [hl]
    · intro j _ hj0
      rw [updateRow_self, Pi.single_apply, if_neg hj0]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 4: the upper corner cofactor.
  set N : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := A.submatrix Fin.succ Fin.castSucc with hN
  set l' : Fin (k + 2) := Fin.last (k + 1) with hl'
  have hNsub : (updateRow A 0 (Pi.single l 1)).submatrix Fin.succ l.succAbove = N := by
    ext i j
    simp only [submatrix_apply, hN, hl, Fin.succAbove_last, updateRow_ne (Fin.succ_ne_zero i)]
  have hNrow : N l' = b • Pi.single l' 1 + b • Pi.single 0 1 := by
    funext j
    have hj := j.isLt
    simp only [hN, hl', submatrix_apply, hA, cyclicTridiag, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.coe_castSucc,
      smul_eq_mul]
    fin_ifs
  have hNupper : (updateRow N l' (Pi.single l' 1)).det = b ^ (k + 1) := by
    rw [det_of_isUpperTriangular, Fin.prod_univ_castSucc]
    · have hDiag : ∀ i : Fin (k + 1),
          updateRow N l' (Pi.single l' 1) i.castSucc i.castSucc = b := by
        intro i
        have hi := i.isLt
        rw [updateRow_ne (by simp [hl', Fin.ext_iff]; omega)]
        simp only [hN, submatrix_apply, hA, cyclicTridiag, Fin.val_succ, Fin.coe_castSucc]
        fin_ifs
      simp only [hDiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hl',
        updateRow_self, Pi.single_eq_same, mul_one]
    · intro i j hij
      have hij' : (j : ℕ) < i := hij
      have hi := i.isLt
      have hj := j.isLt
      simp only [hN, hl', updateRow_apply, submatrix_apply, hA, cyclicTridiag, Pi.single_apply,
        Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.coe_castSucc]
      fin_ifs
  have hNcorner : (updateRow N l' (Pi.single 0 1)).det
      = (-1) ^ (k + 1) * (tridiag (k + 1) (fun i => d (i + 1)) b).det := by
    rw [det_succ_row _ l', Finset.sum_eq_single 0]
    · have hMinor : (updateRow N l' (Pi.single 0 1)).submatrix l'.succAbove
          (0 : Fin (k + 2)).succAbove = tridiag (k + 1) (fun i => d (i + 1)) b := by
        ext i j
        have hi := i.isLt
        have hj := j.isLt
        rw [hl', Fin.succAbove_last, Fin.succAbove_zero]
        simp only [submatrix_apply, updateRow_ne (Fin.castSucc_lt_last i).ne, hN, hA, tridiag,
          cyclicTridiag, Fin.val_succ, Fin.coe_castSucc]
        fin_ifs
      rw [hMinor, updateRow_self, Pi.single_eq_same]
      simp [hl']
    · intro j _ hj0
      rw [updateRow_self, Pi.single_apply, if_neg hj0]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hNdet : N.det = b * b ^ (k + 1) + b * ((-1) ^ (k + 1) *
      (tridiag (k + 1) (fun i => d (i + 1)) b).det) := by
    conv_lhs => rw [← updateRow_eq_self N l', hNrow]
    rw [det_updateRow_add, det_updateRow_smul, det_updateRow_smul, hNupper, hNcorner]
  have hStep4 : (updateRow A 0 (Pi.single l 1)).det = (-1) ^ (k + 2) * N.det := by
    rw [det_succ_row_zero, Finset.sum_eq_single l]
    · rw [hNsub, updateRow_self, Pi.single_eq_same]
      simp [hl]
    · intro j _ hjl
      rw [updateRow_self, Pi.single_apply, if_neg hjl]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hStep1, hStep2, hStep3, hStep4, hNdet]
  have hSq : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 2) = -1 := by
    rw [← pow_add, show k + 1 + (k + 2) = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
  linear_combination ((b ^ 2) * (tridiag (k + 1) (fun i => d (i + 1)) b).det) * hSq

/-- The Störmer scheme for `m ÿ = W y` with initial data `Y₀`, `Y₁`. -/
noncomputable def stormer (Δ m : ℝ) (W : ℝ → ℝ) (Y₀ Y₁ : ℝ) : ℕ → ℝ
  | 0 => Y₀
  | 1 => Y₁
  | (j + 2) => 2 * stormer Δ m W Y₀ Y₁ (j + 1) - stormer Δ m W Y₀ Y₁ j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * stormer Δ m W Y₀ Y₁ (j + 1)

theorem stormer_succ_succ (Δ m : ℝ) (W : ℝ → ℝ) (Y₀ Y₁ : ℝ) (j : ℕ) :
    stormer Δ m W Y₀ Y₁ (j + 2) = 2 * stormer Δ m W Y₀ Y₁ (j + 1) - stormer Δ m W Y₀ Y₁ j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * stormer Δ m W Y₀ Y₁ (j + 1) := by
  rfl

/-- The scheme is linear in its initial data. -/
theorem stormer_linear (Δ m : ℝ) (W : ℝ → ℝ) (s a b a' b' : ℝ) (j : ℕ) :
    stormer Δ m W (s * a + a') (s * b + b') j =
      s * stormer Δ m W a b j + stormer Δ m W a' b' j := by
  have hPair : ∀ j : ℕ,
      stormer Δ m W (s * a + a') (s * b + b') j = s * stormer Δ m W a b j + stormer Δ m W a' b' j ∧
      stormer Δ m W (s * a + a') (s * b + b') (j + 1) =
        s * stormer Δ m W a b (j + 1) + stormer Δ m W a' b' (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [stormer_succ_succ, stormer_succ_succ, stormer_succ_succ, ih.1, ih.2]
      push_cast
      ring
  exact (hPair j).1

/-- The Dirichlet scheme is `Δτ` times the scheme with data `(0, 1)`. -/
theorem gyScheme_eq_stormer (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    gyScheme Δ m W j = Δ * stormer Δ m W 0 1 j := by
  have hPair : ∀ j : ℕ, gyScheme Δ m W j = Δ * stormer Δ m W 0 1 j ∧
      gyScheme Δ m W (j + 1) = Δ * stormer Δ m W 0 1 (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨by simp [gyScheme, stormer], by simp [gyScheme, stormer]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hY : gyScheme Δ m W (j + 2) = 2 * gyScheme Δ m W (j + 1) - gyScheme Δ m W j +
          Δ ^ 2 / m * W ((j + 1) * Δ) * gyScheme Δ m W (j + 1) := rfl
      rw [hY, stormer_succ_succ, ih.1, ih.2]
      ring
  exact (hPair j).1

/-- The data `(1, 0)`: `−Δτ Y_{j+1}` is the Dirichlet scheme of the shifted potential
`W(· + Δτ)`. -/
theorem stormer_shift (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    -Δ * stormer Δ m W 1 0 (j + 1) = gyScheme Δ m (fun t => W (t + Δ)) j := by
  have hPair : ∀ j : ℕ, -Δ * stormer Δ m W 1 0 (j + 1) = gyScheme Δ m (fun t => W (t + Δ)) j ∧
      -Δ * stormer Δ m W 1 0 (j + 2) = gyScheme Δ m (fun t => W (t + Δ)) (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [gyScheme, stormer], ?_⟩
      simp [gyScheme, stormer]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hY : gyScheme Δ m (fun t => W (t + Δ)) (j + 2) =
          2 * gyScheme Δ m (fun t => W (t + Δ)) (j + 1) - gyScheme Δ m (fun t => W (t + Δ)) j +
          Δ ^ 2 / m * W ((j + 1) * Δ + Δ) * gyScheme Δ m (fun t => W (t + Δ)) (j + 1) := rfl
      rw [hY, ← ih.1, ← ih.2, show j + 1 + 2 = (j + 1) + 2 by rfl, stormer_succ_succ]
      have hArg : (((j + 1 : ℕ) : ℝ) + 1) * Δ = (j + 1) * Δ + Δ := by push_cast; ring
      rw [hArg]
      ring
  exact (hPair j).1

/-- The one-step transfer matrix `(Y_j, Y_{j−1}) ↦ (Y_{j+1}, Y_j)` of the Störmer scheme. -/
noncomputable def transferMatrix (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 + Δ ^ 2 / m * W (j * Δ), -1; 1, 0]

/-- The ordered product `T_j ⋯ T_1` (the discrete monodromy after `j` steps). -/
noncomputable def transferProd (Δ m : ℝ) (W : ℝ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | (j + 1) => transferMatrix Δ m W (j + 1) * transferProd Δ m W j

/-- The columns of the transfer product are the two fundamental schemes. -/
theorem transferProd_eq (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    transferProd Δ m W j =
      !![stormer Δ m W 0 1 (j + 1), stormer Δ m W 1 0 (j + 1);
        stormer Δ m W 0 1 j, stormer Δ m W 1 0 j] := by
  induction j with
  | zero =>
    ext i l
    fin_cases i <;> fin_cases l <;> simp [transferProd, stormer]
  | succ j ih =>
    rw [transferProd, ih, transferMatrix]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, stormer_succ_succ] <;> ring

/-- **Periodic Gel'fand–Yaglom identity (discrete).** For `n = k + 3` beads,
`(Δτ²/m)ⁿ det C_n = tr(T_n ⋯ T_1) − 2`. -/
theorem periodic_gelfand_yaglom_discrete (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0)
    (k : ℕ) :
    (Δ ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m Δ W).det =
      (transferProd Δ m W (k + 3)).trace - 2 := by
  rw [periodicJacobiMatrix, cyclicTridiag_det]
  have hT : tridiag (k + 3) (fun k => 2 * m / Δ ^ 2 + W ((k + 1) * Δ)) (-(m / Δ ^ 2)) =
      jacobiMatrix (k + 3) m Δ W := rfl
  have hT' : tridiag (k + 1) (fun i => 2 * m / Δ ^ 2 + W ((((i + 1 : ℕ) : ℝ) + 1) * Δ))
      (-(m / Δ ^ 2)) = jacobiMatrix (k + 1) m Δ (fun t => W (t + Δ)) := by
    ext i j
    simp only [tridiag, jacobiMatrix]
    push_cast
    ring_nf
  rw [hT, hT']
  have hGY := discrete_gelfand_yaglom m Δ W hm hΔ (k + 3)
  have hGY' := discrete_gelfand_yaglom m Δ (fun t => W (t + Δ)) hm hΔ (k + 1)
  rw [gyScheme_eq_stormer] at hGY
  rw [← stormer_shift, show k + 1 + 1 = k + 2 by rfl] at hGY'
  rw [transferProd_eq, trace_fin_two_of]
  have hc : Δ ^ 2 / m ≠ 0 := div_ne_zero (pow_ne_zero 2 hΔ) hm
  have hcb : Δ ^ 2 / m * (-(-(m / Δ ^ 2))) = 1 := by field_simp
  generalize (jacobiMatrix (k + 3) m Δ W).det = D at hGY ⊢
  generalize (jacobiMatrix (k + 1) m Δ fun t => W (t + Δ)).det = D' at hGY' ⊢
  have h1 : (Δ ^ 2 / m) ^ (k + 3) * D = stormer Δ m W 0 1 (k + 3 + 1) := by
    apply mul_left_cancel₀ hΔ
    rw [← hGY]; ring
  have h2 : (Δ ^ 2 / m) ^ (k + 1) * D' = -stormer Δ m W 1 0 (k + 3) := by
    apply mul_left_cancel₀ hΔ
    rw [show k + 3 = k + 2 + 1 by rfl, mul_neg, ← neg_mul, ← hGY']; ring
  have h3 : (Δ ^ 2 / m) ^ (k + 3) * (-(m / Δ ^ 2)) ^ 2 = (Δ ^ 2 / m) ^ (k + 1) := by
    have : (Δ ^ 2 / m) ^ (k + 3) * (-(m / Δ ^ 2)) ^ 2 =
        (Δ ^ 2 / m) ^ (k + 1) * (Δ ^ 2 / m * (-(-(m / Δ ^ 2)))) ^ 2 := by ring
    rw [this, hcb]; ring
  have h4 : (Δ ^ 2 / m) ^ (k + 3) * (-(-(m / Δ ^ 2))) ^ (k + 3) = 1 := by
    rw [← mul_pow, hcb, one_pow]
  linear_combination h1 - D' * h3 - h2 - 2 * h4

/-- The periodic determinant through the fundamental schemes `u` (data `(1, 1)`) and `v` (data
`(0, 1)`): `(Δτ²/m)ⁿ det C_n = u_n + (v_{n+1} − v_n) − 2`, the discrete form of
`u(L) + v̇(L) − 2 = tr M(L) − 2`. -/
theorem periodic_det_fundamental (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ) :
    (Δ ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m Δ W).det =
      stormer Δ m W 1 1 (k + 3) +
        (stormer Δ m W 0 1 (k + 4) - stormer Δ m W 0 1 (k + 3)) - 2 := by
  rw [periodic_gelfand_yaglom_discrete m Δ W hm hΔ k, transferProd_eq, trace_fin_two_of]
  have hLin := stormer_linear Δ m W 1 0 1 1 0 (k + 3)
  simp only [one_mul, zero_add, add_zero] at hLin
  rw [hLin]
  ring

/-- A constant shift of the potential shifts the matrix by a multiple of the identity. -/
theorem periodicJacobi_add_const (n : ℕ) (m Δ ε : ℝ) (W : ℝ → ℝ) :
    periodicJacobiMatrix n m Δ (fun t => W t + ε) =
      periodicJacobiMatrix n m Δ W + ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [periodicJacobiMatrix, cyclicTridiag, Fin.ext_iff]
  fin_ifs

/-- **Primed determinant from the monodromy.** If the periodic fluctuation matrix has an exact
zero mode `i₀`, then `(m/Δτ²)ⁿ (tr M_ε − 2)/ε → det'`, where `M_ε` is the transfer product for
the potential `W + ε`. -/
theorem periodic_primedDet_eq_limit (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ)
    (i₀ : Fin (k + 3))
    (hZero : (periodicJacobi_isHermitian (k + 3) m Δ W).eigenvalues i₀ = 0) :
    Tendsto (fun ε : ℝ => (m / Δ ^ 2) ^ (k + 3) *
        ((transferProd Δ m (fun t => W t + ε) (k + 3)).trace - 2) / ε) (𝓝[≠] 0)
      (𝓝 (primedDet (periodicJacobi_isHermitian (k + 3) m Δ W) i₀)) := by
  refine (primedDet_eq_limit _ _ i₀ hZero).congr fun ε => ?_
  rw [← periodic_gelfand_yaglom_discrete m Δ _ hm hΔ k, periodicJacobi_add_const]
  have hcb : (m / Δ ^ 2) ^ (k + 3) * (Δ ^ 2 / m) ^ (k + 3) = 1 := by
    rw [← mul_pow]; field_simp; simp
  rw [← mul_assoc, hcb, one_mul]

end Coelestis.RateTheory
