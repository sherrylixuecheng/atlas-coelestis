import Coelestis.SolidState.HarmonicChain
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Matrix.Spectrum

/-!
# SS-29 · Bloch bases of finite periodic harmonic chains

Cells form `ZMod N` for `N > 0`. The nearest-neighbour dynamical operator is `-F/M`,
the negative of the restoring acceleration, with one or two displacements per cell.
The discrete Fourier transform carries these operators to the dispersion blocks of SS-30.
A cyclic translation acts after transformation by the corresponding unit-circle character.

The inverse transform gives the monatomic basis. For the diatomic basis, multiplication
by the positive square roots of the two masses conjugates each block to a Hermitian matrix.
The spectral theorem gives two independent vectors at each wave vector, including repeated
eigenvalues. Fourier inversion transports the block bases back to the displacements.

The phase is per cell (unit spacing), and displacements are complex amplitudes. The
physical interpretation uses positive masses. The block identities are algebraic and also
hold for totalized division at zero mass. This theory concerns finite periodic harmonic chains.
-/

namespace Coelestis.SolidState

open Matrix AddChar

variable {N : ℕ} [NeZero N]

/-- Phase per cell at the wave vector indexed by the residue `k`. -/
noncomputable def periodicChainPhase (k : ZMod N) : ℝ := 2 * Real.pi * k.val / N

theorem periodicChainCharacter_eq_blochWave (k : ZMod N) (n : ℤ) :
    ZMod.stdAddChar ((n : ZMod N) * k) = chainBlochWave (periodicChainPhase k) n := by
  have hCast : (n : ZMod N) * k = ((n * (k.val : ℤ) : ℤ) : ZMod N) := by
    simp [Int.cast_mul]
  rw [hCast, ZMod.stdAddChar_coe]
  simp only [chainBlochWave, periodicChainPhase, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private theorem periodicChainCharacter_pos (k : ZMod N) :
    ZMod.stdAddChar ((1 : ZMod N) * k) = chainBlochWave (periodicChainPhase k) 1 := by
  simpa only [Int.cast_one] using periodicChainCharacter_eq_blochWave k 1

private theorem periodicChainCharacter_neg (k : ZMod N) :
    ZMod.stdAddChar ((-1 : ZMod N) * k) = chainBlochWave (periodicChainPhase k) (-1) := by
  simpa only [Int.cast_neg, Int.cast_one] using periodicChainCharacter_eq_blochWave k (-1)

private theorem dft_periodicChain_shift (u : ZMod N → ℂ) (r k : ZMod N) :
    ZMod.dft (fun n => u (n + r)) k = ZMod.stdAddChar (r * k) * ZMod.dft u k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun n => ?_
  rw [Equiv.coe_addRight, ← mul_assoc, ← map_add_eq_mul]
  rw [show r * k + -((n + r) * k) = -(n * k) by ring]

/-- Minus the monatomic force divided by the mass, with neighbours taken modulo `N`. -/
noncomputable def monatomicPeriodicDyn (C M : ℝ) (u : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  (C : ℂ) / M * (2 * u n - u (n + 1) - u (n - 1))

/-- Minus each diatomic force divided by its own mass, with neighbours taken modulo `N`. -/
noncomputable def diatomicPeriodicDyn (C M₁ M₂ : ℝ) (u : ZMod N → Fin 2 → ℂ)
    (n : ZMod N) : Fin 2 → ℂ :=
  ![(C : ℂ) / M₁ * (2 * u n 0 - u n 1 - u (n - 1) 1),
    (C : ℂ) / M₂ * (2 * u n 1 - u (n + 1) 0 - u n 0)]

theorem monatomic_periodic_fourier (C M : ℝ) (u : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (monatomicPeriodicDyn C M u) k =
      (monatomicOmegaSq C M (periodicChainPhase k) 1 : ℂ) * ZMod.dft u k := by
  change ZMod.dft (fun n => (C : ℂ) / M *
    (((fun j => 2 * u j) - (fun j => u (j + 1)) - (fun j => u (j - 1))) n)) k = _
  rw [ZMod.dft_const_mul, map_sub, map_sub, ZMod.dft_const_mul]
  simp only [Pi.sub_apply, show ∀ j : ZMod N, j - 1 = j + (-1) from fun j => sub_eq_add_neg j 1,
    dft_periodicChain_shift u 1 k, dft_periodicChain_shift u (-1) k,
    periodicChainCharacter_pos, periodicChainCharacter_neg, monatomicOmegaSq, mul_one,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  linear_combination -((C : ℂ) / M * ZMod.dft u k) *
    chainBlochWave_neighbour_sum (periodicChainPhase k)

private theorem dft_periodicChain_coordinate (u : ZMod N → Fin 2 → ℂ) (k : ZMod N) (i : Fin 2) :
    ZMod.dft u k i = ZMod.dft (fun n => u n i) k := by
  simp only [ZMod.dft_apply, Fintype.sum_apply, Pi.smul_apply]

theorem diatomic_periodic_fourier (C M₁ M₂ : ℝ) (u : ZMod N → Fin 2 → ℂ) (k : ZMod N) :
    ZMod.dft (diatomicPeriodicDyn C M₁ M₂ u) k =
      diatomicDynMatrix C M₁ M₂ (periodicChainPhase k) *ᵥ ZMod.dft u k := by
  rw [diatomicDynMatrix_mulVec]
  funext i
  fin_cases i
  · rw [dft_periodicChain_coordinate]
    simp only [diatomicPeriodicDyn, Matrix.cons_val_zero']
    change ZMod.dft (fun n => (C : ℂ) / M₁ *
      (((fun j => 2 * u j 0) - (fun j => u j 1) - (fun j => u (j - 1) 1)) n)) k = _
    rw [ZMod.dft_const_mul, map_sub, map_sub, ZMod.dft_const_mul]
    simp only [Pi.sub_apply, show ∀ j : ZMod N, j - 1 = j + (-1) from fun j => sub_eq_add_neg j 1,
      dft_periodicChain_shift (fun n => u n 1) (-1) k,
      periodicChainCharacter_neg, dft_periodicChain_coordinate]
    ring
  · rw [dft_periodicChain_coordinate]
    simp only [diatomicPeriodicDyn, Matrix.cons_val_succ', Matrix.cons_val_zero']
    change ZMod.dft (fun n => (C : ℂ) / M₂ *
      (((fun j => 2 * u j 1) - (fun j => u (j + 1) 0) - (fun j => u j 0)) n)) k = _
    rw [ZMod.dft_const_mul, map_sub, map_sub, ZMod.dft_const_mul]
    simp only [Pi.sub_apply, dft_periodicChain_shift (fun n => u n 0) 1 k,
      periodicChainCharacter_pos, dft_periodicChain_coordinate]
    ring

theorem monatomic_periodic_bloch_basis (C M : ℝ) :
    ∃ b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ),
      (∀ k, ZMod.dft (b k) = Pi.single k 1) ∧
      ∀ k, monatomicPeriodicDyn C M (b k) =
        (monatomicOmegaSq C M (periodicChainPhase k) 1 : ℂ) • b k := by
  classical
  let b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ) := Module.Basis.ofEquivFun ZMod.dft
  have hFourier (k : ZMod N) : ZMod.dft (b k) = Pi.single k 1 := by
    simp [b, Module.Basis.coe_ofEquivFun]
  refine ⟨b, hFourier, fun k => ZMod.dft.injective ?_⟩
  rw [map_smul, hFourier]
  funext l
  rw [monatomic_periodic_fourier, congrFun (hFourier k) l]
  by_cases hl : l = k
  · subst l
    rfl
  · simp [Pi.single_eq_of_ne hl, Pi.smul_apply]

private noncomputable def massSymmetricDiatomic (C M₁ M₂ q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * (C : ℂ) / M₁, -((C : ℂ) * (1 + chainBlochWave q (-1))) /
        ((Real.sqrt M₁ : ℂ) * (Real.sqrt M₂ : ℂ));
     -((C : ℂ) * (1 + chainBlochWave q 1)) /
        ((Real.sqrt M₁ : ℂ) * (Real.sqrt M₂ : ℂ)), 2 * (C : ℂ) / M₂]

private theorem massSymmetricDiatomic_hermitian (C M₁ M₂ q : ℝ) :
    (massSymmetricDiatomic C M₁ M₂ q).IsHermitian := by
  have hConj (n : ℤ) : starRingEnd ℂ (chainBlochWave q n) = chainBlochWave q (-n) := by
    change star (chainBlochWave q n) = chainBlochWave q (-n)
    simp only [Complex.star_def, chainBlochWave, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, map_intCast, Complex.conj_I, Int.cast_neg]
    congr 1
    ring
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [massSymmetricDiatomic, hConj]

private noncomputable def diatomicMassScale {M₁ M₂ : ℝ} (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℂ ℂ (![↑(Real.sqrt M₁), ↑(Real.sqrt M₂)] i)
      (by
        fin_cases i
        · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hMassA).ne'
        · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hMassB).ne')

private theorem diatomicMassScale_intertwines (C M₁ M₂ q : ℝ)
    (hMassA : 0 < M₁) (hMassB : 0 < M₂) (x : Fin 2 → ℂ) :
    diatomicMassScale hMassA hMassB (diatomicDynMatrix C M₁ M₂ q *ᵥ x) =
      massSymmetricDiatomic C M₁ M₂ q *ᵥ diatomicMassScale hMassA hMassB x := by
  have hA : (Real.sqrt M₁ : ℂ) ^ 2 = (M₁ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hMassA.le]
  have hB : (Real.sqrt M₂ : ℂ) ^ 2 = (M₂ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hMassB.le]
  have hSa := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hMassA).ne'
  have hSb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hMassB).ne'
  rw [diatomicDynMatrix_mulVec]
  funext i
  fin_cases i <;>
    simp [diatomicMassScale, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      massSymmetricDiatomic, smul_eq_mul] <;>
    simp only [← hA, ← hB] <;> field_simp [hSa, hSb]

private theorem diatomicBlock_eigenbasis (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    ∃ (b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ)) (lam : Fin 2 → ℂ),
      (∀ i, diatomicDynMatrix C M₁ M₂ q *ᵥ b i = lam i • b i) ∧
      ∀ i, lam i = (acousticOmegaSq C M₁ M₂ q : ℂ) ∨ lam i = (opticalOmegaSq C M₁ M₂ q : ℂ) := by
  let h := massSymmetricDiatomic_hermitian C M₁ M₂ q
  let toDisplacement :=
    (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).trans (diatomicMassScale hMassA hMassB).symm
  let b := h.eigenvectorBasis.toBasis.map toDisplacement
  let lam := fun i => (h.eigenvalues i : ℂ)
  have hEigen (i : Fin 2) : diatomicDynMatrix C M₁ M₂ q *ᵥ b i = lam i • b i := by
    apply (diatomicMassScale hMassA hMassB).injective
    rw [diatomicMassScale_intertwines, map_smul]
    have hScale : diatomicMassScale hMassA hMassB (b i) = ⇑(h.eigenvectorBasis i) := by
      simp [b, toDisplacement]
    rw [hScale]
    exact h.mulVec_eigenvectorBasis i
  refine ⟨b, lam, hEigen, fun i => ?_⟩
  exact diatomic_eigenvalue_is_branch C M₁ M₂ q hMassA hMassB (lam i) (b i)
    (b.ne_zero i) (hEigen i)

theorem diatomic_periodic_bloch_basis (C M₁ M₂ : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    ∃ (b : Module.Basis (Σ _ : ZMod N, Fin 2) ℂ (ZMod N → Fin 2 → ℂ))
      (lam : (Σ _ : ZMod N, Fin 2) → ℂ),
      (∀ p, ∃ amplitude : Fin 2 → ℂ, ZMod.dft (b p) = Pi.single p.1 amplitude) ∧
      (∀ p, diatomicPeriodicDyn C M₁ M₂ (b p) = lam p • b p) ∧
      ∀ p, lam p = (acousticOmegaSq C M₁ M₂ (periodicChainPhase p.1) : ℂ) ∨
        lam p = (opticalOmegaSq C M₁ M₂ (periodicChainPhase p.1) : ℂ) := by
  classical
  choose blockBasis eigenvalue hEigen hBranch using fun k : ZMod N =>
    diatomicBlock_eigenbasis C M₁ M₂ (periodicChainPhase k) hMassA hMassB
  let blockCoords := LinearEquiv.piCongrRight fun k => (blockBasis k).equivFun
  let curry := LinearEquiv.piCurry ℂ (fun (_ : ZMod N) (_ : Fin 2) => ℂ)
  let coords := ZMod.dft.trans (blockCoords.trans curry.symm)
  let b := Module.Basis.ofEquivFun coords
  have hFourier (p : Σ _ : ZMod N, Fin 2) :
      ZMod.dft (b p) = Pi.single p.1 (blockBasis p.1 p.2) := by
    change ZMod.dft (Module.Basis.ofEquivFun coords p) = _
    rw [Module.Basis.coe_ofEquivFun]
    funext k
    simp only [coords, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply,
      blockCoords, LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
      curry]
    by_cases hk : k = p.1
    · subst k
      rw [Pi.single_eq_same]
      have hCurry : (fun i : Fin 2 => Pi.single p (M := fun _ => ℂ) 1 ⟨p.1, i⟩) =
          Pi.single p.2 1 := by
        rcases p with ⟨k, j⟩
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · have hPair : (⟨k, i⟩ : Σ _ : ZMod N, Fin 2) ≠ ⟨k, j⟩ := by
            intro h
            exact hi (congrArg (fun p : Σ _ : ZMod N, Fin 2 => p.2) h)
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hPair]
      change (blockBasis p.1).equivFun.symm
        (fun i : Fin 2 => Pi.single p (M := fun _ => ℂ) 1 ⟨p.1, i⟩) = blockBasis p.1 p.2
      rw [hCurry]
      apply (blockBasis p.1).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext j
      by_cases hj : j = p.2
      · subst j
        simp
      · simp [Ne.symm hj]
    · rw [Pi.single_eq_of_ne hk, ← map_zero (blockBasis k).equivFun.symm]
      congr 1
      funext i
      exact Pi.single_eq_of_ne (fun h => hk (congrArg Sigma.fst h)) _
  refine ⟨b, fun p => eigenvalue p.1 p.2, fun p => ⟨_, hFourier p⟩, ?_,
    fun p => hBranch p.1 p.2⟩
  intro p
  apply ZMod.dft.injective
  rw [map_smul, hFourier]
  funext k
  rw [diatomic_periodic_fourier, congrFun (hFourier p) k]
  by_cases hk : k = p.1
  · subst k
    simpa [Pi.smul_apply] using hEigen p.1 p.2
  · simp [Pi.single_eq_of_ne hk, Pi.smul_apply]

end Coelestis.SolidState
