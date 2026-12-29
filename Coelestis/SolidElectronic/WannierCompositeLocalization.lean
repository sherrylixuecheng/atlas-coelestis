import Coelestis.SolidElectronic.WannierThreeDimensionalLocalization
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# BS-15 · Holomorphic orthonormalization and localization at arbitrary finite rank

For a periodic holomorphic matrix with independent real columns,
perform Gram–Schmidt with conjugation at reflected momentum. On real
momenta the residuals agree with the usual Gram–Schmidt residuals.
All division denominators and principal square roots have positive real
part there. Induction and finite intersection give one open neighborhood
where all columns are holomorphic. Normalization preserves the projector
range and yields an orthonormal real frame.

For a three-dimensional periodic orthogonal projector, a continuous
orthonormal seed is uniformly approximated by Fourier polynomials and
projected back into the band. The holomorphic normalization then gives
a common exponential decay bound on the resulting Wannier coefficients.
No decomposition into rank-one bands is used. Existence of the seed
from Chern data is a separate step. For orthonormalization via complex
continuation and localization see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Matrix Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

private noncomputable def compositeResidual {d ι : Type*} [Fintype ι] {r : ℕ}
    (W : (d → ℂ) → Matrix ι (Fin r) ℂ) (j : Fin r) (z : d → ℂ) : ι → ℂ :=
  (W z).col j - ∑ k : Finset.Iio j,
    (wannierGramPair (compositeResidual W k) (fun w => (W w).col j) z /
      wannierGramPair (compositeResidual W k) (compositeResidual W k) z) • compositeResidual W k z
termination_by j.val
decreasing_by
  all_goals exact (show (k : Fin r) < j from Finset.mem_Iio.mp k.property)

private theorem composite_reflected_gram_holomorphic {d ι : Type*} [Fintype d] [Fintype ι]
    (f g : (d → ℂ) → ι → ℂ) {s : Set (d → ℂ)} (hs : IsOpen s)
    (hStar : ∀ z ∈ s, star z ∈ s)
    (hf : ∀ i, DifferentiableOn ℂ (fun z => f z i) s)
    (hg : ∀ i, DifferentiableOn ℂ (fun z => g z i) s) :
    DifferentiableOn ℂ (wannierGramPair f g) s := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold wannierGramPair
  apply DifferentiableAt.fun_sum
  intro i _
  have h := ((hf i (star z) (hStar z hz)).differentiableAt
    (hs.mem_nhds (hStar z hz))).star_star
  rw [star_star] at h
  exact h.mul ((hg i z hz).differentiableAt (hs.mem_nhds hz))

private lemma composite_gram_lift_real {d ι : Type*} [Fintype ι]
    (f g : (d → ℂ) → ι → ℂ) (x : d → ℝ) :
    wannierGramPair f g (fun j => (x j : ℂ)) =
      inner ℂ (WithLp.toLp 2 (f (fun j => (x j : ℂ))) : EuclideanSpace ℂ ι)
        (WithLp.toLp 2 (g (fun j => (x j : ℂ)))) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold wannierGramPair dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Complex.conj_ofReal, Complex.star_def, mul_comm]

set_option maxHeartbeats 1200000 in
private lemma composite_residual_at_real {d ι : Type*} [Fintype ι] {r : ℕ}
    (W : (d → ℂ) → Matrix ι (Fin r) ℂ) (x : d → ℝ) (j : Fin r) :
    compositeResidual W j (fun k => x k) =
      WithLp.ofLp (InnerProductSpace.gramSchmidt ℂ
        (fun k => (WithLp.toLp 2 ((W (fun i => (x i : ℂ))).col k) : EuclideanSpace ℂ ι)) j) := by
  classical
  let z : d → ℂ := fun k => x k
  let F (k : Fin r) : EuclideanSpace ℂ ι := WithLp.toLp 2 ((W z).col k)
  let G := InnerProductSpace.gramSchmidt ℂ F
  change compositeResidual W j z = WithLp.ofLp (G j)
  induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf with
  | h j ih =>
      have hReal (k : Finset.Iio j) :
          WithLp.toLp 2 (compositeResidual W k z) = G k := by
        have h := ih k (Finset.mem_Iio.mp k.property)
        rw [h] <;> rfl
      have hGS : G j = F j - ∑ k : Finset.Iio j,
          (inner ℂ (G k) (F j) / (‖G k‖ : ℂ) ^ 2) • G k := by
        have h := InnerProductSpace.gramSchmidt_def'' ℂ F j
        change F j = G j + _ at h
        rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
        exact (eq_sub_iff_add_eq.mpr h.symm)
      rw [hGS, WithLp.ofLp_sub, WithLp.ofLp_sum, compositeResidual]
      change (W z).col j - _ = (W z).col j - _
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [composite_gram_lift_real _ _ x, composite_gram_lift_real _ _ x, hReal k]
      have hSelf : inner ℂ (G k) (G k) = (‖G k‖ : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (G k)
      rw [hSelf, WithLp.ofLp_smul, ih k (Finset.mem_Iio.mp k.property)] <;> rfl

/-- A holomorphic periodic matrix frame is orthonormalized on the real zone
by a holomorphic periodic frame of the same fiber range. -/
theorem wannier_reflected_gram_schmidt_frame {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {r : ℕ} (P : (d → ℂ) → Matrix ι ι ℂ) (W : (d → ℂ) → Matrix ι (Fin r) ℂ)
    (s : Set (d → ℂ)) (hs : IsOpen s) (hReal : ∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i k, DifferentiableOn ℂ (fun z => W z i k) s)
    (hPer : ∀ z j, W (Function.update z j (z j + 2 * Real.pi)) = W z)
    (hRank : ∀ x : d → ℝ, (P (fun j => x j)).rank = r)
    (hFix : ∀ x : d → ℝ, P (fun j => x j) * W (fun j => x j) = W (fun j => x j))
    (hInd : ∀ (x : d → ℝ) (a : Fin r → ℂ), W (fun j => x j) *ᵥ a = 0 → a = 0) :
    ∃ (V : (d → ℂ) → Matrix ι (Fin r) ℂ) (t : Set (d → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      ∀ x : d → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (P (fun j => x j)).mulVecLin.range := by
  classical
  let G := compositeResidual W
  let C (j : Fin r) (z : d → ℂ) : ι → ℂ := (W z).col j
  let pair (j k : Fin r) := wannierGramPair (G j) (G k)
  have hLI (x : d → ℝ) :
      LinearIndependent ℂ (fun j => (WithLp.toLp 2 (C j (fun i => x i)) : EuclideanSpace ℂ ι)) := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro a b hab
    have hZero : W (fun j => x j) *ᵥ (a - b) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      have he := congrArg WithLp.ofLp hab
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        WithLp.ofLp_sum, WithLp.ofLp_sum] at he
      funext i
      have hi := congrFun he i
      simpa [Matrix.mulVec, dotProduct, C, mul_comm, WithLp.ofLp_smul] using hi
    exact sub_eq_zero.mp (hInd x _ hZero)
  have hResid (x : d → ℝ) (j : Fin r) :
      (WithLp.toLp 2 (G j (fun k => x k)) : EuclideanSpace ℂ ι) =
        InnerProductSpace.gramSchmidt ℂ (fun k => WithLp.toLp 2 (C k (fun i => x i))) j := by
    have he := composite_residual_at_real W x j
    change G j (fun k => x k) =
      WithLp.ofLp (InnerProductSpace.gramSchmidt ℂ
        (fun k => WithLp.toLp 2 (C k (fun i => x i))) j) at he
    rw [he] <;> rfl
  have hNZ (x : d → ℝ) (j : Fin r) : G j (fun k => x k) ≠ 0 := by
    have he := hResid x j
    intro h
    rw [h, WithLp.toLp_zero] at he
    exact (InnerProductSpace.gramSchmidt_ne_zero j (hLI x)) he.symm
  have hPos (x : d → ℝ) (j : Fin r) : 0 < (pair j j (fun k => x k)).re := by
    obtain ⟨i, hi⟩ : ∃ i, G j (fun k => x k) i ≠ 0 := by
      by_contra! hz
      exact hNZ x j (funext hz)
    change 0 < (wannierGramPair (G j) (G j) (fun k => x k)).re
    rw [wannier_gram_pair_real_self (G j) x, Complex.ofReal_re]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖G j (fun l => x l) k‖) (Finset.mem_univ i))
  let S₀ := s ∩ star ⁻¹' s
  have hS₀ : IsOpen S₀ := hs.inter (hs.preimage continuous_star)
  have hS₀Star (z : d → ℂ) (hz : z ∈ S₀) : star z ∈ S₀ :=
    ⟨hz.2, by simpa using hz.1⟩
  have hStarReal (x : d → ℝ) : star (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
    funext i
    simp [Pi.star_apply]
  have hRealS₀ (x : d → ℝ) : (fun i => (x i : ℂ)) ∈ S₀ := by
    refine ⟨hReal x, ?_⟩
    change star (fun i => (x i : ℂ)) ∈ s
    rw [hStarReal]
    exact hReal x
  have hLocal (j : Fin r) :
      ∃ A : Set (d → ℂ), IsOpen A ∧ A ⊆ S₀ ∧ (∀ x : d → ℝ, (fun i => (x i : ℂ)) ∈ A) ∧
        ∀ i, DifferentiableOn ℂ (fun z => G j z i) A := by
    induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf with
    | h j ih =>
        choose A hA hAS hAR hAH using fun k : Finset.Iio j =>
          ih k (Finset.mem_Iio.mp k.property)
        let B := ⋂ k, A k
        let D := S₀ ∩ (B ∩ star ⁻¹' B)
        have hB : IsOpen B := isOpen_iInter_of_finite hA
        have hD : IsOpen D := hS₀.inter (hB.inter (hB.preimage continuous_star))
        have hStar (w : d → ℂ) (hw : w ∈ D) : star w ∈ D :=
          ⟨hS₀Star w hw.1, hw.2.2, by simpa using hw.2.1⟩
        have hDR (x : d → ℝ) : (fun i => (x i : ℂ)) ∈ D := by
          refine ⟨hRealS₀ x, mem_iInter.mpr (fun k => hAR k x), ?_⟩
          change star (fun i => (x i : ℂ)) ∈ B
          rw [hStarReal]
          exact mem_iInter.mpr (fun k => hAR k x)
        have hG (k : Finset.Iio j) (i : ι) :
            DifferentiableOn ℂ (fun z => G k z i) D :=
          (hAH k i).mono (fun _ hz => mem_iInter.mp hz.2.1 k)
        have hc (i : ι) : DifferentiableOn ℂ (fun z => C j z i) D :=
          (hHol i j).mono (fun _ hz => hz.1.1)
        have hPairDenom (k : Finset.Iio j) : DifferentiableOn ℂ (pair k k) D :=
          composite_reflected_gram_holomorphic _ _ hD hStar (hG k) (hG k)
        let A' := D ∩ ⋂ k : Finset.Iio j, (D ∩ {z | 0 < (pair k k z).re})
        have hA' : IsOpen A' := hD.inter (isOpen_iInter_of_finite fun k =>
          (hPairDenom k).continuousOn.isOpen_inter_preimage hD
            (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const) continuous_re))
        refine ⟨A', hA', fun _ hz => hz.1.1, fun x =>
          ⟨hDR x, mem_iInter.mpr fun k => ⟨hDR x, hPos x k⟩⟩, ?_⟩
        intro i
        have hEq : (fun z => G j z i) = fun z =>
            C j z i - ∑ k : Finset.Iio j,
              (wannierGramPair (G k) (C j) z / pair k k z) * G k z i := by
          funext z
          change compositeResidual W j z i = _
          rw [compositeResidual]
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C, G, pair]
        rw [hEq]
        apply ((hc i).mono inter_subset_left).sub
        apply DifferentiableOn.fun_sum
        intro k _
        have hSub : A' ⊆ D := inter_subset_left
        have hNum := composite_reflected_gram_holomorphic _ _ hD hStar (hG k) hc
        have hDen (z : d → ℂ) (hz : z ∈ A') : pair k k z ≠ 0 :=
          norm_pos_iff.mp ((mem_iInter.mp hz.2 k).2.trans_le (Complex.re_le_norm _))
        have hDiv := (hNum.mono hSub).mul (((hPairDenom k).mono hSub).inv hDen)
        simp only [div_eq_mul_inv]
        exact hDiv.mul ((hG k i).mono hSub)
  choose A hA hAS hAR hAH using hLocal
  let B := ⋂ j, A j
  let D := S₀ ∩ (B ∩ star ⁻¹' B)
  have hB : IsOpen B := isOpen_iInter_of_finite hA
  have hD : IsOpen D := hS₀.inter (hB.inter (hB.preimage continuous_star))
  have hStar (w : d → ℂ) (hw : w ∈ D) : star w ∈ D :=
    ⟨hS₀Star w hw.1, hw.2.2, by simpa using hw.2.1⟩
  have hDR (x : d → ℝ) : (fun i => (x i : ℂ)) ∈ D := by
    refine ⟨hRealS₀ x, mem_iInter.mpr (fun j => hAR j x), ?_⟩
    change star (fun i => (x i : ℂ)) ∈ B
    rw [hStarReal]
    exact mem_iInter.mpr (fun j => hAR j x)
  have hG (j : Fin r) (i : ι) : DifferentiableOn ℂ (fun z => G j z i) D :=
    (hAH j i).mono (fun _ hz => mem_iInter.mp hz.2.1 j)
  have hPair (j k : Fin r) : DifferentiableOn ℂ (pair j k) D :=
    composite_reflected_gram_holomorphic _ _ hD hStar (hG j) (hG k)
  let t := D ∩ ⋂ j : Fin r, (D ∩ {z | 0 < (pair j j z).re})
  have ht : IsOpen t := hD.inter (isOpen_iInter_of_finite fun j =>
    (hPair j j).continuousOn.isOpen_inter_preimage hD
      (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const) continuous_re))
  let V (z : d → ℂ) : Matrix ι (Fin r) ℂ := Matrix.of (fun i j => wannierGramUnit (G j) z i)
  have hVhol (i : ι) (j : Fin r) : DifferentiableOn ℂ (fun z => V z i j) t := by
    intro z hz
    have hNhds := hD.mem_nhds hz.1
    exact (wannier_gram_unit_differentiableAt (G j) z i ((hG j i z hz.1).differentiableAt hNhds)
      ((hPair j j z hz.1).differentiableAt hNhds) (mem_iInter.mp hz.2 j).2).differentiableWithinAt
  have hConj (w : d → ℂ) (k : d) :
      (fun i => conj (Function.update w k (w k + 2 * Real.pi) i)) =
        Function.update (fun i => conj (w i)) k (conj (w k) + 2 * Real.pi) := by
    funext i
    by_cases hi : i = k
    · subst i
      have hPeriod : conj (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.conj_ofReal]
      simp only [Function.update_self, map_add, hPeriod]
    · simp only [Function.update_of_ne hi]
  have hPerG (j : Fin r) (k : d) (z : d → ℂ) :
      G j (Function.update z k (z k + 2 * Real.pi)) = G j z := by
    induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf generalizing z with
    | h j ih =>
        have hPrev (l : Finset.Iio j) (w : d → ℂ) :
            compositeResidual W l (Function.update w k (w k + 2 * Real.pi)) =
              compositeResidual W l w := ih l (Finset.mem_Iio.mp l.property) w
        change compositeResidual W j (Function.update z k (z k + 2 * Real.pi)) =
          compositeResidual W j z
        conv_lhs => rw [compositeResidual]
        conv_rhs => rw [compositeResidual]
        simp only [wannierGramPair, hConj, hPer, hPrev]
  have hVper (z : d → ℂ) (k : d) : V (Function.update z k (z k + 2 * Real.pi)) = V z := by
    ext i j
    simp only [V, Matrix.of_apply, wannierGramUnit, wannierGramPair, hConj, hPerG]
  refine ⟨V, t, ht, fun _ hz => hz.1.1.1, fun x =>
    ⟨hDR x, mem_iInter.mpr fun j => ⟨hDR x, hPos x j⟩⟩, hVhol, hVper, ?_⟩
  intro x
  let z : d → ℂ := fun j => x j
  have hO (j k : Fin r) (hne : j ≠ k) : pair j k z = 0 := by
    change wannierGramPair (G j) (G k) z = 0
    rw [composite_gram_lift_real _ _ x, hResid, hResid]
    exact InnerProductSpace.gramSchmidt_orthogonal ℂ _ hne
  have hEntry (j k : Fin r) : ((V z)ᴴ * V z) j k =
      wannierGramPair (wannierGramUnit (G j)) (wannierGramUnit (G k)) z := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      wannierGramPair, z, Complex.conj_ofReal, Complex.star_def]
  have hOrth : (V z)ᴴ * V z = 1 := by
    ext j k
    rw [hEntry]
    by_cases he : j = k
    · subst k
      rw [wannier_gram_pair_real_self _ x, wannier_gram_unit_real _ x (hNZ x j),
        Complex.ofReal_one, Matrix.one_apply_eq]
    · rw [wannier_gram_units_orthogonal _ _ _ (hO j k he), Matrix.one_apply_ne he]
  have hGfix (j : Fin r) : P z *ᵥ G j z = G j z := by
    induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf with
    | h j ih =>
        have hcol : P z *ᵥ (W z).col j = (W z).col j :=
          congrArg (fun M : Matrix ι (Fin r) ℂ => M.col j) (hFix x)
        have hPrev (k : Finset.Iio j) : P z *ᵥ compositeResidual W k z = compositeResidual W k z :=
          ih k (Finset.mem_Iio.mp k.property)
        change P z *ᵥ compositeResidual W j z = compositeResidual W j z
        conv_lhs => rw [compositeResidual]
        conv_rhs => rw [compositeResidual]
        rw [mulVec_sub, hcol]
        congr 1
        rw [← Matrix.mulVecLin_apply, map_sum]
        simp only [Matrix.mulVecLin_apply, mulVec_smul, hPrev]
  have hVfix : P z * V z = V z := by
    ext i j
    have hForm : (V z).col j = (Complex.sqrt (pair j j z))⁻¹ • G j z := by
      funext i
      simp [V, pair, wannierGramUnit, div_eq_inv_mul]
    have he : P z *ᵥ (V z).col j = (V z).col j := by
      rw [hForm, mulVec_smul, hGfix]
    exact congrFun he i
  refine ⟨hOrth, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro y ⟨c, rfl⟩
    refine ⟨V z *ᵥ c, ?_⟩
    change P z *ᵥ (V z *ᵥ c) = V z *ᵥ c
    rw [mulVec_mulVec, hVfix]
  · have hInv : Function.LeftInverse (fun y : ι → ℂ => (V z)ᴴ *ᵥ y) (V z).mulVecLin := by
      intro c
      change (V z)ᴴ *ᵥ (V z *ᵥ c) = c
      rw [mulVec_mulVec, hOrth, one_mulVec]
    rw [finrank_range_mulVecLin, hRank x, LinearMap.finrank_range_of_inj hInv.injective,
      Module.finrank_pi, Fintype.card_fin]

private lemma composite_mulVec_bound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 1) (v : n → ℂ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, A i j * v j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      simpa only [one_mul] using
        mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma composite_projector_entry_bound {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (hIdem : Q * Q = Q) (hHerm : Q.IsHermitian) :
    ∀ i j, ‖Q i j‖ ≤ 1 := by
  have hRow (i : ι) : (∑ j, ‖Q i j‖ ^ 2) = (Q i i).re := by
    have hPair (j : ι) : Q j i = conj (Q i j) := by
      have h := congrArg (fun M : Matrix ι ι ℂ => M j i) hHerm.eq
      change conj (Q i j) = Q j i at h
      exact h.symm
    have hEntry := congrArg (fun M : Matrix ι ι ℂ => M i i) hIdem
    have hSum : (∑ j, Q i j * conj (Q i j)) = Q i i := by
      rw [Matrix.mul_apply] at hEntry
      calc
        _ = ∑ j, Q i j * Q j i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← hPair j]
        _ = _ := hEntry
    calc
      _ = (∑ j, Q i j * conj (Q i j)).re := by
        simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
          Complex.ofReal_re]
      _ = (Q i i).re := congrArg Complex.re hSum
  have hEntrySquare (i j : ι) : ‖Q i j‖ ^ 2 ≤ (Q i i).re := by
    rw [← hRow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖Q i k‖) (Finset.mem_univ j)
  have hDiagonal (i : ι) : ‖Q i i‖ ≤ 1 := by
    have hSquare := (hEntrySquare i i).trans (Complex.re_le_norm (Q i i))
    by_contra! h
    have hStrict := mul_lt_mul_of_pos_right h (zero_lt_one.trans h)
    exact (not_lt_of_ge hSquare) (by simpa only [one_mul, pow_two] using hStrict)
  have hEntry (i j : ι) : ‖Q i j‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    exact (hEntrySquare i j).trans ((Complex.re_le_norm _).trans (hDiagonal i))
  exact hEntry

/-- A continuous orthonormal seed for a three-dimensional rank-`r` projector
gives a periodic holomorphic orthonormal frame with common exponential
Wannier decay in all three lattice directions. -/
theorem wannier_three_dimensional_composite_localization {ι : Type*} [Fintype ι] {r : ℕ}
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ)
    (U : ι → Fin r → C(UnitAddTorus (Fin 3), ℂ))
    (hIdem : ∀ x : Fin 3 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hHerm : ∀ x : Fin 3 → ℝ, (P (fun j => x j)).IsHermitian)
    (hRank : ∀ x : Fin 3 → ℝ, (P (fun j => x j)).rank = r)
    (hFix : ∀ x : Fin 3 → ℝ,
      P (fun j => x j) * Matrix.of (fun i k => U i k (wannierAngularTorus x)) =
        Matrix.of (fun i k => U i k (wannierAngularTorus x)))
    (hOrtho : ∀ x : Fin 3 → ℝ,
      let F : Matrix ι (Fin r) ℂ := Matrix.of (fun i k => U i k (wannierAngularTorus x))
      Fᴴ * F = 1)
    (hPer : ∀ (z : Fin 3 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin r) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin r) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  let D : ℝ := Fintype.card ι + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < D⁻¹ := inv_pos.mpr hD
  have hUpper (x : Fin 3 → ℝ) (v : ι → ℂ) :
      ‖P (fun j => x j) *ᵥ v‖ ≤ D * ‖v‖ :=
    (composite_mulVec_bound _ (composite_projector_entry_bound _ (hIdem x) (hHerm x)) v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hLower (x : Fin 3 → ℝ) (v : Fin r → ℂ) :
      D⁻¹ * ‖v‖ ≤ ‖Matrix.of (fun i k => U i k (wannierAngularTorus x)) *ᵥ v‖ := by
    let F : Matrix ι (Fin r) ℂ := Matrix.of (fun i k => U i k (wannierAngularTorus x))
    have hEntry (i : ι) (j : Fin r) : ‖F i j‖ ≤ 1 := by
      have he := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A j j) (hOrtho x)
      change ((Fᴴ * F) j j) = (1 : Matrix (Fin r) (Fin r) ℂ) j j at he
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at he
      have hSum : (∑ k, ‖F k j‖ ^ 2) = 1 := by
        apply Complex.ofReal_injective
        simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_one]
        simpa only [Matrix.conjTranspose_apply, Complex.star_def] using he
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, ← hSum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖F k j‖) (Finset.mem_univ i)
    have hFAdj (i : Fin r) (j : ι) : ‖Fᴴ i j‖ ≤ 1 := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using hEntry j i
    have hBack : Fᴴ *ᵥ (F *ᵥ v) = v := by
      rw [mulVec_mulVec, hOrtho x, one_mulVec]
    have hBound := composite_mulVec_bound (Fᴴ) hFAdj (F *ᵥ v)
    rw [hBack] at hBound
    have hBound' : ‖v‖ ≤ D * ‖F *ᵥ v‖ := hBound.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    calc
      D⁻¹ * ‖v‖ ≤ D⁻¹ * (D * ‖F *ᵥ v‖) := mul_le_mul_of_nonneg_left hBound' hA.le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  obtain ⟨W, hWper, hWhol, hWreal⟩ :=
    wannier_projected_fourier_frame P U hA hD hIdem hFix hLower hUpper hPer s hHol
  obtain ⟨V, t, ht, hts, htReal, hVhol, hVper, hVframe⟩ :=
    wannier_reflected_gram_schmidt_frame P W s hs hReal hWhol hWper hRank
      (fun x => (hWreal x).1) (fun x => (hWreal x).2)
  let pack (p : ℂ × (ℂ × ℂ)) : Fin 3 → ℂ := ![p.1, p.2.1, p.2.2]
  let v (p : ℂ × (ℂ × ℂ)) (ij : ι × Fin r) := V (pack p) ij.1 ij.2
  have hPack : Differentiable ℂ pack := by
    intro p
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j
    · exact differentiableAt_fst
    · change DifferentiableAt ℂ (fun q : ℂ × (ℂ × ℂ) => q.2.1) p
      exact differentiableAt_fst.comp p differentiableAt_snd
    · change DifferentiableAt ℂ (fun q : ℂ × (ℂ × ℂ) => q.2.2) p
      exact differentiableAt_snd.comp p differentiableAt_snd
  have hRP (x y z : ℝ) : pack (x, y, z) ∈ t := by
    have he : pack (x, y, z) = fun i => ((![x, y, z] : Fin 3 → ℝ) i : ℂ) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact htReal _
  have hX (y z : ℂ) : Function.Periodic (fun x => v (x, y, z)) (2 * Real.pi : ℂ) := by
    intro x
    have he : pack (x + 2 * Real.pi, y, z) = Function.update (pack (x, y, z)) 0
        (pack (x, y, z) 0 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2)
      ((congrArg V he).trans (hVper _ _))
  have hY (x z : ℂ) : Function.Periodic (fun y => v (x, y, z)) (2 * Real.pi : ℂ) := by
    intro y
    have he : pack (x, y + 2 * Real.pi, z) = Function.update (pack (x, y, z)) 1
        (pack (x, y, z) 1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2)
      ((congrArg V he).trans (hVper _ _))
  have hZ (x y : ℂ) : Function.Periodic (fun z => v (x, y, z)) (2 * Real.pi : ℂ) := by
    intro z
    have he : pack (x, y, z + 2 * Real.pi) = Function.update (pack (x, y, z)) 2
        (pack (x, y, z) 2 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2)
      ((congrArg V he).trans (hVper _ _))
  obtain ⟨a, M, ha, hM, hDecay⟩ := wannier_three_dimensional_joint_frame_decay v
    (pack ⁻¹' t) (ht.preimage hPack.continuous) hRP hX hY hZ
    (fun ij => (hVhol ij.1 ij.2).comp hPack.differentiableOn (fun _ hz => hz))
  exact ⟨V, t, a, M, ht, hts, htReal, hVhol, hVper, hVframe, ha, hM, fun i j => hDecay (i, j)⟩

end Coelestis.SolidElectronic
