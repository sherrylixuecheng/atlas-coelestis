import Coelestis.SolidElectronic.WannierOrthogonalComplementLocalization
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# BS-15 · A generic constant seed for three-dimensional bands of complex rank at least two

At any momentum a complex matrix of rank at least two has a nonzero
two-by-two minor. On each minor chart, Cramer's rule reconstructs the
two pivot coordinates of a vector in the kernel from its remaining
coordinates. Two complex input coordinates can hold the three real
momentum parameters and one unused real parameter. The resulting
equal-dimensional map has a singular derivative everywhere on its
chart, since it ignores the unused imaginary coordinate. Sard's
fixed-dimension result gives Haar measure zero for each image. A finite
union contains all seeds that are killed at some momentum.

For an idempotent periodic family, projection and normalization of a
seed outside this union supply a global smooth periodic unit section.
This is the dimension-three nonvanishing step. For the low-dimensional
Bloch-bundle obstruction and the topological rank reduction see Panati,
https://arxiv.org/abs/math-ph/0601034.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

private lemma wannier_exists_nonzero_minor {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hRank : 2 ≤ M.rank) :
    ∃ c d a b : ι, a ≠ b ∧ M c a * M d b - M c b * M d a ≠ 0 := by
  classical
  have hpivot : ∃ c a, M c a ≠ 0 := by
    by_contra! h
    have hz : M = 0 := by ext i j; exact h i j
    rw [hz, Matrix.rank_zero] at hRank
    omega
  obtain ⟨c, a, hca⟩ := hpivot
  by_contra! h
  have hSpan : Submodule.span ℂ (Set.range M.col) ≤ Submodule.span ℂ {M.col a} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨M c b / M c a, ?_⟩
    funext d
    by_cases hab : a = b
    · subst b
      change M c a / M c a * M d a = M d a
      rw [div_self hca, one_mul]
    · have he : M c a * M d b = M c b * M d a := sub_eq_zero.mp (h c d a b hab)
      change (M c b / M c a) * M d a = M d b
      rw [div_mul_eq_mul_div₀]
      exact (div_eq_iff hca).mpr (he.symm.trans (mul_comm _ _))
  have hDim := Submodule.finrank_mono hSpan
  rw [Matrix.finrank_span_range_col] at hDim
  have hCol : M.col a ≠ 0 := fun h => hca (congrFun h c)
  have hOne : Module.finrank ℂ (Submodule.span ℂ {M.col a}) = 1 :=
    finrank_span_singleton (K := ℂ) hCol
  omega

private def minorMomentum {ι : Type*} (a b : ι) (w : ι → ℂ) : ℝ × (ℝ × ℝ) :=
  ((w a).re, (w a).im, (w b).re)

private noncomputable def minorTail {ι : Type*} [DecidableEq ι] (a b : ι) (w : ι → ℂ) : ι → ℂ :=
  fun j => if j = a ∨ j = b then 0 else w j

private noncomputable def wannierMinorDet {ι : Type*}
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (c d a b : ι) (w : ι → ℂ) : ℂ :=
  let M := Q (minorMomentum a b w)
  M c a * M d b - M c b * M d a

private noncomputable def wannierMinorKernelGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (c d a b : ι) (w : ι → ℂ) : ι → ℂ :=
  let M := Q (minorMomentum a b w)
  let g := M *ᵥ minorTail a b w
  let det := wannierMinorDet Q c d a b w
  fun j =>
    if j = a then (M c b * g d - M d b * g c) / det
    else if j = b then (M d a * g c - M c a * g d) / det
    else w j

private theorem wannier_minor_graph_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun p => Q p i j))
    (c d a b : ι) (hab : a ≠ b) :
    volume (wannierMinorKernelGraph Q c d a b '' {w | wannierMinorDet Q c d a b w ≠ 0}) = 0 := by
  let f := wannierMinorKernelGraph Q c d a b
  let δ := wannierMinorDet Q c d a b
  let D : Set (ι → ℂ) := {w | δ w ≠ 0}
  let T := minorMomentum a b
  let η : ι → ℂ := Pi.single b Complex.I
  have hMomentum : Differentiable ℝ T :=
    (Complex.reCLM.differentiable.comp (differentiable_apply a)).prodMk
      ((Complex.imCLM.differentiable.comp (differentiable_apply a)).prodMk
        (Complex.reCLM.differentiable.comp (differentiable_apply b)))
  have hM (i j : ι) : Differentiable ℝ (fun w => Q (T w) i j) := (hDiff i j).comp hMomentum
  have hδ : Differentiable ℝ δ := ((hM c a).mul (hM d b)).sub ((hM c b).mul (hM d a))
  have hTail (j : ι) : Differentiable ℝ (fun w => minorTail a b w j) := by
    by_cases h : j = a ∨ j = b
    · simpa only [minorTail, if_pos h] using (differentiable_const (c := (0 : ℂ)))
    · simpa only [minorTail, if_neg h] using (differentiable_apply (𝕜 := ℝ) j)
  let g (w : ι → ℂ) := Q (T w) *ᵥ minorTail a b w
  have hg (i : ι) : Differentiable ℝ (fun w => g w i) := by
    change Differentiable ℝ (fun w => ∑ j, Q (T w) i j * minorTail a b w j)
    exact Differentiable.fun_sum fun j _ => (hM i j).mul (hTail j)
  have hf (w : ι → ℂ) (hw : w ∈ D) : DifferentiableAt ℝ f w := by
    apply differentiableAt_pi.mpr
    intro j
    by_cases ha : j = a
    · simp only [f, wannierMinorKernelGraph, if_pos ha]
      simp only [div_eq_mul_inv]
      exact (((hM c b w).mul (hg d w)).sub ((hM d b w).mul (hg c w))).mul ((hδ w).inv hw)
    · by_cases hb : j = b
      · simp only [f, wannierMinorKernelGraph, if_neg ha, if_pos hb]
        simp only [div_eq_mul_inv]
        exact (((hM d a w).mul (hg c w)).sub ((hM c a w).mul (hg d w))).mul ((hδ w).inv hw)
      · simp only [f, wannierMinorKernelGraph, if_neg ha, if_neg hb]
        exact differentiableAt_apply j w
  have hη : η ≠ 0 := by
    intro h
    have h := congrFun h b
    simpa [η, Complex.I_ne_zero] using h
  have hFlat (w : ι → ℂ) (t : ℝ) : f (w + t • η) = f w := by
    have hT : T (w + t • η) = T w := by
      simp [T, minorMomentum, η, hab, Complex.real_smul, Complex.mul_re, Pi.add_apply, Pi.smul_apply]
    have hV : minorTail a b (w + t • η) = minorTail a b w := by
      funext j
      by_cases hj : j = a ∨ j = b
      · simp only [minorTail, if_pos hj]
      · have hb : j ≠ b := fun h => hj (Or.inr h)
        simp [minorTail, hj, η, hb]
    have hT' : minorMomentum a b (w + t • η) = minorMomentum a b w := hT
    funext j
    by_cases ha : j = a
    · simp only [f, wannierMinorKernelGraph, if_pos ha, hT', hV, wannierMinorDet]
    · by_cases hb : j = b
      · simp only [f, wannierMinorKernelGraph, if_neg ha, if_pos hb, hT', hV, wannierMinorDet]
      · simp [f, wannierMinorKernelGraph, ha, hb, η]
  have hDet (w : ι → ℂ) (hw : w ∈ D) : (fderiv ℝ f w).det = 0 := by
    have hLine : HasDerivAt (fun t : ℝ => w + t • η) η 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const η).const_add w)
    have he : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • η) := by
      simpa only [zero_smul, add_zero] using (hf w hw).hasFDerivAt
    have hComp := he.comp_hasDerivAt 0 hLine
    change HasDerivAt (fun t : ℝ => f (w + t • η)) (fderiv ℝ f w η) 0 at hComp
    have hh := hComp.deriv
    rw [show (fun t : ℝ => f (w + t • η)) = fun _ => f w from funext (hFlat w), deriv_const] at hh
    change ((fderiv ℝ f w).toLinearMap).det = 0
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hBot
    have hm : η ∈ LinearMap.ker (fderiv ℝ f w).toLinearMap := hh.symm
    rw [hBot, Submodule.mem_bot] at hm
    exact hη hm
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun w hw => (hf w hw).hasFDerivAt.hasFDerivWithinAt) hDet

/-- A differentiable matrix family on three real coordinates with
complex rank at least two admits a constant vector that avoids every kernel. -/
theorem wannier_exists_constant_seed_avoiding_all_kernels {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun p => Q p i j))
    (hRank : ∀ p, 2 ≤ (Q p).rank) :
    ∃ v : ι → ℂ, ∀ p, Q p *ᵥ v ≠ 0 := by
  classical
  let Index := {q : ι × (ι × (ι × ι)) // q.2.2.1 ≠ q.2.2.2}
  let bad (i : Index) : Set (ι → ℂ) :=
    wannierMinorKernelGraph Q i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2 ''
      {w | wannierMinorDet Q i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2 w ≠ 0}
  have hNull (i : Index) : volume (bad i) = 0 :=
    wannier_minor_graph_null Q hDiff _ _ _ _ i.property
  have hUnion : volume (⋃ i, bad i) = 0 := measure_iUnion_null_iff.mpr hNull
  have hCover (p : ℝ × (ℝ × ℝ)) (v : ι → ℂ) (hv : Q p *ᵥ v = 0) :
      v ∈ ⋃ i, bad i := by
    let M := Q p
    obtain ⟨c, d, a, b, hab, hminor⟩ := wannier_exists_nonzero_minor M (hRank p)
    let idx : Index := ⟨(c, d, a, b), hab⟩
    let w (j : ι) : ℂ :=
      if j = a then (p.1 : ℂ) + (p.2.1 : ℂ) * I
      else if j = b then p.2.2 else v j
    have hT : minorMomentum a b w = p := by
      rcases p with ⟨x, y, z⟩
      simp [minorMomentum, w, hab, Ne.symm hab, Complex.mul_re, Complex.mul_im]
    refine mem_iUnion.mpr ⟨idx, w, ?_, ?_⟩
    · change wannierMinorDet Q c d a b w ≠ 0
      simpa only [wannierMinorDet, hT, M] using hminor
    · have hTail : minorTail a b w = minorTail a b v := by
        funext j
        by_cases hj : j = a ∨ j = b
        · simp only [minorTail, if_pos hj]
        · have ha : j ≠ a := fun h => hj (Or.inl h)
          have hb : j ≠ b := fun h => hj (Or.inr h)
          simp only [minorTail, if_neg hj, w, if_neg ha, if_neg hb]
      have he : v = Pi.single a (v a) + Pi.single b (v b) + minorTail a b v := by
        funext j
        by_cases ha : j = a
        · subst j
          simp [minorTail, Pi.single_eq_of_ne hab, hab, Ne.symm hab]
        · by_cases hb : j = b
          · subst j
            simp [minorTail, Pi.single_eq_of_ne (Ne.symm hab), hab, Ne.symm hab]
          · simp [minorTail, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, ha, hb]
      let g := M *ᵥ minorTail a b v
      have hRow (i : ι) : M i a * v a + M i b * v b + g i = 0 := by
        have hv' : M *ᵥ v = 0 := hv
        rw [he, mulVec_add, mulVec_add, mulVec_single, mulVec_single] at hv'
        rw [mul_comm (M i a) (v a), mul_comm (M i b) (v b)]
        simpa [g, Matrix.col_apply] using congrFun hv' i
      have hCramerA :
          (M c b * g d - M d b * g c) / (M c a * M d b - M c b * M d a) = v a := by
        apply (div_eq_iff hminor).mpr
        linear_combination M c b * hRow d - M d b * hRow c
      have hCramerB :
          (M d a * g c - M c a * g d) / (M c a * M d b - M c b * M d a) = v b := by
        apply (div_eq_iff hminor).mpr
        linear_combination M d a * hRow c - M c a * hRow d
      change wannierMinorKernelGraph Q c d a b w = v
      funext j
      by_cases ha : j = a
      · subst j
        simpa only [wannierMinorKernelGraph, if_pos rfl, wannierMinorDet, hT, hTail, M, g] using hCramerA
      · by_cases hb : j = b
        · subst j
          simpa only [wannierMinorKernelGraph, if_neg (Ne.symm hab), if_true, wannierMinorDet,
            hT, hTail, M, g] using hCramerB
        · simp only [wannierMinorKernelGraph, if_neg ha, if_neg hb, w]
  by_contra! h
  have he : (⋃ i, bad i) = (univ : Set (ι → ℂ)) := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨p, hp⟩ := h v
    exact hCover p v hp
  rw [he] at hUnion
  exact (ne_of_gt (isOpen_univ.measure_pos (volume : Measure (ι → ℂ)) univ_nonempty)) hUnion

private theorem wannier_normalize_periodic_fixed_vector {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (w : ℝ × (ℝ × ℝ) → ι → ℂ)
    (hw : ∀ i, ContDiff ℝ 2 (fun p => w p i)) (hwNZ : ∀ p, w p ≠ 0)
    (hwFix : ∀ p, Q p *ᵥ w p = w p)
    (hX : ∀ y z, Function.Periodic (fun x => w (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => w (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => w (x, y, z)) 1) :
    ∃ u : ℝ × (ℝ × ℝ) → ι → ℂ, ContDiff ℝ 2 u ∧
      (∀ y z, Function.Periodic (fun x => u (x, y, z)) 1) ∧
      (∀ x z, Function.Periodic (fun y => u (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) ∧
      ∀ p, (∑ i, conj (u p i) * u p i) = 1 ∧ Q p *ᵥ u p = u p := by
  classical
  let norm2 (p : ℝ × (ℝ × ℝ)) : ℝ := ∑ i, ‖w p i‖ ^ 2
  have hNormC : ContDiff ℝ 2 norm2 :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (hw i)
  have hNormPos (p : ℝ × (ℝ × ℝ)) : 0 < norm2 p := by
    obtain ⟨i, hi⟩ : ∃ i, w p i ≠ 0 := by
      by_contra! hn
      exact hwNZ p (funext hn)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖w p j‖) (Finset.mem_univ i))
  let scale (p : ℝ × (ℝ × ℝ)) : ℝ := (Real.sqrt (norm2 p))⁻¹
  have hScale : ContDiff ℝ 2 scale :=
    (hNormC.sqrt (fun p => (hNormPos p).ne')).inv (fun p => (Real.sqrt_pos.2 (hNormPos p)).ne')
  let u (p : ℝ × (ℝ × ℝ)) (i : ι) : ℂ := (scale p : ℂ) * w p i
  have hu : ContDiff ℝ 2 u :=
    contDiff_pi.mpr fun i => (Complex.ofRealCLM.contDiff.comp hScale).mul (hw i)
  refine ⟨u, hu, ?_, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · intro y z x
    simp only [u, scale, norm2, hX y z x]
  · intro x z y
    simp only [u, scale, norm2, hY x z y]
  · intro x y z
    simp only [u, scale, norm2, hZ x y z]
  · have hSquare : scale p ^ 2 * norm2 p = 1 := by
      rw [show scale p = (Real.sqrt (norm2 p))⁻¹ from rfl, inv_pow,
        Real.sq_sqrt (hNormPos p).le, inv_mul_cancel₀ (hNormPos p).ne']
    calc
      _ = ∑ i, (((scale p ^ 2 : ℝ) : ℂ) * ((‖w p i‖ ^ 2 : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        simp only [u, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      _ = 1 := by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
        change ((scale p ^ 2 * norm2 p : ℝ) : ℂ) = 1
        rw [hSquare, Complex.ofReal_one]
  · change Q p *ᵥ ((scale p : ℂ) • w p) = (scale p : ℂ) • w p
    rw [mulVec_smul, hwFix p]

/-- Projecting a generic constant seed and normalizing it gives a smooth
unit section for a periodic idempotent family of rank at least two. -/
theorem wannier_periodic_projector_has_smooth_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hIdem : ∀ p, Q p * Q p = Q p) (hRank : ∀ p, 2 ≤ (Q p).rank)
    (hX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1) :
    ∃ u : ℝ × (ℝ × ℝ) → ι → ℂ, ContDiff ℝ 2 u ∧
      (∀ y z, Function.Periodic (fun x => u (x, y, z)) 1) ∧
      (∀ x z, Function.Periodic (fun y => u (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) ∧
      ∀ p, (∑ i, conj (u p i) * u p i) = 1 ∧ Q p *ᵥ u p = u p := by
  classical
  have hEntry (i j : ι) : ContDiff ℝ 2 (fun p => Q p i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp hSmooth) i)) j
  obtain ⟨v, hv⟩ := wannier_exists_constant_seed_avoiding_all_kernels Q
    (fun i j => (hEntry i j).differentiable (by norm_num)) hRank
  let w (p : ℝ × (ℝ × ℝ)) := Q p *ᵥ v
  have hw (i : ι) : ContDiff ℝ 2 (fun p => w p i) := by
    change ContDiff ℝ 2 (fun p => ∑ j, Q p i j * v j)
    exact ContDiff.sum fun j _ => (hEntry i j).mul contDiff_const
  exact wannier_normalize_periodic_fixed_vector Q w hw hv
    (fun p => by dsimp only [w]; rw [mulVec_mulVec, hIdem p])
    (fun y z x => by simp only [w, hX y z x])
    (fun x z y => by simp only [w, hY x z y])
    (fun x y z => by simp only [w, hZ x y z])

private theorem wannier_framed_remainder_rank {ι : Type*} [Fintype ι] {r : ℕ}
    (P : Matrix ι ι ℂ) (U : Matrix ι (Fin r) ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P)
    (hU : Uᴴ * U = 1) (hFix : P * U = U) :
    let A := U * Uᴴ
    let B := P - A
    B.IsHermitian ∧ B * B = B ∧ P.rank = r + B.rank ∧ A * B = 0 ∧ P * B = B := by
  let A := U * Uᴴ
  let B := P - A
  have hAA : A * A = A := by
    dsimp only [A]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hPA : P * A = A := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, hFix]
  have hAP : A * P = A := by
    have h : Uᴴ * P = Uᴴ := by
      have he := congrArg (fun W : Matrix ι (Fin r) ℂ => Wᴴ) hFix
      simpa only [Matrix.conjTranspose_mul, hP.eq] using he
    dsimp only [A]
    rw [Matrix.mul_assoc, h]
  have hAB : A * B = 0 := by
    dsimp only [B]
    rw [Matrix.mul_sub, hAP, hAA, sub_self]
  have hPB : P * B = B := by
    dsimp only [B]
    rw [Matrix.mul_sub, hPP, hPA]
  have hBB : B * B = B := by
    change (P - A) * B = B
    rw [Matrix.sub_mul, hPB, hAB, sub_zero]
  have hBH : B.IsHermitian := by
    change (P - U * Uᴴ)ᴴ = _
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP.eq, B, A]
  have hRankA : A.rank = r := by
    have hAU : A * U = U := by
      dsimp only [A]
      rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have hRange : A.mulVecLin.range = U.mulVecLin.range := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨Uᴴ *ᵥ w, ?_⟩
        change U *ᵥ (Uᴴ *ᵥ w) = A *ᵥ w
        rw [mulVec_mulVec] <;> rfl
      · rintro ⟨w, rfl⟩
        refine ⟨U *ᵥ w, ?_⟩
        change A *ᵥ (U *ᵥ w) = U *ᵥ w
        rw [mulVec_mulVec, hAU]
    have hInv : Function.LeftInverse (fun y : ι → ℂ => Uᴴ *ᵥ y) U.mulVecLin := by
      intro w
      change Uᴴ *ᵥ (U *ᵥ w) = w
      rw [mulVec_mulVec, hU, one_mulVec]
    rw [← finrank_range_mulVecLin, hRange, LinearMap.finrank_range_of_inj hInv.injective,
      Module.finrank_pi, Fintype.card_fin]
  have hDisj : Disjoint A.mulVecLin.range B.mulVecLin.range := by
    apply Submodule.disjoint_def.mpr
    intro w hw hw'
    obtain ⟨x, hx⟩ := hw
    obtain ⟨y, hy⟩ := hw'
    change A *ᵥ x = w at hx
    change B *ᵥ y = w at hy
    have ha : A *ᵥ w = w := by rw [← hx, mulVec_mulVec, hAA]
    have hb : A *ᵥ w = 0 := by rw [← hy, mulVec_mulVec, hAB, zero_mulVec]
    exact ha.symm.trans hb
  have hSup : A.mulVecLin.range ⊔ B.mulVecLin.range = P.mulVecLin.range := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, ⟨x, hx⟩, b, ⟨y, hy⟩, rfl⟩ := Submodule.mem_sup.mp hw
      change A *ᵥ x = a at hx
      change B *ᵥ y = b at hy
      refine ⟨a + b, ?_⟩
      change P *ᵥ (a + b) = _
      simp only [← hx, ← hy, mulVec_add, mulVec_mulVec, hPA, hPB]
    · rintro ⟨w, rfl⟩
      refine Submodule.mem_sup.mpr ⟨A *ᵥ w, ⟨w, rfl⟩, B *ᵥ w, ⟨w, rfl⟩, ?_⟩
      change A *ᵥ w + B *ᵥ w = P *ᵥ w
      rw [← Matrix.add_mulVec, show A + B = P by dsimp only [B]; abel]
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  rw [hSup, hDisj.eq_bot, finrank_bot, add_zero,
    finrank_range_mulVecLin, finrank_range_mulVecLin, finrank_range_mulVecLin, hRankA] at hDim
  exact ⟨hBH, hBB, hDim, hAB, hPB⟩

/-- Repeated projection of generic constant seeds gives a global C²
orthonormal frame for all but one column of a three-dimensional band. -/
theorem wannier_periodic_projector_has_smooth_partial_frame {ι : Type*} [Fintype ι] (r : ℕ)
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1) :
    ∃ U : ℝ × (ℝ × ℝ) → Matrix ι (Fin r) ℂ, ContDiff ℝ 2 U ∧
      (∀ y z, Function.Periodic (fun x => U (x, y, z)) 1) ∧
      (∀ x z, Function.Periodic (fun y => U (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => U (x, y, z)) 1) ∧
      ∀ p, (U p)ᴴ * U p = 1 ∧ P p * U p = U p := by
  classical
  induction r generalizing P with
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, ?_⟩
    intro p
    constructor
    · ext i j
      exact Fin.elim0 i
    · exact Matrix.mul_zero _
  | succ r ih =>
    obtain ⟨u, hu, huX, huY, huZ, huProp⟩ := wannier_periodic_projector_has_smooth_unit_section
      P hSmooth hIdem (fun p => by rw [hRank p]; omega) hX hY hZ
    let E (p : ℝ × (ℝ × ℝ)) : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ => u p i
    have hEOrtho (p) : (E p)ᴴ * E p = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using (huProp p).1
    have hEFix (p) : P p * E p = E p := by
      ext i j
      exact congrFun (huProp p).2 i
    let A (p : ℝ × (ℝ × ℝ)) := E p * (E p)ᴴ
    let B (p : ℝ × (ℝ × ℝ)) := P p - A p
    have hBlock (p : ℝ × (ℝ × ℝ)) := wannier_framed_remainder_rank
      (P p) (E p) (hHerm p) (hIdem p) (hEOrtho p) (hEFix p)
    have hBRank (p : ℝ × (ℝ × ℝ)) : (B p).rank = r + 1 := by
      have h := (hBlock p).2.2.1
      change (P p).rank = 1 + (B p).rank at h
      rw [hRank p] at h
      omega
    have hBSmooth : ContDiff ℝ 2 B := by
      apply hSmooth.sub
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      change ContDiff ℝ 2 (fun p => ∑ _ : Fin 1, u p i * conj (u p j))
      exact ContDiff.sum fun _ _ =>
        ((contDiff_pi.mp hu) i).mul (Complex.conjCLE.contDiff.comp ((contDiff_pi.mp hu) j))
    have hBX y z : Function.Periodic (fun x => B (x, y, z)) 1 := fun x => by
      simp only [B, A, E, hX y z x, huX y z x]
    have hBY x z : Function.Periodic (fun y => B (x, y, z)) 1 := fun y => by
      simp only [B, A, E, hY x z y, huY x z y]
    have hBZ x y : Function.Periodic (fun z => B (x, y, z)) 1 := fun z => by
      simp only [B, A, E, hZ x y z, huZ x y z]
    obtain ⟨W, hW, hWX, hWY, hWZ, hWProp⟩ := ih B hBSmooth hBRank
      (fun p => (hBlock p).1) (fun p => (hBlock p).2.1) hBX hBY hBZ
    let F (p : ℝ × (ℝ × ℝ)) : Matrix ι (Fin (r + 1)) ℂ :=
      Matrix.of fun i => Fin.cases (u p i) (W p i)
    have hF : ContDiff ℝ 2 F := by
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      refine Fin.cases ((contDiff_pi.mp hu) i)
        (fun k => (contDiff_pi.mp ((contDiff_pi.mp hW) i)) k) j
    refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
    · intro y z x
      simp only [F, huX y z x, hWX y z x]
    · intro x z y
      simp only [F, huY x z y, hWY x z y]
    · intro x y z
      simp only [F, huZ x y z, hWZ x y z]
    · intro p
      have hPW : P p * W p = W p := by
        rw [← (hWProp p).2, ← Matrix.mul_assoc,
          show P p * B p = B p from (hBlock p).2.2.2.2]
      have hAW : A p * W p = 0 := by
        rw [← (hWProp p).2, ← Matrix.mul_assoc,
          show A p * B p = 0 from (hBlock p).2.2.2.1, Matrix.zero_mul]
      have hAdj : (E p)ᴴ * W p = 0 := by
        have he := congrArg (fun M : Matrix ι (Fin r) ℂ => (E p)ᴴ * M) hAW
        rw [← Matrix.mul_assoc, show (E p)ᴴ * A p = (E p)ᴴ by
          dsimp only [A]
          rw [← Matrix.mul_assoc, hEOrtho p, Matrix.one_mul], Matrix.mul_zero] at he
        exact he
      have hCross (j : Fin r) : (∑ i, conj (u p i) * W p i j) = 0 := by
        simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using
          congrArg (fun M : Matrix (Fin 1) (Fin r) ℂ => M 0 j) hAdj
      have hCross' (j : Fin r) : (∑ i, conj (W p i j) * u p i) = 0 := by
        simpa [map_sum, map_mul, mul_comm] using congrArg (starRingEnd ℂ) (hCross j)
      constructor
      · ext i j
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases ?_ (fun b => ?_) j
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using (huProp p).1
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
              Matrix.one_apply_ne (Fin.succ_ne_zero b).symm] using hCross b
        · refine Fin.cases ?_ (fun b => ?_) j
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
              Matrix.one_apply_ne (Fin.succ_ne_zero a)] using hCross' a
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a b) (hWProp p).1
      · ext i j
        refine Fin.cases ?_ (fun a => ?_) j
        · exact congrFun (huProp p).2 i
        · exact congrArg (fun M : Matrix ι (Fin r) ℂ => M i a) hPW

private lemma wannier_descend_three_periodic {E : Type*} [TopologicalSpace E]
    (u : ℝ × (ℝ × ℝ) → E) (hu : Continuous u)
    (hX : ∀ y z, Function.Periodic (fun x => u (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => u (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) :
    ∃ g : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), E),
      ∀ p, g (wannierUnitThreeTorus p) = u p := by
  let v (x y : ℝ) : UnitAddCircle → E := (hZ x y).lift
  have hv (x : ℝ) (z : UnitAddCircle) : Function.Periodic (fun y => v x y z) 1 := by
    induction z using QuotientAddGroup.induction_on with
    | H z => exact hY x z
  let w (x : ℝ) (y z : UnitAddCircle) := (hv x z).lift y
  have hw (y z : UnitAddCircle) : Function.Periodic (fun x => w x y z) 1 := by
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      induction z using QuotientAddGroup.induction_on with
      | H z => exact hX y z
  let g (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := (hw q.2.1 q.2.2).lift q.1
  let c (x : ℝ) : UnitAddCircle := x
  have hc : Continuous c := AddCircle.continuous_mk' 1
  have hOpen : IsOpenMap c := QuotientAddGroup.isOpenMap_coe
  have hSurj : Function.Surjective c :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).surjective
  have hQuot : IsQuotientMap (Prod.map c (Prod.map c c)) :=
    (hOpen.prodMap (hOpen.prodMap hOpen)).isQuotientMap
      (hc.prodMap (hc.prodMap hc)) (hSurj.prodMap (hSurj.prodMap hSurj))
  have hCont : Continuous g := by
    apply hQuot.continuous_iff.mpr
    change Continuous u
    exact hu
  exact ⟨⟨g, hCont⟩, fun _ => rfl⟩

/-- An arbitrary finite-rank periodic three-dimensional projector has a continuous
full orthonormal frame when its three coordinate-face trace fluxes vanish. -/
theorem wannier_composite_section_of_zero_face_flux {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin (r + 1)) ℂ),
      ∀ p, let V := v (wannierUnitThreeTorus p)
        Vᴴ * V = 1 ∧ P p * V = V := by
  obtain ⟨U, hU, hUX, hUY, hUZ, hUProp⟩ :=
    wannier_periodic_projector_has_smooth_partial_frame r P hSmooth hRank hHerm hIdem hPerX hPerY hPerZ
  obtain ⟨u, hu⟩ := wannier_descend_three_periodic U hU.continuous hUX hUY hUZ
  have he : (fun p => u (wannierUnitThreeTorus p)) = U := funext hu
  have hSmoothU : ContDiff ℝ 2 (fun p => u (wannierUnitThreeTorus p)) := by rw [he]; exact hU
  have hOrthoU (p : ℝ × (ℝ × ℝ)) :
      (u (wannierUnitThreeTorus p))ᴴ * u (wannierUnitThreeTorus p) = 1 := by
    simpa only [hu p] using (hUProp p).1
  have hFixU (p : ℝ × (ℝ × ℝ)) : P p * u (wannierUnitThreeTorus p) = u (wannierUnitThreeTorus p) := by
    simpa only [hu p] using (hUProp p).2
  exact wannier_composite_section_of_codimension_one P hSmooth hRank hHerm hIdem
    hPerX hPerY hPerZ u hSmoothU hOrthoU hFixU hFluxX hFluxY hFluxZ

/-- A compatible holomorphic continuation gives an exponentially localized composite
Wannier frame when the three coordinate-face trace fluxes vanish. -/
theorem wannier_composite_localization_of_zero_face_flux {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0)
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      P (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = H (fun j => x j)) :
    ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin (r + 1)) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (H (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  obtain ⟨U, hU, hUX, hUY, hUZ, hUProp⟩ :=
    wannier_periodic_projector_has_smooth_partial_frame r P hSmooth hRank hHerm hIdem hPerX hPerY hPerZ
  obtain ⟨u, hu⟩ := wannier_descend_three_periodic U hU.continuous hUX hUY hUZ
  have he : (fun p => u (wannierUnitThreeTorus p)) = U := funext hu
  have hSmoothU : ContDiff ℝ 2 (fun p => u (wannierUnitThreeTorus p)) := by rw [he]; exact hU
  have hOrthoU (p : ℝ × (ℝ × ℝ)) :
      (u (wannierUnitThreeTorus p))ᴴ * u (wannierUnitThreeTorus p) = 1 := by
    simpa only [hu p] using (hUProp p).1
  have hFixU (p : ℝ × (ℝ × ℝ)) : P p * u (wannierUnitThreeTorus p) = u (wannierUnitThreeTorus p) := by
    simpa only [hu p] using (hUProp p).2
  exact wannier_composite_localization_of_codimension_one P hSmooth hRank hHerm hIdem
    hPerX hPerY hPerZ u hSmoothU hOrthoU hFixU hFluxX hFluxY hFluxZ H s hs hReal hHol hPer hCompat

/-- A smooth full orthonormal frame for a three-dimensional projector
forces zero trace flux through each of the three coordinate faces. -/
theorem wannier_composite_zero_face_flux_of_smooth_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hRank : ∀ p, (P p).rank = r)
    (hHerm : ∀ p, (P p).IsHermitian) (hIdem : ∀ p, P p * P p = P p)
    (U : ℝ × (ℝ × ℝ) → Matrix ι (Fin r) ℂ) (hSmooth : ContDiff ℝ 2 U)
    (hOrtho : ∀ p, (U p)ᴴ * U p = 1) (hFix : ∀ p, P p * U p = U p)
    (hX : ∀ y z, Function.Periodic (fun x => U (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => U (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => U (x, y, z)) 1) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0 := by
  classical
  have hProjector (p : ℝ × (ℝ × ℝ)) : P p = U p * (U p)ᴴ := by
    let B := P p - U p * (U p)ᴴ
    have h := (wannier_framed_remainder_rank (P p) (U p)
      (hHerm p) (hIdem p) (hOrtho p) (hFix p)).2.2.1
    change (P p).rank = r + B.rank at h
    have hZero : B.rank = 0 := by rw [hRank p] at h; omega
    have hRange : B.mulVecLin.range = ⊥ :=
      Submodule.finrank_eq_zero.mp ((finrank_range_mulVecLin B).trans hZero)
    have hB : B = 0 := by
      apply Matrix.mulVecLin_injective
      simpa only [Matrix.mulVecLin_zero] using LinearMap.range_eq_bot.mp hRange
    exact sub_eq_zero.mp hB
  have hFace (q : ℝ × ℝ → ℝ × (ℝ × ℝ)) (hq : ContDiff ℝ 2 q)
      (hx : ∀ y, U (q (0, y)) = U (q (1, y)))
      (hy : ∀ x, U (q (x, 0)) = U (q (x, 1))) :
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
        wannierProjectorTraceCurvature (fun p => P (q p)) (1, 0) (0, 1) k) = 0 := by
    let V (p : ℝ × ℝ) := U (q p)
    have hV : ContDiff ℝ 2 V := hSmooth.comp hq
    have hEq : (fun p => P (q p)) = fun p => V p * (V p)ᴴ := funext fun p => hProjector (q p)
    rw [hEq]
    exact (wannier_composite_periodic_projector_flux_zero V (0, 0) (1, 1)
      (by norm_num [Prod.le_def])
      (fun i j => (contDiff_pi.mp ((contDiff_pi.mp hV) i)) j)
      (fun p => hOrtho (q p)) hx hy).2
  refine ⟨hFace (fun p => (0, p)) (contDiff_const.prodMk contDiff_id) ?_ ?_, ?_, ?_⟩
  · exact fun y => (hY 0 y).eq.symm
  · exact fun x => (hZ 0 x).eq.symm
  · exact hFace (fun p => (p.1, p.2, 0))
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      (fun y => (hX y 0).eq.symm) (fun x => (hY x 0).eq.symm)
  · exact hFace (fun p => (p.1, 0, p.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
      (fun y => (hX 0 y).eq.symm) (fun x => (hZ x 0).eq.symm)

private lemma wannier_real_face_projector_bound {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (hIdem : Q * Q = Q) (hHerm : Q.IsHermitian) (v : ι → ℂ) :
    ‖Q *ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖v‖ := by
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
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, Q i j * v j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖Q i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      simpa only [one_mul] using
        mul_le_mul (hEntry i j) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem wannier_smoothen_three_dimensional_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hHerm : ∀ p, (Q p).IsHermitian) (hIdem : ∀ p, Q p * Q p = Q p)
    (hX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ))
    (hv : ∀ p, let w := v (wannierUnitThreeTorus p)
      (∑ i, conj (w i) * w i) = 1 ∧ Q p *ᵥ w = w) :
    ∃ u : ℝ × (ℝ × ℝ) → ι → ℂ, ContDiff ℝ 2 u ∧
      (∀ y z, Function.Periodic (fun x => u (x, y, z)) 1) ∧
      (∀ x z, Function.Periodic (fun y => u (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) ∧
      ∀ p, (∑ i, conj (u p i) * u p i) = 1 ∧ Q p *ᵥ u p = u p := by
  classical
  let f (p : ℝ × (ℝ × ℝ)) := v (wannierUnitThreeTorus p)
  have hSurj : Function.Surjective (fun x : ℝ => (x : UnitAddCircle)) :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).surjective
  have hvNZ (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) : v q ≠ 0 := by
    obtain ⟨p, hp⟩ := (hSurj.prodMap (hSurj.prodMap hSurj)) q
    intro he
    have hn := (hv p).1
    change wannierUnitThreeTorus p = q at hp
    rw [hp, he] at hn
    simp at hn
  obtain ⟨A, hA, hMin⟩ := (isCompact_univ
    (X := UnitAddCircle × (UnitAddCircle × UnitAddCircle))).exists_forall_le'
      v.continuous.norm.continuousOn (fun q _ => norm_pos_iff.mpr (hvNZ q))
  let D : ℝ := Fintype.card ι + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let ε := A / (2 * D)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let pack (q : UnitAddTorus (Fin 3)) := (q 0, q 1, q 2)
  have hPack : Continuous pack :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  let sample (i : ι) : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨fun q => v (pack q) i, (continuous_apply i).comp (v.continuous.comp hPack)⟩
  choose c hc using fun i => wannier_entire_fourier_approximation (sample i) hε
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let x (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ := ![T * p.1, T * p.2.1, T * p.2.2]
  let z (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℂ := fun j => x p j
  have hz : ContDiff ℝ 2 z := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  let a (p : ℝ × (ℝ × ℝ)) (i : ι) := wannierEntireFourier (c i) (z p)
  have ha (i : ι) : ContDiff ℝ 2 (fun p => a p i) := by
    unfold a wannierEntireFourier
    apply ContDiff.sum
    intro n _
    refine contDiff_const.mul (ContDiff.cexp ?_)
    exact ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_pi.mp hz) j)
  have hAngular (p : ℝ × (ℝ × ℝ)) : pack (wannierAngularTorus (x p)) = wannierUnitThreeTorus p := by
    change (((T * p.1 / T : ℝ) : UnitAddCircle),
      ((T * p.2.1 / T : ℝ) : UnitAddCircle), ((T * p.2.2 / T : ℝ) : UnitAddCircle)) = _
    simp only [mul_div_cancel_left₀ _ hT.ne', wannierUnitThreeTorus]
  have hApprox (p : ℝ × (ℝ × ℝ)) : ‖a p - f p‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε.le).2
    intro i
    change ‖a p i - f p i‖ ≤ ε
    simpa only [a, z, f, sample, ContinuousMap.coe_mk, hAngular] using (hc i (x p)).le
  have hZX (p₁ p₂ p₃ : ℝ) : z (p₁ + 1, p₂, p₃) =
      Function.update (z (p₁, p₂, p₃)) 0 (z (p₁, p₂, p₃) 0 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, x, T, mul_add, Complex.ofReal_add, Complex.ofReal_mul]
  have hZY (p₁ p₂ p₃ : ℝ) : z (p₁, p₂ + 1, p₃) =
      Function.update (z (p₁, p₂, p₃)) 1 (z (p₁, p₂, p₃) 1 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, x, T, mul_add, Complex.ofReal_add, Complex.ofReal_mul]
  have hZZ (p₁ p₂ p₃ : ℝ) : z (p₁, p₂, p₃ + 1) =
      Function.update (z (p₁, p₂, p₃)) 2 (z (p₁, p₂, p₃) 2 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, x, T, mul_add, Complex.ofReal_add, Complex.ofReal_mul]
  let w (p : ℝ × (ℝ × ℝ)) := Q p *ᵥ a p
  have hw (i : ι) : ContDiff ℝ 2 (fun p => w p i) := by
    change ContDiff ℝ 2 (fun p => ∑ j, Q p i j * a p j)
    exact ContDiff.sum fun j _ => ((contDiff_pi.mp ((contDiff_pi.mp hSmooth) i)) j).mul (ha j)
  have hwNZ (p : ℝ × (ℝ × ℝ)) : w p ≠ 0 := by
    intro hZero
    have hBound : ‖Q p *ᵥ (a p - f p)‖ ≤ D * ‖a p - f p‖ :=
      (wannier_real_face_projector_bound _ (hIdem p) (hHerm p) _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    rw [mulVec_sub, show Q p *ᵥ a p = w p from rfl, (hv p).2, hZero, zero_sub, norm_neg] at hBound
    have hLower : A ≤ ‖f p‖ := hMin _ (mem_univ _)
    have hUpper := mul_le_mul_of_nonneg_left (hApprox p) hD.le
    have hHalf : D * ε = A / 2 := by dsimp only [ε]; field_simp [hD.ne']
    linarith
  refine wannier_normalize_periodic_fixed_vector Q w hw hwNZ (fun p => by
    dsimp only [w]
    rw [mulVec_mulVec, hIdem p]) ?_ ?_ ?_
  · intro p₂ p₃ p₁
    have he : a (p₁ + 1, p₂, p₃) = a (p₁, p₂, p₃) := by
      funext i
      dsimp only [a]
      rw [hZX]
      exact wannier_entire_fourier_periodic (c i) 0 _
    simp only [w, hX p₂ p₃ p₁, he]
  · intro p₁ p₃ p₂
    have he : a (p₁, p₂ + 1, p₃) = a (p₁, p₂, p₃) := by
      funext i
      dsimp only [a]
      rw [hZY]
      exact wannier_entire_fourier_periodic (c i) 1 _
    simp only [w, hY p₁ p₃ p₂, he]
  · intro p₁ p₂ p₃
    have he : a (p₁, p₂, p₃ + 1) = a (p₁, p₂, p₃) := by
      funext i
      dsimp only [a]
      rw [hZZ]
      exact wannier_entire_fourier_periodic (c i) 2 _
    simp only [w, hZ p₁ p₂ p₃, he]

/-- Three zero trace fluxes characterize a global C² orthonormal frame
for a positive finite-rank periodic three-dimensional projector. -/
theorem wannier_composite_zero_face_flux_iff_smooth_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1) :
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      ∃ U : ℝ × (ℝ × ℝ) → Matrix ι (Fin (r + 1)) ℂ, ContDiff ℝ 2 U ∧
        (∀ y z, Function.Periodic (fun x => U (x, y, z)) 1) ∧
        (∀ x z, Function.Periodic (fun y => U (x, y, z)) 1) ∧
        (∀ x y, Function.Periodic (fun z => U (x, y, z)) 1) ∧
        ∀ p, (U p)ᴴ * U p = 1 ∧ P p * U p = U p := by
  classical
  constructor
  · rintro ⟨hFluxX, hFluxY, hFluxZ⟩
    obtain ⟨U, hu, hUX, hUY, hUZ, hU⟩ :=
      wannier_periodic_projector_has_smooth_partial_frame r P hSmooth hRank hHerm hIdem hPerX hPerY hPerZ
    have hOrtho p := (hU p).1
    have hFix p := (hU p).2
    let A (p : ℝ × (ℝ × ℝ)) := U p * (U p)ᴴ
    let B (p : ℝ × (ℝ × ℝ)) := P p - A p
    have hUE (i : ι) (j : Fin r) : ContDiff ℝ 2 (fun p => U p i j) :=
      (contDiff_pi.mp ((contDiff_pi.mp hu) i)) j
    have hPE (i j : ι) : ContDiff ℝ 2 (fun p => P p i j) :=
      (contDiff_pi.mp ((contDiff_pi.mp hSmooth) i)) j
    have hBE (i j : ι) : ContDiff ℝ 2 (fun p => B p i j) := by
      apply (hPE i j).sub
      change ContDiff ℝ 2 (fun p => ∑ k, U p i k * conj (U p j k))
      exact ContDiff.sum fun k _ => (hUE i k).mul (Complex.conjCLE.contDiff.comp (hUE j k))
    have hBSmooth : ContDiff ℝ 2 B := contDiff_pi.mpr fun i => contDiff_pi.mpr (hBE i)
    have hBlock (p : ℝ × (ℝ × ℝ)) := wannier_orthogonal_rank_one_remainder (P p) (U p)
      (hHerm p) (hIdem p) (hRank p) (hOrtho p) (hFix p)
    have hBX (y z : ℝ) : Function.Periodic (fun x => B (x, y, z)) 1 :=
      fun x => by simp only [B, A, hPerX y z x, hUX y z x]
    have hBY (x z : ℝ) : Function.Periodic (fun y => B (x, y, z)) 1 :=
      fun y => by simp only [B, A, hPerY x z y, hUY x z y]
    have hBZ (x y : ℝ) : Function.Periodic (fun z => B (x, y, z)) 1 :=
      fun z => by simp only [B, A, hPerZ x y z, hUZ x y z]
    have h0 (h : ℝ × ℝ → ℝ × (ℝ × ℝ)) (hh : ContDiff ℝ 2 h)
        (hx : ∀ y, U (h (0, y)) = U (h (1, y))) (hy : ∀ x, U (h (x, 0)) = U (h (x, 1))) :
        (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun p => B (h p)) (1, 0) (0, 1) k) =
        ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun p => P (h p)) (1, 0) (0, 1) k :=
      wannier_remainder_face_flux_eq (P ∘ h) (U ∘ h) (hSmooth.comp hh) (hu.comp hh)
        (fun p => hHerm (h p)) (fun p => hIdem (h p)) (fun p => hRank (h p))
        (fun p => hOrtho (h p)) (fun p => hFix (h p)) hx hy
    let h₁ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (0, p)
    let h₂ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, p.2, 0)
    let h₃ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, 0, p.2)
    have hFluxB₁ := (h0 h₁ (contDiff_const.prodMk contDiff_id)
      (fun y => (hUY 0 y).eq.symm) (fun x => (hUZ 0 x).eq.symm)).trans hFluxX
    have hFluxB₂ := (h0 h₂ (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      (fun y => (hUX y 0).eq.symm) (fun x => (hUY x 0).eq.symm)).trans hFluxY
    have hFluxB₃ := (h0 h₃ (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
      (fun y => (hUX 0 y).eq.symm) (fun x => (hUZ x 0).eq.symm)).trans hFluxZ
    obtain ⟨v, hv⟩ := (wannier_rank_one_three_dimensional_flux_zero_iff_unit_section B hBSmooth
      (fun p => (hBlock p).2.2.1) (fun p => (hBlock p).1)
      (fun p => (hBlock p).2.1) hBX hBY hBZ).mp ⟨hFluxB₁, hFluxB₂, hFluxB₃⟩
    have hFrac (x : ℝ) : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      have hPeriod : Function.Periodic (fun y : ℝ => (y : UnitAddCircle)) 1 :=
        AddCircle.coe_add_period 1
      simpa only [Int.fract, zsmul_eq_mul, mul_one] using (hPeriod.zsmul ⌊x⌋).sub_eq x
    have hV (p : ℝ × (ℝ × ℝ)) : let q := wannierUnitThreeTorus p
        (∑ i, conj (v q i) * v q i) = 1 ∧ B p *ᵥ v q = v q := by
      let q := wannierUnitThreeTorus p
      let x := Int.fract p.1
      let y := Int.fract p.2.1
      let z := Int.fract p.2.2
      have hx : x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hy : y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hz : z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hReduce : B (x, y, z) = B p := by
        calc
          _ = B (p.1, y, z) := by
            simpa only [x, Int.fract, zsmul_eq_mul, mul_one] using ((hBX y z).zsmul ⌊p.1⌋).sub_eq p.1
          _ = B (p.1, p.2.1, z) := by
            simpa only [y, Int.fract, zsmul_eq_mul, mul_one] using
              ((hBY p.1 z).zsmul ⌊p.2.1⌋).sub_eq p.2.1
          _ = _ := by
            simpa only [z, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using
              ((hBZ p.1 p.2.1).zsmul ⌊p.2.2⌋).sub_eq p.2.2
      have he := hv x hx y hy z hz
      dsimp only at he
      simpa only [hReduce, x, y, z, hFrac, q, wannierUnitThreeTorus] using he
    obtain ⟨w, hw, hwX, hwY, hwZ, hwProp⟩ :=
      wannier_smoothen_three_dimensional_unit_section B hBSmooth
        (fun p => (hBlock p).1) (fun p => (hBlock p).2.1) hBX hBY hBZ v hV
    let F (p : ℝ × (ℝ × ℝ)) : Matrix ι (Fin (r + 1)) ℂ := Matrix.of fun i => Fin.cases (w p i) (U p i)
    have hF : ContDiff ℝ 2 F := by
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      refine Fin.cases ((contDiff_pi.mp hw) i) (fun k => hUE i k) j
    refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
    · intro y z x
      simp only [F, hwX y z x, hUX y z x]
    · intro x z y
      simp only [F, hwY x z y, hUY x z y]
    · intro x y z
      simp only [F, hwZ x y z, hUZ x y z]
    · intro p
      have hAz : A p *ᵥ w p = 0 := by
        calc
          A p *ᵥ w p = A p *ᵥ (B p *ᵥ w p) := congrArg _ (hwProp p).2.symm
          _ = 0 := by rw [mulVec_mulVec, (hBlock p).2.2.2.1, zero_mulVec]
      have hVfix : P p *ᵥ w p = w p := by
        rw [← show A p + B p = P p by dsimp only [B]; abel, add_mulVec, hAz, (hwProp p).2, zero_add]
      have hAdj : (U p)ᴴ *ᵥ w p = 0 := by
        have he := congrArg (fun w => (U p)ᴴ *ᵥ w) hAz
        rw [mulVec_mulVec, show (U p)ᴴ * A p = (U p)ᴴ by
          dsimp only [A]; rw [← Matrix.mul_assoc, hOrtho p, Matrix.one_mul], mulVec_zero] at he
        exact he
      have hCross (j : Fin r) : (∑ i, conj (U p i j) * w p i) = 0 := by
        simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def, Pi.zero_apply]
          using congrFun hAdj j
      have hCross' (j : Fin r) : (∑ i, conj (w p i) * U p i j) = 0 := by
        simpa [map_sum, map_mul, mul_comm] using congrArg (starRingEnd ℂ) (hCross j)
      constructor
      · ext i j
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases ?_ (fun b => ?_) j
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using (hwProp p).1
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
              Matrix.one_apply_ne (Fin.succ_ne_zero b).symm] using hCross' b
        · refine Fin.cases ?_ (fun b => ?_) j
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
              Matrix.one_apply_ne (Fin.succ_ne_zero a)] using hCross a
          · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a b) (hOrtho p)
      · ext i j
        refine Fin.cases ?_ (fun a => ?_) j
        · exact congrFun hVfix i
        · exact congrArg (fun M : Matrix ι (Fin r) ℂ => M i a) (hFix p)
  · rintro ⟨U, hU, hX, hY, hZ, hProps⟩
    exact wannier_composite_zero_face_flux_of_smooth_frame P hRank hHerm hIdem
      U hU (fun p => (hProps p).1) (fun p => (hProps p).2) hX hY hZ

end Coelestis.SolidElectronic
