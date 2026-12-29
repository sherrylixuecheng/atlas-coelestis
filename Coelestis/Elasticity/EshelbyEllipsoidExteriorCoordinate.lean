import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

/-!
# EA-14 · Exterior confocal parameter of a triaxial ellipsoid

For positive principal semiaxes, the confocal level is the sum of the squared
coordinates divided by the squared semiaxes plus the confocal parameter.
The lower cutoff is zero on the closed ellipsoid. Outside, the cutoff is
the unique positive parameter on the unit level. It connects continuously
to zero on the boundary and is differentiable in the exterior by the real
implicit-function theorem. This gives the varying lower limit for the
exterior confocal potential. Differentiation and matching of the potential
itself, and elastic transmission, are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The confocal quadratic level in principal-axis coordinates. -/
noncomputable def eshelbyConfocalLevel (a x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i, x i ^ 2 / (a i ^ 2 + s)

/-- Least nonnegative confocal cutoff reaching the closed unit sublevel. -/
noncomputable def eshelbyExteriorConfocalParameter (a x : Fin 3 → ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ eshelbyConfocalLevel a x s ≤ 1}

private theorem confocal_level_strictAnti (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : x ≠ 0) : StrictAntiOn (eshelbyConfocalLevel a x) (Ici (0 : ℝ)) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  intro s hs t _ hst
  have hPos (j : Fin 3) : 0 < a j ^ 2 + s :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha j)) hs
  apply Finset.sum_lt_sum
  · intro j _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hPos j) (add_le_add le_rfl hst.le)
  · exact ⟨i, Finset.mem_univ i,
      div_lt_div_of_pos_left (sq_pos_of_ne_zero hi) (hPos i) (add_lt_add_of_le_of_lt le_rfl hst)⟩

private theorem confocal_cutoff_has_admissible (a x : Fin 3 → ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ eshelbyConfocalLevel a x s < 1 := by
  let S : ℝ := 1 + ∑ i, x i ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  refine ⟨S, hS.le, ?_⟩
  calc
    eshelbyConfocalLevel a x S ≤ ∑ i, x i ^ 2 / S := by
      apply Finset.sum_le_sum
      intro i _
      exact div_le_div_of_nonneg_left (sq_nonneg _) hS (by linarith [sq_nonneg (a i)])
    _ < 1 := by
      rw [← Finset.sum_div, div_lt_one hS]
      dsimp [S]
      linarith

private theorem confocal_cutoff_bddBelow (a x : Fin 3 → ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ eshelbyConfocalLevel a x s ≤ 1} :=
  ⟨0, fun _ hs => hs.1⟩

private theorem confocal_cutoff_nonneg (a x : Fin 3 → ℝ) :
    0 ≤ eshelbyExteriorConfocalParameter a x := by
  obtain ⟨s, hs, hVal⟩ := confocal_cutoff_has_admissible a x
  exact le_csInf ⟨s, hs, hVal.le⟩ (fun _ ht => ht.1)

private theorem confocal_cutoff_eq_of_root (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 ≤ s) (hRoot : eshelbyConfocalLevel a x s = 1) :
    eshelbyExteriorConfocalParameter a x = s := by
  have hx : x ≠ 0 := by
    intro h
    simp [h, eshelbyConfocalLevel] at hRoot
  have hIn : s ∈ {t : ℝ | 0 ≤ t ∧ eshelbyConfocalLevel a x t ≤ 1} := ⟨hs, hRoot.le⟩
  refine le_antisymm (csInf_le (confocal_cutoff_bddBelow a x) hIn) (le_csInf ⟨s, hIn⟩ ?_)
  intro t ht
  by_contra! hlt
  have h := confocal_level_strictAnti a x ha hx ht.1 hs hlt
  exact (not_lt_of_ge ht.2) (hRoot ▸ h)

/-- At an exterior point the cutoff is the unique nonnegative root, and
is strictly positive. -/
theorem eshelby_exterior_confocal_parameter_unique (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : 1 < eshelbyConfocalLevel a x 0) :
    0 < eshelbyExteriorConfocalParameter a x ∧
      eshelbyConfocalLevel a x (eshelbyExteriorConfocalParameter a x) = 1 ∧
      (∀ s : ℝ, 0 ≤ s → eshelbyConfocalLevel a x s = 1 →
        s = eshelbyExteriorConfocalParameter a x) := by
  obtain ⟨S, hS, hVal⟩ := confocal_cutoff_has_admissible a x
  have hCont : ContinuousOn (eshelbyConfocalLevel a x) (Icc 0 S) := by
    unfold eshelbyConfocalLevel
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.div
      ((continuous_const.add continuous_id).continuousOn)
      (fun t ht => (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) ht.1).ne')
  obtain ⟨s, hs, hRoot⟩ := intermediate_value_Icc' hS hCont ⟨hVal.le, hx.le⟩
  have hPos : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    exact hx.ne (h ▸ hRoot).symm
  rw [confocal_cutoff_eq_of_root a x ha hs.1 hRoot]
  refine ⟨hPos, hRoot, ?_⟩
  intro t ht h
  exact (confocal_cutoff_eq_of_root a x ha ht h).symm.trans
    (confocal_cutoff_eq_of_root a x ha hs.1 hRoot)

/-- The lower cutoff vanishes on the closed ellipsoid and is continuous there. -/
theorem eshelby_confocal_parameter_continuousAt_of_level_le_one (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 ≤ 1) :
    eshelbyExteriorConfocalParameter a x = 0 ∧
      ContinuousAt (eshelbyExteriorConfocalParameter a) x := by
  have hZero : eshelbyExteriorConfocalParameter a x = 0 :=
    le_antisymm (csInf_le (confocal_cutoff_bddBelow a x) ⟨le_rfl, hx⟩)
      (confocal_cutoff_nonneg a x)
  refine ⟨hZero, ?_⟩
  rw [ContinuousAt, hZero, tendsto_order]
  refine ⟨fun r hr => Filter.Eventually.of_forall (fun y => hr.trans_le
    (confocal_cutoff_nonneg a y)), ?_⟩
  intro r hr
  have hHalf : 0 < r / 2 := half_pos hr
  have hAt : eshelbyConfocalLevel a x (r / 2) < 1 := by
    by_cases hx0 : x = 0
    · simp [hx0, eshelbyConfocalLevel]
    · exact (confocal_level_strictAnti a x ha hx0 (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hHalf.le) hHalf).trans_le hx
  have hCont : Continuous (fun y : Fin 3 → ℝ => eshelbyConfocalLevel a y (r / 2)) := by
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _
  have hNear : ∀ᶠ y in 𝓝 x, eshelbyConfocalLevel a y (r / 2) < 1 :=
    hCont.continuousAt.eventually_lt continuousAt_const hAt
  filter_upwards [hNear] with y hy
  exact (csInf_le (confocal_cutoff_bddBelow a y) ⟨hHalf.le, hy.le⟩).trans_lt (half_lt_self hr)

/-- The actual spatial Fréchet derivative of the exterior confocal parameter. -/
theorem eshelby_exterior_confocal_parameter_hasFDerivAt (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : 1 < eshelbyConfocalLevel a x 0) :
    let cutoff := eshelbyExteriorConfocalParameter a x
    HasFDerivAt (eshelbyExteriorConfocalParameter a)
      ((∑ i, x i ^ 2 / (a i ^ 2 + cutoff) ^ 2)⁻¹ •
        ∑ i : Fin 3, (2 * x i / (a i ^ 2 + cutoff)) •
          (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
  dsimp only
  let l := eshelbyExteriorConfocalParameter a x
  let F (q : (Fin 3 → ℝ) × ℝ) := eshelbyConfocalLevel a q.1 q.2
  let P (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let A : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ i, (2 * x i / (a i ^ 2 + l)) • P i
  let B : ℝ := ∑ i, x i ^ 2 / (a i ^ 2 + l) ^ 2
  obtain ⟨hl, hRoot, _⟩ := eshelby_exterior_confocal_parameter_unique a x ha hx
  have hPos (i : Fin 3) : 0 < a i ^ 2 + l := add_pos (sq_pos_of_pos (ha i)) hl
  have hX : x ≠ 0 := by
    intro h
    norm_num [h, eshelbyConfocalLevel] at hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hX (funext h)
  have hB : 0 < B := by
    apply Finset.sum_pos'
    · intro j _
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact ⟨i, Finset.mem_univ i, div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_pos (hPos i))⟩
  let fst := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ
  let snd := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ
  have hSmooth : ContDiffAt ℝ 1 F (x, l) := by
    unfold F eshelbyConfocalLevel
    apply ContDiffAt.sum
    intro j _
    have hp : ContDiffAt ℝ 1 (fun q : (Fin 3 → ℝ) × ℝ => q.1 j) (x, l) :=
      ((P j).comp fst).contDiff.contDiffAt
    have hs : ContDiffAt ℝ 1 (fun q : (Fin 3 → ℝ) × ℝ => a j ^ 2 + q.2) (x, l) :=
      contDiffAt_const.add snd.contDiff.contDiffAt
    exact (hp.pow 2).div hs (hPos j).ne'
  have hTerm (j : Fin 3) :
      HasFDerivAt (fun q : (Fin 3 → ℝ) × ℝ => q.1 j ^ 2 / (a j ^ 2 + q.2))
        ((2 * x j / (a j ^ 2 + l)) • (P j ∘L fst) -
          (x j ^ 2 / (a j ^ 2 + l) ^ 2) • snd) (x, l) := by
    have hp : HasFDerivAt (fun q : (Fin 3 → ℝ) × ℝ => q.1 j) (P j ∘L fst) (x, l) :=
      ((P j).comp fst).hasFDerivAt
    have hs : HasFDerivAt (fun q : (Fin 3 → ℝ) × ℝ => a j ^ 2 + q.2) snd (x, l) :=
      snd.hasFDerivAt.const_add (a j ^ 2)
    have hInv : HasFDerivAt (fun q : (Fin 3 → ℝ) × ℝ => (a j ^ 2 + q.2)⁻¹)
        ((-((a j ^ 2 + l) ^ 2)⁻¹) • snd) (x, l) :=
      (hasDerivAt_inv (hPos j).ne').comp_hasFDerivAt (x, l) hs
    have hMul := (hp.pow 2).mul hInv
    change HasFDerivAt (fun q : (Fin 3 → ℝ) × ℝ => q.1 j ^ 2 * (a j ^ 2 + q.2)⁻¹) _
      (x, l) at hMul
    simp only [← div_eq_mul_inv] at hMul
    refine hMul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp [P, fst, snd, smul_eq_mul, div_eq_mul_inv, show (2 - 1 : ℕ) = 1 by norm_num,
      nsmul_eq_mul]
    ring
  have hD : HasFDerivAt F ((A ∘L fst) - B • snd) (x, l) := by
    refine (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hTerm j)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp [A, B, P, fst, snd, smul_eq_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  let R := fderiv ℝ F (x, l) ∘L ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ
  have hRight : R = (-B) • ContinuousLinearMap.id ℝ ℝ := by
    dsimp only [R]
    rw [hD.fderiv]
    ext
    simp [A, P, fst, snd, smul_eq_mul]
  have hLeft : fderiv ℝ F (x, l) ∘L ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ = A := by
    rw [hD.fderiv]
    ext v
    simp [fst, snd]
  let G : ℝ →L[ℝ] ℝ := (-B)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hRG : R ∘L G = ContinuousLinearMap.id ℝ ℝ := by
    rw [hRight]
    ext
    simp [G, smul_eq_mul, hB.ne']
  have hGR : G ∘L R = ContinuousLinearMap.id ℝ ℝ := by
    rw [hRight]
    ext
    simp [G, smul_eq_mul, hB.ne']
  have hInv : R.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hRG hGR
  let ψ := hSmooth.implicitFunction one_ne_zero hInv
  have hψVal : ψ x = l := hSmooth.implicitFunction_apply_self one_ne_zero hInv
  have hψDer := (hSmooth.hasStrictFDerivAt_implicitFunction one_ne_zero hInv).hasFDerivAt
  have hDer : HasFDerivAt ψ (B⁻¹ • A) x := by
    refine hψDer.congr_fderiv ?_
    change (-R.inverse ∘L (fderiv ℝ F (x, l) ∘L ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ)) =
      B⁻¹ • A
    rw [ContinuousLinearMap.inverse_eq hRG hGR, hLeft]
    ext v
    simp [G, smul_eq_mul]
  have hψNear : ∀ᶠ y in 𝓝 x, 0 < ψ y :=
    continuousAt_const.eventually_lt hDer.continuousAt (by rw [hψVal]; exact hl)
  have hψRoot : ∀ᶠ y in 𝓝 x, F (y, ψ y) = 1 := by
    have hBase : F (x, l) = 1 := hRoot
    filter_upwards [hSmooth.eventually_apply_implicitFunction one_ne_zero hInv] with y hy
    exact hy.trans hBase
  refine hDer.congr_of_eventuallyEq ?_
  filter_upwards [hψNear, hψRoot] with y hy hFy
  exact confocal_cutoff_eq_of_root a y ha hy.le hFy

end Coelestis.Elasticity
