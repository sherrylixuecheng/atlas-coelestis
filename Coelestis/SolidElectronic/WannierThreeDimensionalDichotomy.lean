import Coelestis.SolidElectronic.WannierThreeDimensionalRankOne

/-!
# BS-15 · Three face fluxes and a continuous line frame on the three-torus

A continuous unit section pulled back to any coordinate torus can be
approximated there by smooth Fourier fields. Orthogonal projection retains
a uniform nonzero lower bound and a smooth normalization supplies a
periodic unit field. The trace-curvature identity and Stokes give zero
flux on that face. Applying this argument to all three coordinate faces
gives the necessary direction of the three-dimensional rank-one criterion.
The sufficient direction uses the finite step slab construction.

The real projector is smooth of order two and periodic in all three
directions. The sufficient direction constructs a real cylinder seed on
the first face and glues it using zero flux there. The result is about
continuous sections of a finite-dimensional complex line and the coordinate trace
fluxes. For the localization dichotomy and the three-dimensional
matching construction see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402, and Cornean and Monaco,
https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A continuous unit frame on the torus that spans the real projector
on the closed unit momentum cell. -/
def WannierThreeDimensionalUnitSection {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) : Prop :=
  ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
      (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w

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

/-- The trace-curvature flux of a smooth real unit-torus projector
vanishes if it has a continuous unit section on that torus. -/
theorem wannier_real_face_flux_zero_of_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ∀ i j, ContDiff ℝ 2 (fun p => Q p i j))
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hX : ∀ y, Function.Periodic (fun x => Q (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => Q (x, y)) 1)
    (g : C(UnitAddCircle × UnitAddCircle, ι → ℂ))
    (hFrame : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      let v := g ((x : UnitAddCircle), (y : UnitAddCircle))
      (∑ i, conj (v i) * v i) = 1 ∧ Q (x, y) *ᵥ v = v) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature Q (1, 0) (0, 1) k) = 0 := by
  classical
  let f (p : ℝ × ℝ) : ι → ℂ := g ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))
  have hFract (x : ℝ) : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    have hP : Function.Periodic (fun t : ℝ => (t : UnitAddCircle)) 1 :=
      AddCircle.coe_add_period 1
    simpa only [Int.fract, zsmul_eq_mul, mul_one] using (hP.zsmul ⌊x⌋).sub_eq x
  have hQReduce (p : ℝ × ℝ) : Q (Int.fract p.1, Int.fract p.2) = Q p := by
    calc
      _ = Q (p.1, Int.fract p.2) := by
        simpa only [Int.fract, zsmul_eq_mul, mul_one] using
          ((hX (Int.fract p.2)).zsmul ⌊p.1⌋).sub_eq p.1
      _ = _ := by
        simpa only [Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using ((hY p.1).zsmul ⌊p.2⌋).sub_eq p.2
  have hfFiber (p : ℝ × ℝ) : (∑ i, conj (f p i) * f p i) = 1 ∧ Q p *ᵥ f p = f p := by
    have h := hFrame (Int.fract p.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (Int.fract p.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    simpa only [f, hFract, hQReduce] using h
  let B : ℝ := Fintype.card ι + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hUpper (p : ℝ × ℝ) (v : ι → ℂ) : ‖Q p *ᵥ v‖ ≤ B * ‖v‖ :=
    (wannier_real_face_projector_bound _ (hIdem p) (hHerm p) v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hg (x y : ℝ) : g ((x : UnitAddCircle), (y : UnitAddCircle)) = f (x,y) := rfl
  have hgNZ (q : UnitAddCircle × UnitAddCircle) : g q ≠ 0 := by
    have hSurj : Function.Surjective (fun x : ℝ => (x : UnitAddCircle)) :=
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).surjective
    obtain ⟨x, hx⟩ := hSurj q.1
    obtain ⟨y, hy⟩ := hSurj q.2
    have hEq : g q = f (x, y) := by
      simpa only [hx, hy, Prod.eta] using hg x y
    intro hZero
    have hOne := (hfFiber (x, y)).1
    rw [← hEq, hZero] at hOne
    simp at hOne
  obtain ⟨A, hA, hMin⟩ := (isCompact_univ (X := UnitAddCircle × UnitAddCircle)).exists_forall_le'
    g.continuous.norm.continuousOn (fun q _ => norm_pos_iff.mpr (hgNZ q))
  let ε := A / (2 * B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let sample (i : ι) : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun q => g (q 0, q 1) i,
      (continuous_apply i).comp (g.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1)))⟩
  choose c hc using fun i => wannier_entire_fourier_approximation (sample i) hε
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let x (p : ℝ × ℝ) : Fin 2 → ℝ := ![T * p.1, T * p.2]
  let z (p : ℝ × ℝ) : Fin 2 → ℂ := fun j => x p j
  have hzDiff : ContDiff ℝ 2 z := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hZX (r y : ℝ) : z (r + 1, y) =
      Function.update (z (r, y)) 0 (z (r, y) 0 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, x, mul_add, Complex.ofReal_add, Complex.ofReal_mul, hTC,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hZY (r y : ℝ) : z (r, y + 1) =
      Function.update (z (r, y)) 1 (z (r, y) 1 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, x, mul_add, Complex.ofReal_add, Complex.ofReal_mul, hTC,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  let a (p : ℝ × ℝ) (i : ι) := wannierEntireFourier (c i) (z p)
  have hASmooth (i : ι) : ContDiff ℝ 2 (fun p => a p i) := by
    unfold a wannierEntireFourier
    apply ContDiff.sum
    intro n _
    refine contDiff_const.mul (ContDiff.cexp ?_)
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul ((contDiff_pi.mp hzDiff) j)
  have hError (p : ℝ × ℝ) : ‖a p - f p‖ ≤ ε := by
    have hx0 : wannierAngularTorus (x p) 0 = (p.1 : UnitAddCircle) := by
      change ((T * p.1 / T : ℝ) : UnitAddCircle) = _
      rw [mul_div_cancel_left₀ _ hT.ne']
    have hx1 : wannierAngularTorus (x p) 1 = (p.2 : UnitAddCircle) := by
      change ((T * p.2 / T : ℝ) : UnitAddCircle) = _
      rw [mul_div_cancel_left₀ _ hT.ne']
    apply (pi_norm_le_iff_of_nonneg hε.le).2
    intro i
    change ‖a p i - f p i‖ ≤ ε
    simpa only [a, sample, ContinuousMap.coe_mk, hx0, hx1, hg] using (hc i (x p)).le
  let w (p : ℝ × ℝ) := Q p *ᵥ a p
  have hWSmooth (i : ι) : ContDiff ℝ 2 (fun p => w p i) := by
    change ContDiff ℝ 2 (fun p => ∑ j, Q p i j * a p j)
    exact ContDiff.sum fun j _ => (hSmooth i j).mul (hASmooth j)
  have hWX (y : ℝ) : Function.Periodic (fun r => w (r, y)) 1 := by
    intro r
    have ha : a (r + 1, y) = a (r, y) := by
      funext i
      dsimp only [a]
      rw [hZX]
      exact wannier_entire_fourier_periodic (c i) 0 _
    simp only [w, hX y r, ha]
  have hWY (r : ℝ) : Function.Periodic (fun y => w (r, y)) 1 := by
    intro y
    have ha : a (r, y + 1) = a (r, y) := by
      funext i
      dsimp only [a]
      rw [hZY]
      exact wannier_entire_fourier_periodic (c i) 1 _
    simp only [w, hY r y, ha]
  have hWFix (p : ℝ × ℝ) : Q p *ᵥ w p = w p := by
    simp only [w, mulVec_mulVec, hIdem]
  have hWNZ (p : ℝ × ℝ) : w p ≠ 0 := by
    intro hZero
    have h := hUpper p (a p - f p)
    rw [mulVec_sub, show Q p *ᵥ a p = w p from rfl, (hfFiber p).2,
      hZero, zero_sub, norm_neg] at h
    have hLower : A ≤ ‖f p‖ := by
      rw [← hg p.1 p.2]
      exact hMin _ (mem_univ _)
    have hSmall := mul_le_mul_of_nonneg_left (hError p) hB.le
    have hHalf : B * ε = A / 2 := by dsimp [ε]; field_simp [hB.ne']
    linarith [hLower.trans (h.trans hSmall)]
  let ρ (p : ℝ × ℝ) : ℝ := ∑ i, ‖w p i‖ ^ 2
  have hρ (p : ℝ × ℝ) : 0 < ρ p := by
    obtain ⟨i, hi⟩ : ∃ i, w p i ≠ 0 := by
      by_contra! hZero
      exact hWNZ p (funext hZero)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖w p j‖) (Finset.mem_univ i))
  let d (p : ℝ × ℝ) := (Real.sqrt (ρ p))⁻¹
  have hSmoothD : ContDiff ℝ 2 d := by
    have hR : ContDiff ℝ 2 ρ :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (hWSmooth i)
    exact (hR.sqrt (fun p => (hρ p).ne')).inv (fun p => (Real.sqrt_pos.2 (hρ p)).ne')
  let u (i : ι) (p : ℝ × ℝ) : ℂ := (d p : ℂ) * w p i
  have hu (i : ι) : ContDiff ℝ 2 (u i) :=
    (Complex.ofRealCLM.contDiff.comp hSmoothD).mul (hWSmooth i)
  have hNorm (p : ℝ × ℝ) : ∑ i, conj (u i p) * u i p = 1 := by
    have hSq : d p ^ 2 * ρ p = 1 := by
      rw [show d p = (Real.sqrt (ρ p))⁻¹ from rfl, inv_pow,
        Real.sq_sqrt (hρ p).le, inv_mul_cancel₀ (hρ p).ne']
    calc
      _ = ∑ i, (((d p ^ 2 : ℝ) : ℂ) * ((‖w p i‖ ^ 2 : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        simp only [u, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      _ = 1 := by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
        change ((d p ^ 2 * ρ p : ℝ) : ℂ) = 1
        rw [hSq, Complex.ofReal_one]
  have hFix (p : ℝ × ℝ) (_ : p.1 ∈ Icc (0 : ℝ) 1) :
      Q p *ᵥ (fun i => u i p) = fun i => u i p := by
    change Q p *ᵥ ((d p : ℂ) • w p) = (d p : ℂ) • w p
    rw [mulVec_smul, hWFix]
  have hEdgesX (i : ι) (y : ℝ) : u i (0, y) = u i (1, y) := by
    have he : w (1, y) = w (0, y) := by simpa using hWX y 0
    simp only [u, d, ρ, he]
  have hEdgesY (i : ι) (r : ℝ) : u i (r, 0) = u i (r, 1) := by
    have he : w (r, 1) = w (r, 0) := by simpa using hWY r 0
    simp only [u, d, ρ, he]
  calc
    _ = ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
        (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro k hk
      exact wannier_rank_one_cell_projector_curvature Q u
        (fun i j => (hSmooth i j).differentiable (by norm_num)) hu hNorm hRank hHerm hFix k hk
    _ = 0 := berry_periodic_section_curvature_zero u (0, 0) (1, 1)
      (by norm_num [Prod.le_def]) hu hEdgesX hEdgesY

/-- A smooth orthogonal rank-one projector on the real two-torus has a
continuous periodic unit seed if its trace-curvature flux vanishes. -/
theorem wannier_real_face_unit_seed_of_flux_zero {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hX : ∀ y, Function.Periodic (fun x => Q (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => Q (x, y)) 1)
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature Q (1, 0) (0, 1) k) = 0) :
    ∃ f : ℝ × ℝ → ι → ℂ, Continuous f ∧
      (∀ y, Function.Periodic (fun x => f (x, y)) 1) ∧
      (∀ x, Function.Periodic (fun y => f (x, y)) 1) ∧
      ∀ p, (∑ i, ‖f p i‖ ^ 2) = 1 ∧ Q p *ᵥ f p = f p := by
  classical
  let E := ι → ℂ
  let asCLM : Matrix ι ι ℂ →L[ℂ] (E →L[ℂ] E) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)
  let R (p : ℝ × ℝ) : E →L[ℂ] E := asCLM (Q p)
  have hR : ContDiff ℝ 2 R := (asCLM.restrictScalars ℝ).contDiff.comp hSmooth
  have hREval (p : ℝ × ℝ) (v : E) : R p v = Q p *ᵥ v := rfl
  have hRPer (x : ℝ) : Function.Periodic (fun y => R (x, y)) 1 := fun y =>
    congrArg asCLM (hY x y)
  have hRIdem (p : ℝ × ℝ) (v : E) : R p (R p v) = R p v := by
    simp only [hREval, mulVec_mulVec, hIdem]
  have hNonzero (y : ℝ) : ∃ v, R (0, y) v ≠ 0 := by
    by_contra! h
    have hZero : Q (0, y) = 0 := by
      ext i j
      have he := congrFun (h (Pi.single j 1)) i
      change (R (0, y) (Pi.single j 1)) i = 0 at he
      simpa only [hREval, mulVec_single_one, col_apply, Matrix.zero_apply] using he
    have h := hRank (0, y)
    rw [hZero, Matrix.rank_zero] at h
    exact Nat.zero_ne_one h
  have hLine (y : ℝ) (v w : E) (hv : R (0, y) v = v) (hw : R (0, y) w = w)
      (hvn : v ≠ 0) : ∃ c : ℂ, w = c • v := by
    have hRange : Submodule.span ℂ {v} = (Q (0, y)).mulVecLin.range := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨v, hv⟩
      · rw [finrank_range_mulVecLin, hRank, finrank_span_singleton hvn]
    have hMem : w ∈ Submodule.span ℂ {v} := by
      rw [hRange]
      exact ⟨w, hw⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMem
    exact ⟨c, hc.symm⟩
  obtain ⟨u, hu, huPer, huNorm, hFixed⟩ :=
    wannier_rank_one_cylinder_projector_section R hR hRPer hRIdem hNonzero hLine
  have hQFixed (p : ℝ × ℝ) (hp : p.1 ∈ Icc (0 : ℝ) 1) :
      Q p *ᵥ (fun i => u i p) = fun i => u i p := hFixed p hp
  obtain ⟨hg, hUnit, hSeam⟩ := wannier_rank_one_cylinder_edge_phase Q u hu huNorm
    (fun y => (hX y).eq) (fun y => hRank (0, y))
    (fun y => hQFixed (0, y) (by norm_num)) (fun y => hQFixed (1, y) (by norm_num))
  have hDiff (i j : ι) : Differentiable ℝ (fun p => Q p i j) := by
    have he : ContDiff ℝ 2 (fun p i j => Q p i j) := hSmooth
    exact ((contDiff_pi.mp ((contDiff_pi.mp he) i)) j).differentiable (by norm_num)
  have hUFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0 := by
    refine Eq.trans ?_ hFlux
    apply setIntegral_congr_fun measurableSet_Icc
    intro k hk
    exact (wannier_rank_one_cell_projector_curvature Q u hDiff hu huNorm
      hRank hHerm hQFixed k hk).symm
  obtain ⟨v, θ, _, _, hv⟩ := wannier_cylinder_glue_of_zero_flux u
    (wannierCylinderEdgeOverlap u) hu (hg.of_le (by norm_num)) hUnit huNorm huPer hSeam hUFlux
  let f (p : ℝ × ℝ) (i : ι) := v i ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))
  have hcast : Function.Periodic (fun t : ℝ => (t : UnitAddCircle)) 1 :=
    AddCircle.coe_add_period 1
  refine ⟨f, continuous_pi fun i => (v i).continuous.comp
    ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1)),
    fun y x => by simp only [f, hcast x],
    fun x y => by simp only [f, hcast y], ?_⟩
  intro p
  let x := Int.fract p.1
  let y := Int.fract p.2
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hCircle (t : ℝ) : ((Int.fract t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
    simpa only [Int.fract, zsmul_eq_mul, mul_one] using (hcast.zsmul ⌊t⌋).sub_eq t
  have hQPer : Q (x, y) = Q p := by
    calc
      _ = Q (p.1, y) := by
        simpa only [x, Int.fract, zsmul_eq_mul, mul_one] using ((hX y).zsmul ⌊p.1⌋).sub_eq p.1
      _ = _ := by
        simpa only [y, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using ((hY p.1).zsmul ⌊p.2⌋).sub_eq p.2
  let phase := Complex.exp ((-x * θ y : ℝ) * Complex.I)
  have hPhase : ‖phase‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hF : f p = phase • (fun i => u i (x, y)) := by
    funext i
    change v i ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)) = phase * u i (x, y)
    rw [← hCircle p.1, ← hCircle p.2]
    exact hv x hx y hy i
  have hNorm : ∑ i, ‖u i (x, y)‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simpa only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self] using huNorm (x, y)
  constructor
  · simp only [hF, Pi.smul_apply, smul_eq_mul, norm_mul, hPhase, one_mul, hNorm]
  · rw [← hQPer, hF, mulVec_smul, hQFixed (x, y) hx]

/-- On a periodic rank-one band over the three-torus, the three
coordinate trace-curvature fluxes vanish exactly when there is a continuous unit frame. -/
theorem wannier_rank_one_three_dimensional_flux_zero_iff_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    : ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      WannierThreeDimensionalUnitSection Q := by
  constructor
  · rintro ⟨hFx, hFy, hFz⟩
    obtain ⟨f, hf, hfY, hfZ, hfFix⟩ := wannier_real_face_unit_seed_of_flux_zero
      (fun p => Q (0, p)) (hSmooth.comp (contDiff_const.prodMk contDiff_id))
      (fun p => hRank (0, p)) (fun p => hHerm (0, p)) (fun p => hIdem (0, p))
      (hPerY 0) (hPerZ 0) hFx
    exact wannier_rank_one_three_dimensional_section_from_base Q hSmooth hRank hHerm hIdem
      (fun y z => (hPerX y z).eq) hPerY hPerZ f hf hfY hfZ hfFix hFy hFz
  · rintro ⟨v, hv⟩
    have hEntry (i j : ι) : ContDiff ℝ 2 (fun p => Q p i j) := by
      have hEntries : ContDiff ℝ 2 (fun p i j => Q p i j) := hSmooth
      exact (contDiff_pi.mp ((contDiff_pi.mp hEntries) i)) j
    let vx : C(UnitAddCircle × UnitAddCircle, ι → ℂ) :=
      ⟨fun p => v (((0 : ℝ) : UnitAddCircle), p), v.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let vy : C(UnitAddCircle × UnitAddCircle, ι → ℂ) :=
      ⟨fun p => v (p.1, p.2, ((0 : ℝ) : UnitAddCircle)),
        v.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
    let vz : C(UnitAddCircle × UnitAddCircle, ι → ℂ) :=
      ⟨fun p => v (p.1, ((0 : ℝ) : UnitAddCircle), p.2),
        v.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · exact wannier_real_face_flux_zero_of_unit_section (fun p => Q (0, p))
        (fun i j => (hEntry i j).comp (contDiff_const.prodMk contDiff_id))
        (fun p => hRank (0, p)) (fun p => hHerm (0, p)) (fun p => hIdem (0, p))
        (hPerY 0) (hPerZ 0) vx (fun y hy z hz => hv 0 h0 y hy z hz)
    · exact wannier_real_face_flux_zero_of_unit_section (fun p => Q (p.1, p.2, 0))
        (fun i j => (hEntry i j).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
        (fun p => hRank (p.1, p.2, 0)) (fun p => hHerm (p.1, p.2, 0))
        (fun p => hIdem (p.1, p.2, 0)) (fun y => hPerX y 0) (fun x => hPerY x 0)
        vy (fun x hx y hy => hv x hx y hy 0 h0)
    · exact wannier_real_face_flux_zero_of_unit_section (fun p => Q (p.1, 0, p.2))
        (fun i j => (hEntry i j).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
        (fun p => hRank (p.1, 0, p.2)) (fun p => hHerm (p.1, 0, p.2))
        (fun p => hIdem (p.1, 0, p.2)) (fun z => hPerX 0 z) (fun x => hPerZ x 0)
        vz (fun x hx z hz => hv x hx 0 h0 z hz)


/-- With a holomorphic extension of the three-dimensional projector, the
three zero face fluxes produce a periodic holomorphic normalized line frame. -/
theorem wannier_rank_one_three_dimensional_holomorphic_frame {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      Q (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = P (fun j => x j))
    (hFlux : ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0)) :
    ∃ (V : (Fin 3 → ℂ) → ι → ℂ) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      ∀ x : Fin 3 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range := by
  classical
  obtain ⟨v, hv⟩ := (wannier_rank_one_three_dimensional_flux_zero_iff_unit_section
    Q hSmooth hRank hHerm hIdem hPerX hPerY hPerZ).mp hFlux
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let realPack (x : Fin 3 → ℝ) : ℝ × (ℝ × ℝ) := (x 0 / T, x 1 / T, x 2 / T)
  let S (p : UnitAddTorus (Fin 3)) : ι → ℂ := v (p 0, p 1, p 2)
  let U (i : ι) (_ : Fin 1) : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨fun p => S p i, (continuous_apply i).comp (v.continuous.comp
      ((continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))))⟩
  have hPIdem (x : Fin 3 → ℝ) :
      P (fun j => x j) * P (fun j => x j) = P (fun j => x j) := by
    rw [← hCompat]
    exact hIdem (realPack x)
  have hPRank (x : Fin 3 → ℝ) : (P (fun j => x j)).rank = 1 := by
    rw [← hCompat]
    exact hRank (realPack x)
  let B : ℝ := Fintype.card ι + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hUpper (x : Fin 3 → ℝ) (w : ι → ℂ) : ‖P (fun j => x j) *ᵥ w‖ ≤ B * ‖w‖ := by
    rw [← hCompat]
    exact (wannier_real_face_projector_bound _ (hIdem (realPack x)) (hHerm (realPack x)) w).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hFract (x : ℝ) : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    have hP : Function.Periodic (fun t : ℝ => (t : UnitAddCircle)) 1 := AddCircle.coe_add_period 1
    simpa only [Int.fract, zsmul_eq_mul, mul_one] using (hP.zsmul ⌊x⌋).sub_eq x
  have hSeed (x : Fin 3 → ℝ) :
      (∑ i, conj (S (wannierAngularTorus x) i) * S (wannierAngularTorus x) i) = 1 ∧
        P (fun j => x j) *ᵥ S (wannierAngularTorus x) = S (wannierAngularTorus x) := by
    let p := realPack x
    let r := Int.fract p.1
    let y := Int.fract p.2.1
    let z := Int.fract p.2.2
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hy : y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hz : z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hQ : Q (r, y, z) = Q p := by
      calc
        _ = Q (p.1, y, z) := by
          simpa only [r, Int.fract, zsmul_eq_mul, mul_one] using
            ((hPerX y z).zsmul ⌊p.1⌋).sub_eq p.1
        _ = Q (p.1, p.2.1, z) := by
          simpa only [y, Int.fract, zsmul_eq_mul, mul_one] using
            ((hPerY p.1 z).zsmul ⌊p.2.1⌋).sub_eq p.2.1
        _ = _ := by simpa only [z, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using
          ((hPerZ p.1 p.2.1).zsmul ⌊p.2.2⌋).sub_eq p.2.2
    have he := hv r hr y hy z hz
    let w := v ((r : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
    change (∑ i, conj (w i) * w i) = 1 ∧ Q (r, y, z) *ᵥ w = w at he
    rw [hQ, show Q p = P (fun j => x j) from hCompat x] at he
    have hw : w = S (wannierAngularTorus x) := by
      change v ((r : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle)) = _
      simp only [r, y, z, hFract, p, realPack, S, wannierAngularTorus, T]
    rwa [hw] at he
  have hSeedFixed (x : Fin 3 → ℝ) : P (fun j => x j) *ᵥ S (wannierAngularTorus x) =
      S (wannierAngularTorus x) := (hSeed x).2
  have hSeedUnit (x : Fin 3 → ℝ) :
      (∑ i, conj (S (wannierAngularTorus x) i) * S (wannierAngularTorus x) i) = 1 := (hSeed x).1
  have hUFix (x : Fin 3 → ℝ) :
      P (fun j => x j) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)) := by
    ext i j
    exact congrFun (hSeedFixed x) i
  have hSurj : Function.Surjective (wannierAngularTorus (d := Fin 3)) := by
    intro p
    let r (j : Fin 3) : ℝ := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (p j)).val
    refine ⟨fun j => r j * T, funext fun j => ?_⟩
    change ((r j * T / T : ℝ) : UnitAddCircle) = p j
    rw [mul_div_cancel_right₀ _ hT.ne']
    exact AddCircle.coe_equivIco
  have hSNonzero (p : UnitAddTorus (Fin 3)) : S p ≠ 0 := by
    obtain ⟨x, rfl⟩ := hSurj p
    intro h
    have hFalse := hSeedUnit x
    rw [h] at hFalse
    simp at hFalse
  have hSCont : Continuous S := continuous_pi fun i => (U i 0).continuous
  obtain ⟨A, hA, hAmin⟩ := (isCompact_univ (X := UnitAddTorus (Fin 3))).exists_forall_le'
    hSCont.norm.continuousOn (fun p _ => norm_pos_iff.mpr (hSNonzero p))
  have hULower (x : Fin 3 → ℝ) (w : Fin 1 → ℂ) :
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖ := by
    have hw : ‖w‖ = ‖w 0‖ := by
      apply le_antisymm _ (norm_le_pi_norm w 0)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (w 0))).2
      intro j
      fin_cases j
      exact le_rfl
    have hmul :
        Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w =
          w 0 • S (wannierAngularTorus x) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one, U, mul_comm]
    rw [hmul, hw, norm_smul, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hAmin _ (mem_univ _)) (norm_nonneg _)
  obtain ⟨W, hWper, hWhol, hWreal⟩ :=
    wannier_projected_fourier_frame P U hA hB hPIdem hUFix hULower hUpper hPer s hHol
  let c (z : Fin 3 → ℂ) : ι → ℂ := (W z).col 0
  have hCNonzero (x : Fin 3 → ℝ) : c (fun j => x j) ≠ 0 := by
    intro hz
    let z : Fin 3 → ℂ := fun j => x j
    have hcol : W z *ᵥ Pi.single 0 1 = c z := mulVec_single_one _ _
    have he := (hWreal x).2 (Pi.single 0 1) (hcol.trans hz)
    simpa using congrFun he 0
  let S' := s ∩ star ⁻¹' s
  have hSopen : IsOpen S' := hs.inter (hs.preimage continuous_star)
  have hSstar (z : Fin 3 → ℂ) (hz : z ∈ S') : star z ∈ S' := ⟨hz.2, by simpa using hz.1⟩
  have hC (i : ι) : DifferentiableOn ℂ (fun z => c z i) S' :=
    (hWhol i 0).mono Set.inter_subset_left
  have hG : DifferentiableOn ℂ (wannierGramPair c c) S' := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold wannierGramPair
    apply DifferentiableAt.fun_sum
    intro i _
    have hd := ((hC i (star z) (hSstar z hz)).differentiableAt
      (hSopen.mem_nhds (hSstar z hz))).star_star
    rw [star_star] at hd
    exact hd.mul ((hC i z hz).differentiableAt (hSopen.mem_nhds hz))
  let t := S' ∩ {z | 0 < (wannierGramPair c c z).re}
  have ht : IsOpen t := hG.continuousOn.isOpen_inter_preimage hSopen
    (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const) Complex.continuous_re)
  have htReal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ t := by
    let z : Fin 3 → ℂ := fun j => x j
    have he : star z = z := by
      funext j
      simp [z, Pi.star_apply]
    have hSreal : z ∈ S' := ⟨hReal x, by change star z ∈ s; rw [he]; exact hReal x⟩
    obtain ⟨i, hi⟩ : ∃ i, c z i ≠ 0 := by
      by_contra! hh
      exact hCNonzero x (funext hh)
    refine ⟨hSreal, ?_⟩
    change 0 < (wannierGramPair c c z).re
    rw [wannier_gram_pair_real_self c x, Complex.ofReal_re]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖c z j‖) (Finset.mem_univ i))
  let V := wannierGramUnit c
  have hVhol (i : ι) : DifferentiableOn ℂ (fun z => V z i) t := by
    intro z hz
    have hN := hSopen.mem_nhds hz.1
    exact (wannier_gram_unit_differentiableAt c z i ((hC i z hz.1).differentiableAt hN)
      ((hG z hz.1).differentiableAt hN) hz.2).differentiableWithinAt
  have hVper (z : Fin 3 → ℂ) (j : Fin 3) :
      V (Function.update z j (z j + 2 * Real.pi)) = V z := by
    have hc (w : Fin 3 → ℂ) : c (Function.update w j (w j + 2 * Real.pi)) = c w :=
      congrArg (fun M : Matrix ι (Fin 1) ℂ => M.col 0) (hWper w j)
    have hConj : (fun k => conj (Function.update z j (z j + 2 * Real.pi) k)) =
        Function.update (fun k => conj (z k)) j (conj (z j) + 2 * Real.pi) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self, map_add, ← hTC, Complex.conj_ofReal]
      · simp only [Function.update_of_ne hk]
    funext i
    simp only [V, wannierGramUnit, wannierGramPair, hc, hConj]
  have hVframe (x : Fin 3 → ℝ) :
      (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range := by
    let z : Fin 3 → ℂ := fun j => x j
    have hUnitV : (∑ i, ‖V z i‖ ^ 2) = 1 := wannier_gram_unit_real c x (hCNonzero x)
    have hVne : V z ≠ 0 := by
      intro h
      rw [h] at hUnitV
      simp at hUnitV
    have hcFixed : P z *ᵥ c z = c z :=
      congrArg (fun M : Matrix ι (Fin 1) ℂ => M.col 0) (hWreal x).1
    have hForm : V z = (Complex.sqrt (wannierGramPair c c z))⁻¹ • c z := by
      funext i
      simp [V, wannierGramUnit, div_eq_inv_mul]
    refine ⟨hUnitV, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨V z, ?_⟩
      change P z *ᵥ V z = V z
      rw [hForm, mulVec_smul, hcFixed]
    · rw [finrank_range_mulVecLin, hPRank x, finrank_span_singleton hVne]
  exact ⟨V, t, ht, fun _ hz => hz.1.1, htReal, hVhol, hVper, hVframe⟩

end Coelestis.SolidElectronic
