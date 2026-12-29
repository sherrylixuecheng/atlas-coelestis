import Coelestis.SolidElectronic.WannierThreeDimensionalSeam

/-!
# BS-15 · Three zero face fluxes give a rank-one Bloch section in three dimensions

The left face has an angular analytic projector extension. Its zero flux
gives a continuous periodic section by the two-dimensional criterion.
Fourier approximation and projection give a smooth nonzero edge field.
Repeated projections through small horizontal steps transport this field
across the slab. Compactness gives a single step size and a smooth
horizontal cutoff extends the section off the slab. The other two face
fluxes remove the remaining seam winding, giving a normalized continuous
section on the whole three-torus.

The hypotheses describe a real finite-dimensional smooth periodic
projector with one analytic face extension. Three-dimensional analytic
regularization and decay, higher rank, and the continuum Hamiltonian are
outside this theorem. For the three-dimensional matching-matrix method
see Cornean and Monaco, https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

private lemma three_dimensional_descend_base {E : Type*} [TopologicalSpace E]
    (u : ℝ × ℝ → E) (hu : Continuous u)
    (hX : ∀ y, Function.Periodic (fun x => u (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => u (x, y)) 1) :
    ∃ g : C(UnitAddCircle × UnitAddCircle, E),
      ∀ x y : ℝ, g ((x : UnitAddCircle), (y : UnitAddCircle)) = u (x, y) := by
  let v (x : ℝ) : UnitAddCircle → E := (hY x).lift
  have hV (y : UnitAddCircle) : Function.Periodic (fun x => v x y) 1 := by
    induction y using QuotientAddGroup.induction_on with
    | H y => exact hX y
  let g (q : UnitAddCircle × UnitAddCircle) : E := (hV q.2).lift q.1
  let c (x : ℝ) : UnitAddCircle := x
  have hc : Continuous c := AddCircle.continuous_mk' 1
  have hOpen : IsOpenMap c := QuotientAddGroup.isOpenMap_coe
  have hSurj : Function.Surjective c :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).surjective
  have hQuot : IsQuotientMap (Prod.map c c) :=
    (hOpen.prodMap hOpen).isQuotientMap
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)) (hSurj.prodMap hSurj)
  have hCont : Continuous g := by
    apply hQuot.continuous_iff.mpr
    change Continuous u
    exact hu
  exact ⟨⟨g, hCont⟩, fun _ _ => rfl⟩

private theorem wannier_slab_transport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (Q : ℝ × (ℝ × ℝ) → E →L[ℂ] E) (hQ : ContDiff ℝ 2 Q)
    (hPerY : ∀ x z : ℝ, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y : ℝ, Function.Periodic (fun z => Q (x, y, z)) 1)
    (hIdem : ∀ p v, Q p (Q p v) = Q p v)
    (b : ℝ × ℝ → E) (hb : ContDiff ℝ 2 b)
    (hbY : ∀ z, Function.Periodic (fun y => b (y, z)) 1)
    (hbZ : ∀ y, Function.Periodic (fun z => b (y, z)) 1)
    (hbFix : ∀ p, Q (0, p) (b p) = b p) (hbNonzero : ∀ p, b p ≠ 0) :
    ∃ u : ℝ × (ℝ × ℝ) → E, ContDiff ℝ 2 u ∧
      (∀ x z, Function.Periodic (fun y => u (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) ∧
      (∀ p, u p ≠ 0) ∧
      ∀ p, p.1 ∈ Icc (0 : ℝ) 1 → Q p (u p) = u p := by
  let C : Set (ℝ × (ℝ × ℝ)) := Icc (-2 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hQ.continuous.continuousOn) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  let D : ℝ := (N : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hWidth : 2 / D < δ := by
    change 1 / D < δ / 2 at hN
    linarith [show 2 / D = 2 * (1 / D) by ring]
  let cutoff : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := by norm_num }
  let clip (x : ℝ) : ℝ := cutoff x * x
  have hClipSmooth : ContDiff ℝ 2 clip := cutoff.contDiff.mul contDiff_id
  have hClipBound (x : ℝ) : |clip x| ≤ 2 := by
    by_cases hx : |x| ≤ 2
    · have hCut : |cutoff x| ≤ 1 := by
        rw [abs_of_nonneg cutoff.nonneg]
        exact cutoff.le_one
      rw [show clip x = cutoff x * x from rfl, abs_mul]
      calc
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hCut (abs_nonneg x)
        _ ≤ 2 := by simpa only [one_mul] using hx
    · have hz : cutoff x = 0 := cutoff.zero_of_le_dist
        (by simpa [cutoff, Real.dist_eq] using (not_le.mp hx).le)
      simp [clip, hz]
  have hClipEq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
    have h := cutoff.one_of_mem_closedBall (x := x)
      (by simpa [cutoff, Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hx.1] using hx.2)
    simp [clip, h]
  let r (n : ℕ) (x : ℝ) : ℝ := n / D * clip x
  have hR0 (x : ℝ) : r 0 x = 0 := by simp [r]
  have hRFinal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : r (N + 1) x = x := by
    simp only [r, Nat.cast_add, Nat.cast_one]
    change D / D * clip x = x
    rw [div_self hD.ne', one_mul, hClipEq x hx]
  have hRBound (n : ℕ) (hn : n ≤ N + 1) (x : ℝ) : r n x ∈ Icc (-2 : ℝ) 2 := by
    apply abs_le.mp
    have hRatio : (n : ℝ) / D ≤ 1 := by
      apply (div_le_one hD).2
      change (n : ℝ) ≤ (N : ℝ) + 1
      exact_mod_cast hn
    rw [show r n x = (n : ℝ) / D * clip x from rfl, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le)]
    calc
      _ ≤ 1 * |clip x| := mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)
      _ ≤ 2 := by simpa only [one_mul] using hClipBound x
  have hRStep (n : ℕ) (x : ℝ) : dist (r (n + 1) x) (r n x) ≤ 2 / D := by
    have hDiff : r (n + 1) x - r n x = clip x / D := by
      simp only [r, Nat.cast_add, Nat.cast_one]
      ring
    rw [Real.dist_eq, hDiff, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hClipBound x) hD.le
  have hOperatorStep (n : ℕ) (hn : n + 1 ≤ N + 1) (x : ℝ) (p : ℝ × ℝ) :
      ‖Q (r (n + 1) x, p) - Q (r n x, p)‖ < 1 := by
    let q : ℝ × ℝ := (Int.fract p.1, Int.fract p.2)
    have hqy : q.1 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hqz : q.2 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hPeriod (t : ℝ) : Q (t, q) = Q (t, p) := by
      calc
        _ = Q (t, p.1, q.2) := by
          simpa only [q, Int.fract, zsmul_eq_mul, mul_one] using
            ((hPerY t q.2).zsmul ⌊p.1⌋).sub_eq p.1
        _ = _ := by simpa only [q, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using
          ((hPerZ t p.1).zsmul ⌊p.2⌋).sub_eq p.2
    have hm : (r (n + 1) x, q) ∈ C := ⟨hRBound _ hn x, hqy, hqz⟩
    have hl : (r n x, q) ∈ C := ⟨hRBound _ (by omega) x, hqy, hqz⟩
    have hdist : dist ((r (n + 1) x, q) : ℝ × (ℝ × ℝ)) (r n x, q) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist (r (n + 1) x) (r n x))]
      exact (hRStep n x).trans_lt hWidth
    have hh := hClose _ hm _ hl hdist
    simpa only [hPeriod, dist_eq_norm] using hh
  let S : ℕ → ℝ × (ℝ × ℝ) → E := fun n => Nat.rec (fun p => b p.2)
    (fun n f p => Q (r (n + 1) p.1, p.2) (f p)) n
  have hSC (n : ℕ) : ContDiff ℝ 2 (S n) := by
    induction n with
    | zero => exact hb.comp contDiff_snd
    | succ n ih =>
        have hr : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => (r (n + 1) p.1, p.2)) :=
          ((contDiff_const.mul hClipSmooth).comp contDiff_fst).prodMk contDiff_snd
        let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
        exact (L.contDiff.comp (hQ.comp hr)).clm_apply ih
  have hSY (n : ℕ) (x z : ℝ) : Function.Periodic (fun y => S n (x, y, z)) 1 := by
    induction n with
    | zero => exact hbY z
    | succ n ih =>
        intro y
        change Q (r (n + 1) x, y + 1, z) (S n (x, y + 1, z)) =
          Q (r (n + 1) x, y, z) (S n (x, y, z))
        exact congrArg₂ (fun (A : E →L[ℂ] E) (v : E) => A v)
          (hPerY (r (n + 1) x) z y) (ih y)
  have hSZ (n : ℕ) (x y : ℝ) : Function.Periodic (fun z => S n (x, y, z)) 1 := by
    induction n with
    | zero => exact hbZ y
    | succ n ih =>
        intro z
        change Q (r (n + 1) x, y, z + 1) (S n (x, y, z + 1)) =
          Q (r (n + 1) x, y, z) (S n (x, y, z))
        exact congrArg₂ (fun (A : E →L[ℂ] E) (v : E) => A v)
          (hPerZ (r (n + 1) x) y z) (ih z)
  have hSFix (n : ℕ) (p : ℝ × (ℝ × ℝ)) : Q (r n p.1, p.2) (S n p) = S n p := by
    cases n with
    | zero =>
        change Q (r 0 p.1, p.2) (b p.2) = b p.2
        rw [hR0]
        exact hbFix p.2
    | succ n => exact hIdem _ _
  have hSNonzero (n : ℕ) (hn : n ≤ N + 1) (p : ℝ × (ℝ × ℝ)) : S n p ≠ 0 := by
    induction n with
    | zero => exact hbNonzero p.2
    | succ n ih =>
        have hv := ih (by omega)
        intro hz
        let A := Q (r (n + 1) p.1, p.2)
        let B := Q (r n p.1, p.2)
        have hStep : ‖B - A‖ < 1 := by
          rw [norm_sub_rev]
          exact hOperatorStep n hn p.1 p.2
        have ha : A (S n p) = 0 := hz
        have he : (B - A) (S n p) = S n p := by
          change B (S n p) - A (S n p) = S n p
          rw [ha, sub_zero]
          exact hSFix n p
        have hh := (B - A).le_opNorm (S n p)
        rw [he] at hh
        exact (not_lt_of_ge hh)
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right hStep (norm_pos_iff.mpr hv))
  refine ⟨S (N + 1), hSC (N + 1), hSY (N + 1), hSZ (N + 1), hSNonzero (N + 1) le_rfl, ?_⟩
  intro p hp
  have h := hSFix (N + 1) p
  rw [hRFinal p.1 hp] at h
  exact h


/-- Transport a continuous unit seed from the base torus and remove the remaining
seam using the transverse fluxes. -/
theorem wannier_rank_one_three_dimensional_section_from_base {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Q (1, y, z) = Q (0, y, z))
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (f : ℝ × ℝ → ι → ℂ) (hfCont : Continuous f)
    (hfX : ∀ y, Function.Periodic (fun x => f (x, y)) 1)
    (hfY : ∀ x, Function.Periodic (fun y => f (x, y)) 1)
    (hfFiber : ∀ p, (∑ i, ‖f p i‖ ^ 2) = 1 ∧ Q (0, p) *ᵥ f p = f p)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
        (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w := by
  classical
  let E := ι → ℂ
  let asCLM : Matrix ι ι ℂ →L[ℂ] (E →L[ℂ] E) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)
  let R (p : ℝ × (ℝ × ℝ)) : E →L[ℂ] E := asCLM (Q p)
  have hR : ContDiff ℝ 2 R := (asCLM.restrictScalars ℝ).contDiff.comp hSmooth
  have hRY (x z : ℝ) : Function.Periodic (fun y => R (x, y, z)) 1 := fun y =>
    congrArg asCLM (hPerY x z y)
  have hRZ (x y : ℝ) : Function.Periodic (fun z => R (x, y, z)) 1 := fun z =>
    congrArg asCLM (hPerZ x y z)
  have hREval (p : ℝ × (ℝ × ℝ)) (v : E) : R p v = Q p *ᵥ v := rfl
  have hRIdem (p : ℝ × (ℝ × ℝ)) (v : E) : R p (R p v) = R p v := by
    simp only [hREval, mulVec_mulVec, hIdem]
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  have hRBase : ContDiff ℝ 2 (fun p : ℝ × ℝ => R (0, p)) :=
    hR.comp (contDiff_const.prodMk contDiff_id)
  let C := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hC.bddAbove_image hRBase.continuous.norm.continuousOn
  let B := max 1 B₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (p : ℝ × ℝ) : ‖R (0, p)‖ ≤ B := by
    let q : ℝ × ℝ := (Int.fract p.1, Int.fract p.2)
    have hqy : q.1 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hqz : q.2 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have he : R (0, q) = R (0, p) := by
      calc
        _ = R (0, p.1, q.2) := by
          simpa only [q, Int.fract, zsmul_eq_mul, mul_one] using
            ((hRY 0 q.2).zsmul ⌊p.1⌋).sub_eq p.1
        _ = _ := by simpa only [q, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using
          ((hRZ 0 p.1).zsmul ⌊p.2⌋).sub_eq p.2
    rw [← he]
    exact (hB₀ (mem_image_of_mem (fun p => ‖R (0, p)‖) (show q ∈ C from ⟨hqy, hqz⟩))).trans
      (le_max_right _ _)
  obtain ⟨g, hg⟩ := three_dimensional_descend_base f hfCont hfX hfY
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
  let b (p : ℝ × ℝ) : E := R (0, p) (a p)
  let scalarRestriction := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hb : ContDiff ℝ 2 b :=
    (scalarRestriction.contDiff.comp hRBase).clm_apply (contDiff_pi.mpr hASmooth)
  have hbY (z₀ : ℝ) : Function.Periodic (fun y => b (y, z₀)) 1 := by
    intro y
    have he : a (y + 1, z₀) = a (y, z₀) := by
      funext i
      dsimp only [a]
      rw [hZX]
      exact wannier_entire_fourier_periodic (c i) 0 _
    simp only [b, hRY 0 z₀ y, he]
  have hbZ (y₀ : ℝ) : Function.Periodic (fun z => b (y₀, z)) 1 := by
    intro z₀
    have he : a (y₀, z₀ + 1) = a (y₀, z₀) := by
      funext i
      dsimp only [a]
      rw [hZY]
      exact wannier_entire_fourier_periodic (c i) 1 _
    simp only [b, hRZ 0 y₀ z₀, he]
  have hbFix (p : ℝ × ℝ) : R (0, p) (b p) = b p := hRIdem _ _
  have hbNZ (p : ℝ × ℝ) : b p ≠ 0 := by
    intro hZero
    have hfFix : R (0, p) (f p) = f p := by
      rw [hREval]
      exact (hfFiber p).2
    have h := (R (0, p)).le_opNorm (a p - f p)
    change R (0, p) (a p) = 0 at hZero
    rw [map_sub, hZero, hfFix, zero_sub, norm_neg] at h
    have hLower : A ≤ ‖f p‖ := by
      rw [← hg p.1 p.2]
      exact hMin _ (mem_univ _)
    have hSmall : ‖R (0, p)‖ * ‖a p - f p‖ ≤ B * ε :=
      mul_le_mul (hBound p) (hError p) (norm_nonneg _) hB.le
    have hHalf : B * ε = A / 2 := by dsimp [ε]; field_simp [hB.ne']
    linarith [hLower.trans (h.trans hSmall)]
  obtain ⟨w, hw, hwY, hwZ, hwNZ, hwFix⟩ :=
    wannier_slab_transport R hR hRY hRZ hRIdem b hb hbY hbZ hbFix hbNZ
  let norm2 (p : ℝ × (ℝ × ℝ)) : ℝ := ∑ i, ‖w p i‖ ^ 2
  have hPower (i : ι) : ContDiff ℝ 2 (fun p => ‖w p i‖ ^ 2) :=
    (contDiff_norm_sq ℂ).comp ((contDiff_pi.mp hw) i)
  have hNormC : ContDiff ℝ 2 norm2 := by
    unfold norm2
    exact ContDiff.sum fun i _ => hPower i
  have hNormPos (p : ℝ × (ℝ × ℝ)) : 0 < norm2 p := by
    obtain ⟨i, hi⟩ : ∃ i, w p i ≠ 0 := by
      by_contra! hn
      exact hwNZ p (funext hn)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖w p j‖) (Finset.mem_univ i))
  let scale (p : ℝ × (ℝ × ℝ)) : ℝ := (Real.sqrt (norm2 p))⁻¹
  have hScale : ContDiff ℝ 2 scale :=
    (hNormC.sqrt (fun p => (hNormPos p).ne')).inv (fun p => (Real.sqrt_pos.2 (hNormPos p)).ne')
  let u (i : ι) (p : ℝ × (ℝ × ℝ)) : ℂ := (scale p : ℂ) * w p i
  have hu (i : ι) : ContDiff ℝ 2 (u i) :=
    (Complex.ofRealCLM.contDiff.comp hScale).mul (contDiff_pi.mp hw i)
  have huuY (i : ι) (x z : ℝ) : Function.Periodic (fun y => u i (x, y, z)) 1 := fun y => by
    simp only [u, scale, norm2, hwY x z y]
  have huuZ (i : ι) (x y : ℝ) : Function.Periodic (fun z => u i (x, y, z)) 1 := fun z => by
    simp only [u, scale, norm2, hwZ x y z]
  have hNorm (p : ℝ × (ℝ × ℝ)) : ∑ i, conj (u i p) * u i p = 1 := by
    have hSquare : scale p ^ 2 * norm2 p = 1 := by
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
  have hFix (p : ℝ × (ℝ × ℝ)) (hp : p.1 ∈ Icc (0 : ℝ) 1) :
      Q p *ᵥ (fun i => u i p) = fun i => u i p := by
    change Q p *ᵥ ((scale p : ℂ) • w p) = (scale p : ℂ) • w p
    rw [mulVec_smul, ← hREval, hwFix p hp]
  have hEntry (i j : ι) : Differentiable ℝ (fun p => Q p i j) := by
    have hEntries : ContDiff ℝ 2 (fun p i j => Q p i j) := hSmooth
    exact ((contDiff_pi.mp ((contDiff_pi.mp hEntries) i)) j).differentiable (by norm_num)
  exact wannier_rank_one_slab_glue_of_transverse_flux_zero Q u hRank hHerm hPerX
    (fun i j => (hEntry i j).comp (differentiable_fst.prodMk
      (differentiable_snd.prodMk (differentiable_const (0 : ℝ)))))
    (fun i j => (hEntry i j).comp (differentiable_fst.prodMk
      ((differentiable_const (0 : ℝ)).prodMk differentiable_snd)))
    hu hNorm huuY huuZ hFix hFluxY hFluxZ

/-- Three vanishing coordinate-face fluxes give a global continuous unit
section of the rank-one projector in three dimensions. -/
theorem wannier_rank_one_three_dimensional_continuous_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Q (1, y, z) = Q (0, y, z))
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hFace : ∀ p : ℝ × ℝ, Q (0, p) = wannierUnitCylinderProjector P p)
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
        (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hPack (x : Fin 2 → ℝ) : Q (0, x 0 / T, x 1 / T) = P (fun j => x j) := by
    rw [hFace]
    unfold wannierUnitCylinderProjector
    apply congrArg P
    funext j
    fin_cases j
    · change ((T * (x 0 / T) : ℝ) : ℂ) = _
      rw [mul_comm T, div_mul_cancel₀ _ hT.ne'] <;> rfl
    · change ((T * (x 1 / T) : ℝ) : ℂ) = _
      rw [mul_comm T, div_mul_cancel₀ _ hT.ne'] <;> rfl
  have hf : WannierContinuousUnitSection P := by
    apply (wannier_rank_one_flux_zero_iff_continuous_unit_section P s hs hReal hAnalytic hPer
      (fun x => by rw [← hPack]; exact hIdem _)
      (fun x => by rw [← hPack]; exact hRank _)
      (fun x => by rw [← hPack]; exact hHerm _)).mp
    unfold wannierUnitProjectorFlux
    simpa only [hFace] using hFluxX
  obtain ⟨f, hfCont, hfX, hfY, hfFiber⟩ := hf
  exact wannier_rank_one_three_dimensional_section_from_base Q hSmooth hRank hHerm hIdem hPerX
    hPerY hPerZ f hfCont hfX hfY
    (fun p => ⟨(hfFiber p).1, by rw [hFace]; exact (hfFiber p).2⟩) hFluxY hFluxZ

end Coelestis.SolidElectronic
