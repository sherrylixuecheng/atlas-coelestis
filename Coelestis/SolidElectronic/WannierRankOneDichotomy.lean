import Coelestis.SolidElectronic.WannierCylinderTransport

/-!
# BS-15 · Two-dimensional rank-one projector flux and Wannier localization

Finite-dimensional periodic analytic rank-one orthogonal projectors admit
a continuous unit Bloch section exactly when their trace-curvature flux
through the unit momentum cell vanishes. The sufficiency theorem also
gives a periodic holomorphic frame with exponentially decaying Wannier
coefficients. For necessity it is enough to approximate a continuous torus
section by Fourier polynomials, project the result back into the line, and
normalize. Stokes' theorem for this smooth periodic section then gives
zero integrated projector curvature.

The equivalence uses a localized Wannier basis supplied by a Bloch frame.
It does not infer a frame from decay bounds on an arbitrary coefficient
sequence. For the localization criterion see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
The finite-coordinate trace flux and the continuum Chern class
identification are different steps. Catalogue parent BS-15.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The integrated trace curvature on the unit cell of a two-dimensional band. -/
noncomputable def wannierUnitProjectorFlux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) : ℝ :=
  ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
    wannierProjectorTraceCurvature (wannierUnitCylinderProjector P) (1, 0) (0, 1) k

/-- A continuous periodic unit section of the real projector, in unit coordinates. -/
def WannierContinuousUnitSection {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) : Prop :=
  ∃ u : ℝ × ℝ → ι → ℂ, Continuous u ∧
    (∀ y, Function.Periodic (fun x => u (x, y)) 1) ∧
    (∀ x, Function.Periodic (fun y => u (x, y)) 1) ∧
    ∀ p, (∑ i, ‖u p i‖ ^ 2) = 1 ∧ wannierUnitCylinderProjector P p *ᵥ u p = u p

/-- A periodic holomorphic normalized line frame with uniformly localized coefficients. -/
def WannierExponentiallyLocalizedLineFrame {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) : Prop :=
  ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
    (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
    (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
    (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
      Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧
    ∀ (i : ι) (m n : ℤ),
      ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
        M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|))

private lemma wannier_descend_unit_periodic {E : Type*} [TopologicalSpace E]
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

private lemma wannier_localized_has_continuous_section {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ))
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (h : WannierExponentiallyLocalizedLineFrame P s) : WannierContinuousUnitSection P := by
  obtain ⟨V, t, _, _, ht, _, hReal, hVhol, hPer, hFrame, _, _, _⟩ := h
  let f (p : ℝ × ℝ) : Fin 2 → ℝ := ![2 * Real.pi * p.1, 2 * Real.pi * p.2]
  let z (p : ℝ × ℝ) : Fin 2 → ℂ := fun j => f p j
  have hz : Continuous z := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)
    · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)
  have hZx (x y : ℝ) : z (x + 1, y) =
      Function.update (z (x, y)) 0 (z (x, y) 0 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, f, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hZy (x y : ℝ) : z (x, y + 1) =
      Function.update (z (x, y)) 1 (z (x, y) 1 + 2 * Real.pi) := by
    funext j
    fin_cases j <;> simp [z, f, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨V ∘ z, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro p
    have hzp := hReal (f p)
    exact (((hVhol i) _ hzp).differentiableAt (ht.mem_nhds hzp)).continuousAt.comp hz.continuousAt
  · intro y x
    change V (z (x + 1, y)) = V (z (x, y))
    rw [hZx, hPer]
  · intro x y
    change V (z (x, y + 1)) = V (z (x, y))
    rw [hZy, hPer]
  · intro p
    have hMem : V (z p) ∈ (P (z p)).mulVecLin.range := by
      rw [← (hFrame (f p)).2]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨w, hw⟩ := hMem
    refine ⟨(hFrame (f p)).1, ?_⟩
    have hQ : wannierUnitCylinderProjector P p = P (z p) := by
      apply congrArg P
      funext j
      fin_cases j <;> rfl
    change P (z p) *ᵥ w = V (z p) at hw
    change wannierUnitCylinderProjector P p *ᵥ V (z p) = V (z p)
    rw [hQ, ← hw, mulVec_mulVec, hIdem (f p)]

private theorem wannier_flux_zero_from_continuous_unit_section {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ))
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
    (hf : WannierContinuousUnitSection P) : wannierUnitProjectorFlux P = 0 := by
  classical
  obtain ⟨f, hfCont, hfX, hfY, hfFiber⟩ := hf
  obtain ⟨g, hg⟩ := wannier_descend_unit_periodic f hfCont hfX hfY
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
  let Q := wannierUnitCylinderProjector P
  have hQ (p : ℝ × ℝ) : Q p = P (z p) := by
    apply congrArg P
    funext j
    fin_cases j <;> rfl
  have hzDiff : ContDiff ℝ 2 z := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hQDiff (i j : ι) : ContDiff ℝ 2 (fun p => Q p i j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have ha : AnalyticAt ℝ (fun q => P q i j) (z p) :=
      ((hAnalytic i j) _ (hReal (x p))).restrictScalars
    have hd : ContDiffAt ℝ 2 (fun q => P (z q) i j) p := ha.contDiffAt.comp p hzDiff.contDiffAt
    simpa only [← hQ] using hd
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
    exact ContDiff.sum fun j _ => (hQDiff i j).mul (hASmooth j)
  have hWX (y : ℝ) : Function.Periodic (fun r => w (r, y)) 1 := by
    intro r
    have ha : a (r + 1, y) = a (r, y) := by
      funext i
      dsimp only [a]
      rw [hZX]
      exact wannier_entire_fourier_periodic (c i) 0 _
    simp only [w, hQ, hZX, hPer, ha]
  have hWY (r : ℝ) : Function.Periodic (fun y => w (r, y)) 1 := by
    intro y
    have ha : a (r, y + 1) = a (r, y) := by
      funext i
      dsimp only [a]
      rw [hZY]
      exact wannier_entire_fourier_periodic (c i) 1 _
    simp only [w, hQ, hZY, hPer, ha]
  have hWFix (p : ℝ × ℝ) : Q p *ᵥ w p = w p := by
    have he : P (z p) * P (z p) = P (z p) := hIdem (x p)
    simp only [w, mulVec_mulVec, hQ, he]
  have hWNZ (p : ℝ × ℝ) : w p ≠ 0 := by
    intro hZero
    have h := hUpper (x p) (a p - f p)
    rw [← hQ, mulVec_sub, show Q p *ᵥ a p = w p from rfl, (hfFiber p).2,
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
  have hRankQ (p : ℝ × ℝ) : (Q p).rank = 1 := by rw [hQ]; exact hRank (x p)
  have hHermQ (p : ℝ × ℝ) : (Q p).IsHermitian := by rw [hQ]; exact hHerm (x p)
  unfold wannierUnitProjectorFlux
  calc
    _ = ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
        (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro k hk
      exact wannier_rank_one_cell_projector_curvature Q u
        (fun i j => (hQDiff i j).differentiable (by norm_num)) hu hNorm hRankQ hHermQ hFix k hk
    _ = 0 := berry_periodic_section_curvature_zero u (0, 0) (1, 1)
      (by norm_num [Prod.le_def]) hu hEdgesX hEdgesY

private lemma wannier_orthogonal_projector_mulVec_bound {ι : Type*} [Fintype ι]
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

private lemma wannier_projector_uniform_mulVec_bound {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖ := by
  refine ⟨(Fintype.card ι : ℝ) + 1, by positivity, fun x v => ?_⟩
  exact (wannier_orthogonal_projector_mulVec_bound _ (hIdem x) (hHerm x) v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- Vanishing projector Berry flux is equivalent to a continuous periodic unit section. -/
theorem wannier_rank_one_flux_zero_iff_continuous_unit_section {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    : wannierUnitProjectorFlux P = 0 ↔ WannierContinuousUnitSection P := by
  obtain ⟨B, hB, hUpper⟩ := wannier_projector_uniform_mulVec_bound P hIdem hHerm
  constructor
  · intro hFlux
    have hFrame : WannierExponentiallyLocalizedLineFrame P s :=
      wannier_rank_one_localization_from_projector_zero_flux P s hs hReal hAnalytic
        hPer hIdem hRank hHerm hB hUpper hFlux
    exact wannier_localized_has_continuous_section P s hIdem hFrame
  · exact wannier_flux_zero_from_continuous_unit_section P s hReal hAnalytic hPer hIdem hRank
      hHerm hB hUpper

/-- Vanishing projector Berry flux is equivalent to a periodic holomorphic
line frame with exponential Wannier localization. -/
theorem wannier_rank_one_flux_zero_iff_exponential_localization {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    : wannierUnitProjectorFlux P = 0 ↔ WannierExponentiallyLocalizedLineFrame P s := by
  obtain ⟨B, hB, hUpper⟩ := wannier_projector_uniform_mulVec_bound P hIdem hHerm
  constructor
  · exact wannier_rank_one_localization_from_projector_zero_flux P s hs hReal hAnalytic
      hPer hIdem hRank hHerm hB hUpper
  · intro h
    exact (wannier_rank_one_flux_zero_iff_continuous_unit_section P s hs hReal hAnalytic
      hPer hIdem hRank hHerm).mpr (wannier_localized_has_continuous_section P s hIdem h)


end Coelestis.SolidElectronic
