import Coelestis.SolidElectronic.WannierThreeDimensionalDichotomy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# BS-15 · Three-dimensional rank-one Wannier localization

Periodicity and a compact real momentum cell give a common complex tube
inside the translates of an open domain of holomorphy, with one bound for
all orbital components. Apply the two-coordinate contour estimate to two
overlapping pairs of coordinates. Fubini interchanges the outer two
integrals for the second estimate. Both estimates bound the same
three-dimensional coefficient, so the larger pair of lattice frequencies
gives exponential decay in the sum of all three indices.

For a finite rank-one periodic orthogonal projector this gives the
three-dimensional localization criterion from the three coordinate
trace-curvature fluxes. The reverse implication uses the real restriction
of the periodic holomorphic frame. The coefficient bound concerns the
Wannier transform of this frame. For the localization argument see
Brouder et al., https://doi.org/10.1103/PhysRevLett.98.046402, and
Cornean and Monaco, https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Three angular-period Fourier integrals, taken from the first coordinate outwards. -/
noncomputable def wannierThreeDimensionalCoeff (U : ℂ → ℂ → ℂ → ℂ) (m n l : ℤ) : ℂ :=
  wannierStripCoeff (fun z => wannierTwoDimensionalCoeff (fun x y => U x y z) m n) l

private theorem three_dimensional_stripCoeff_real_bound (F : ℂ → ℂ) (n : ℤ) (B : ℝ)
    (hB : ∀ x : ℝ, ‖F x‖ ≤ B) : ‖wannierStripCoeff F n‖ ≤ B := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hpc : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  unfold wannierStripCoeff
  rw [norm_div, hpc, div_le_iff₀ hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => F x * Complex.exp ((n : ℂ) * I * x)) (a := 0) (b := 2 * Real.pi)
    (C := B) (fun x _ => by
      have hphase : ‖Complex.exp ((n : ℂ) * I * x)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
      simpa only [norm_mul, hphase, mul_one] using hB x)
  simpa only [sub_zero, abs_of_pos hp] using h

private theorem wannier_three_dimensional_swap_outer (U : ℂ → ℂ → ℂ → ℂ)
    (hU : Continuous (fun p : ℝ × (ℝ × ℝ) => U p.1 p.2.1 p.2.2))
    (m n l : ℤ) :
    wannierThreeDimensionalCoeff U m n l =
      wannierThreeDimensionalCoeff (fun x y z => U x z y) m l n := by
  let F (y z : ℂ) : ℂ := wannierStripCoeff (fun x => U x y z) m
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    let kernel (p : ℝ × ℝ) (x : ℝ) :=
      U x p.1 p.2 * Complex.exp ((m : ℂ) * I * (x : ℂ))
    have hKernel : Continuous kernel.uncurry := by
      change Continuous (fun p : (ℝ × ℝ) × ℝ =>
        U p.2 p.1.1 p.1.2 * Complex.exp ((m : ℂ) * I * (p.2 : ℂ)))
      exact (hU.comp (continuous_snd.prodMk continuous_fst)).mul
        (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_snd)))
    have h : Continuous (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(2 * Real.pi), kernel p x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hKernel 0 (2 * Real.pi)
    exact h.div_const (2 * Real.pi : ℂ)
  exact wannier_two_dimensional_coeff_swap F hF n l

set_option maxHeartbeats 1200000 in
/-- A jointly holomorphic periodic frame has exponentially decaying three-dimensional
Fourier coefficients, with one common rate and prefactor for all components. -/
theorem wannier_three_dimensional_joint_frame_decay {ι : Type*} [Fintype ι]
    (V : ℂ × (ℂ × ℂ) → ι → ℂ) (s : Set (ℂ × (ℂ × ℂ))) (hs : IsOpen s)
    (hReal : ∀ x y z : ℝ, ((x : ℂ), (y : ℂ), (z : ℂ)) ∈ s)
    (hPerX : ∀ y z : ℂ, Function.Periodic (fun x => V (x, y, z)) (2 * Real.pi : ℂ))
    (hPerY : ∀ x z : ℂ, Function.Periodic (fun y => V (x, y, z)) (2 * Real.pi : ℂ))
    (hPerZ : ∀ x y : ℂ, Function.Periodic (fun z => V (x, y, z)) (2 * Real.pi : ℂ))
    (hHol : ∀ i, DifferentiableOn ℂ (fun p => V p i) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (m n l : ℤ),
      ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z) i) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let embed (p : ℝ × (ℝ × ℝ)) : ℂ × (ℂ × ℂ) := (p.1, p.2.1, p.2.2)
  have hEmbed : Continuous embed := continuous_ofReal.prodMap (continuous_ofReal.prodMap continuous_ofReal)
  let R : Set (ℂ × (ℂ × ℂ)) := embed '' (Icc 0 T ×ˢ (Icc 0 T ×ˢ Icc 0 T))
  have hRCompact : IsCompact R := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hEmbed
  have hRs : R ⊆ s := by
    rintro _ ⟨p, _, rfl⟩
    exact hReal p.1 p.2.1 p.2.2
  obtain ⟨b, hb, hContained⟩ := hRCompact.exists_cthickening_subset_open hs hRs
  obtain ⟨c, hc, hCompact⟩ := hRCompact.exists_isCompact_cthickening
  let a := min b c
  have ha : 0 < a := lt_min hb hc
  let K := Metric.cthickening a R
  have hKs : K ⊆ s := (Metric.cthickening_mono (min_le_left _ _) _).trans hContained
  have hKCompact : IsCompact K := hCompact.of_isClosed_subset Metric.isClosed_cthickening
    (Metric.cthickening_mono (min_le_right _ _) _)
  have hKCont : ContinuousOn V K :=
    continuousOn_pi.2 fun i => ((hHol i).mono hKs).continuousOn
  obtain ⟨M₀, hM₀⟩ := hKCompact.bddAbove_image hKCont.norm
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  let off (z : ℂ) : ℤ := ⌊z.re / T⌋
  let shift (z : ℂ) : ℂ := off z • (T : ℂ)
  have hRe (z : ℂ) : (z - shift z).re ∈ Icc 0 T := by
    have hq₀ : (off z : ℝ) * T ≤ z.re := (le_div_iff₀ hT).mp (Int.floor_le _)
    have hq₁ : z.re < ((off z : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
    have hShiftRe : (shift z).re = (off z : ℝ) * T := by
      simp [shift, zsmul_eq_mul, Complex.mul_re]
    rw [add_mul, one_mul] at hq₁
    rw [mem_Icc, Complex.sub_re, hShiftRe]
    constructor <;> linarith
  have hIm (z : ℂ) : (z - shift z).im = z.im := by
    simp [shift, zsmul_eq_mul, Complex.mul_im]
  have hDist (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
    have h : z - (z.re : ℂ) = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [dist_eq_norm, h, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hTranslate (m n l : ℤ) :
      (fun p : ℂ × (ℂ × ℂ) => V (p - (m • (T : ℂ), n • (T : ℂ), l • (T : ℂ)))) = V := by
    funext p
    change V (p.1 - m • (T : ℂ), p.2.1 - n • (T : ℂ), p.2.2 - l • (T : ℂ)) = V p
    rw [hTC, ((hPerX _ _).zsmul m).sub_eq, ((hPerY _ _).zsmul n).sub_eq,
      ((hPerZ _ _).zsmul l).sub_eq]
  let τ (p : ℂ × (ℂ × ℂ)) := (shift p.1, shift p.2.1, shift p.2.2)
  let inTube (p : ℂ × (ℂ × ℂ)) : Prop :=
    |p.1.im| ≤ a ∧ |p.2.1.im| ≤ a ∧ |p.2.2.im| ≤ a
  have hReduced (p : ℂ × (ℂ × ℂ)) (hp : inTube p) : p - τ p ∈ K := by
    let q := p - τ p
    have hCenter : embed (q.1.re, q.2.1.re, q.2.2.re) ∈ R :=
      ⟨(q.1.re, q.2.1.re, q.2.2.re), ⟨hRe p.1, hRe p.2.1, hRe p.2.2⟩, rfl⟩
    have hClose : dist q (embed (q.1.re, q.2.1.re, q.2.2.re)) ≤ a := by
      simp only [Prod.dist_eq]
      change max (dist (p.1 - shift p.1) ((p.1 - shift p.1).re : ℂ))
        (max (dist (p.2.1 - shift p.2.1) ((p.2.1 - shift p.2.1).re : ℂ))
          (dist (p.2.2 - shift p.2.2) ((p.2.2 - shift p.2.2).re : ℂ))) ≤ a
      simp only [hDist, hIm]
      exact max_le hp.1 (max_le hp.2.1 hp.2.2)
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hCenter hClose
  have hTube (p : ℂ × (ℂ × ℂ)) (hp : inTube p) : ‖V p‖ ≤ M := by
    have hBound : ‖V (p - τ p)‖ ≤ M₀ :=
      hM₀ (mem_image_of_mem (fun q => ‖V q‖) (hReduced p hp))
    have hEq : V (p - τ p) = V p := congrFun (hTranslate (off p.1) (off p.2.1) (off p.2.2)) p
    rw [hEq] at hBound
    exact hBound.trans (le_max_right _ _)
  have hAnalytic (i : ι) (p : ℂ × (ℂ × ℂ)) (hp : inTube p) :
      DifferentiableAt ℂ (fun q => V q i) p := by
    have hp' : p - τ p ∈ s := hKs (hReduced p hp)
    have hDiff := ((hHol i) (p - τ p) hp').differentiableAt (hs.mem_nhds hp')
    have hComp := hDiff.comp p (differentiableAt_id.sub_const (τ p))
    have hEq : (fun q : ℂ × (ℂ × ℂ) => V (q - τ p) i) = fun q => V q i := by
      funext q
      exact congrFun (congrFun (hTranslate (off p.1) (off p.2.1) (off p.2.2)) q) i
    change DifferentiableAt ℂ (fun q => V (q - τ p) i) p at hComp
    rwa [hEq] at hComp
  have hZero : |(0 : ℝ)| ≤ a := by simpa only [abs_zero] using ha.le
  have hRealImag (x : ℝ) : |(x : ℂ).im| ≤ a := by simpa only [Complex.ofReal_im] using hZero
  have hEdge (x t : ℝ) (ht : |t| = a) : |((x : ℂ) + (t : ℂ) * I).im| ≤ a := by
    simpa [Complex.mul_im, ht]
  have hContinuous (i : ι) : Continuous (fun p : ℝ × (ℝ × ℝ) => V (embed p) i) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : embed p ∈ s := hReal p.1 p.2.1 p.2.2
    exact (((hHol i) _ hp).differentiableAt (hs.mem_nhds hp)).continuousAt.comp hEmbed.continuousAt
  have hPair (i : ι) (z : ℝ) (m n : ℤ) :
      ‖wannierTwoDimensionalCoeff (fun x y => V (x, y, z) i) m n‖ ≤
        M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
    apply wannier_two_dimensional_strip_decay _ ha hM _ _ _ _ _ _ _ m n
    · exact (hContinuous i).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    · intro y x
      exact congrFun (hPerX y z x) i
    · intro x y
      exact congrFun (hPerY x z y) i
    · intro y x hx
      have hPath : DifferentiableAt ℂ (fun t : ℂ => (t, (y : ℂ), (z : ℂ))) x :=
        differentiableAt_id.prodMk (differentiableAt_const ((y : ℂ), (z : ℂ)))
      exact ((hAnalytic i (x, y, z) ⟨hx, hRealImag y, hRealImag z⟩).comp x hPath).differentiableWithinAt
    · intro x y hy
      have hPath : DifferentiableAt ℂ (fun t : ℂ => ((x : ℂ), t, (z : ℂ))) y :=
        (differentiableAt_const (x : ℂ)).prodMk
          (differentiableAt_id.prodMk (differentiableAt_const (z : ℂ)))
      exact ((hAnalytic i (x, y, z) ⟨hRealImag x, hy, hRealImag z⟩).comp y hPath).differentiableWithinAt
    · intro x y t ht
      exact (norm_le_pi_norm _ i).trans
        (hTube ((x : ℂ) + (t : ℂ) * I, (y : ℂ), (z : ℂ)) ⟨hEdge x t ht, hRealImag y, hRealImag z⟩)
    · intro x y t ht
      exact (norm_le_pi_norm _ i).trans
        (hTube ((x : ℂ), (y : ℂ) + (t : ℂ) * I, (z : ℂ)) ⟨hRealImag x, hEdge y t ht, hRealImag z⟩)
  have hOtherPair (i : ι) (y : ℝ) (m l : ℤ) :
      ‖wannierTwoDimensionalCoeff (fun x z => V (x, y, z) i) m l‖ ≤
        M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(l : ℝ)|)) := by
    apply wannier_two_dimensional_strip_decay _ ha hM _ _ _ _ _ _ _ m l
    · exact (hContinuous i).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · intro z x
      exact congrFun (hPerX y z x) i
    · intro x z
      exact congrFun (hPerZ x y z) i
    · intro z x hx
      have hPath : DifferentiableAt ℂ (fun t : ℂ => (t, (y : ℂ), (z : ℂ))) x :=
        differentiableAt_id.prodMk (differentiableAt_const ((y : ℂ), (z : ℂ)))
      exact ((hAnalytic i (x, y, z) ⟨hx, hRealImag y, hRealImag z⟩).comp x hPath).differentiableWithinAt
    · intro x z hz
      have hPath : DifferentiableAt ℂ (fun t : ℂ => ((x : ℂ), (y : ℂ), t)) z :=
        (differentiableAt_const (x : ℂ)).prodMk
          ((differentiableAt_const (y : ℂ)).prodMk differentiableAt_id)
      exact ((hAnalytic i (x, y, z) ⟨hRealImag x, hRealImag y, hz⟩).comp z hPath).differentiableWithinAt
    · intro x z t ht
      exact (norm_le_pi_norm _ i).trans
        (hTube ((x : ℂ) + (t : ℂ) * I, (y : ℂ), (z : ℂ)) ⟨hEdge x t ht, hRealImag y, hRealImag z⟩)
    · intro x z t ht
      exact (norm_le_pi_norm _ i).trans
        (hTube ((x : ℂ), (y : ℂ), (z : ℂ) + (t : ℂ) * I) ⟨hRealImag x, hRealImag y, hEdge z t ht⟩)
  refine ⟨a / 4, M, by positivity, hM, fun i m n l => ?_⟩
  have hxy : ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z) i) m n l‖ ≤
      M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) :=
    three_dimensional_stripCoeff_real_bound _ _ _ (fun z => hPair i z m n)
  have hxz : ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z) i) m n l‖ ≤
      M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(l : ℝ)|)) := by
    rw [wannier_three_dimensional_swap_outer _ (hContinuous i) m n l]
    exact three_dimensional_stripCoeff_real_bound _ _ _ (fun y => hOtherPair i y m l)
  by_cases h : |(l : ℝ)| ≤ |(n : ℝ)|
  · refine hxy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    nlinarith [mul_nonneg ha.le (abs_nonneg (m : ℝ)), mul_le_mul_of_nonneg_left h ha.le]
  · refine hxz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    nlinarith [mul_nonneg ha.le (abs_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le]


/-- A three-dimensional periodic holomorphic normalized line frame with
exponentially localized Wannier coefficients. -/
def WannierThreeDimensionalLocalizedFrame {ι : Type*} [Fintype ι]
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (V : (Fin 3 → ℂ) → ι → ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
    (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
    (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
    (∀ x : Fin 3 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
      Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (m n l : ℤ),
      ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|))

private lemma wannier_three_dimensional_periodic_descend {E : Type*} [TopologicalSpace E]
    (f : ℝ × (ℝ × ℝ) → E) (hf : Continuous f)
    (hX : ∀ y z, Function.Periodic (fun x => f (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => f (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => f (x, y, z)) 1) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), E),
      ∀ x y z : ℝ, v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle)) = f (x, y, z) := by
  let fz (x y : ℝ) : UnitAddCircle → E := (hZ x y).lift
  have hy (x : ℝ) (z : UnitAddCircle) : Function.Periodic (fun y => fz x y z) 1 := by
    induction z using QuotientAddGroup.induction_on with
    | H z => exact hY x z
  let fyz (x : ℝ) (y z : UnitAddCircle) := (hy x z).lift y
  have hx (y z : UnitAddCircle) : Function.Periodic (fun x => fyz x y z) 1 := by
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      induction z using QuotientAddGroup.induction_on with
      | H z => exact hX y z
  let v (p : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := (hx p.2.1 p.2.2).lift p.1
  let c (x : ℝ) : UnitAddCircle := x
  let q := Prod.map c (Prod.map c c)
  have hc : Continuous c := AddCircle.continuous_mk' 1
  have ho : IsOpenMap c := QuotientAddGroup.isOpenMap_coe
  have hs : Function.Surjective c :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).surjective
  have hq : IsQuotientMap q :=
    (ho.prodMap (ho.prodMap ho)).isQuotientMap (hc.prodMap (hc.prodMap hc))
      (hs.prodMap (hs.prodMap hs))
  have hCont : Continuous v := by
    apply hq.continuous_iff.mpr
    change Continuous f
    exact hf
  exact ⟨⟨v, hCont⟩, fun _ _ _ => rfl⟩

private lemma wannier_three_dimensional_localized_has_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hIdem : ∀ p, Q p * Q p = Q p)
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ))
    (hCompat : ∀ x : Fin 3 → ℝ,
      Q (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = P (fun j => x j))
    (h : WannierThreeDimensionalLocalizedFrame P s) : WannierThreeDimensionalUnitSection Q := by
  obtain ⟨V, t, _, _, ht, _, hReal, hHol, hPer, hFrame, _, _, _⟩ := h
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let angle (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ := ![T * p.1, T * p.2.1, T * p.2.2]
  let z (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℂ := fun j => angle p j
  let f := V ∘ z
  have hz : Continuous z := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)
    · exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.comp continuous_snd))
    · exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_snd.comp continuous_snd))
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : z p ∈ t := hReal (angle p)
    exact ((hHol i _ hp).differentiableAt (ht.mem_nhds hp)).continuousAt.comp hz.continuousAt
  have hX (y r : ℝ) : Function.Periodic (fun x => f (x, y, r)) 1 := by
    intro x
    have he : z (x + 1, y, r) = Function.update (z (x, y, r)) 0
        (z (x, y, r) 0 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [z, angle, T, mul_add, Complex.ofReal_mul, Complex.ofReal_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg V he).trans (hPer _ _)
  have hY (x r : ℝ) : Function.Periodic (fun y => f (x, y, r)) 1 := by
    intro y
    have he : z (x, y + 1, r) = Function.update (z (x, y, r)) 1
        (z (x, y, r) 1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [z, angle, T, mul_add, Complex.ofReal_mul, Complex.ofReal_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg V he).trans (hPer _ _)
  have hZ (x y : ℝ) : Function.Periodic (fun r => f (x, y, r)) 1 := by
    intro r
    have he : z (x, y, r + 1) = Function.update (z (x, y, r)) 2
        (z (x, y, r) 2 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [z, angle, T, mul_add, Complex.ofReal_mul, Complex.ofReal_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg V he).trans (hPer _ _)
  obtain ⟨v, hv⟩ := wannier_three_dimensional_periodic_descend f hf hX hY hZ
  refine ⟨v, fun x _ y _ r _ => ?_⟩
  dsimp only
  rw [hv]
  have hQ (p : ℝ × (ℝ × ℝ)) : Q p = P (z p) := by
    have he := hCompat (angle p)
    change Q (T * p.1 / T, T * p.2.1 / T, T * p.2.2 / T) = P (z p) at he
    simpa only [mul_div_cancel_left₀ _ hT.ne', Prod.eta] using he
  have hNorm := (hFrame (angle (x, y, r))).1
  have hRange := (hFrame (angle (x, y, r))).2
  constructor
  · simpa only [f, Function.comp_apply, z, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, Complex.ofReal_one] using
      congrArg (fun a : ℝ => (a : ℂ)) hNorm
  · have hMem : f (x, y, r) ∈ (Q (x, y, r)).mulVecLin.range := by
      rw [hQ, ← hRange]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨w, hw⟩ := hMem
    change Q (x, y, r) *ᵥ w = f (x, y, r) at hw
    rw [← hw, mulVec_mulVec, hIdem]

/-- The three coordinate trace fluxes vanish exactly when a finite rank-one
band has a periodic holomorphic line frame with localized Wannier coefficients. -/
theorem wannier_rank_one_three_dimensional_flux_zero_iff_exponential_localization {ι : Type*}
    [Fintype ι]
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
    : ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      WannierThreeDimensionalLocalizedFrame P s := by
  constructor
  · intro hFlux
    obtain ⟨V, t, ht, hts, htReal, hVhol, hVper, hVframe⟩ :=
      wannier_rank_one_three_dimensional_holomorphic_frame Q hSmooth hRank hHerm hIdem
        hPerX hPerY hPerZ P s hs hReal hHol hPer hCompat hFlux
    let pack (p : ℂ × (ℂ × ℂ)) : Fin 3 → ℂ := ![p.1, p.2.1, p.2.2]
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
    have hRP (x y r : ℝ) : pack (x, y, r) ∈ t := by
      have he : pack (x, y, r) = fun i => ((![x, y, r] : Fin 3 → ℝ) i : ℂ) := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      exact htReal _
    have hX (y r : ℂ) : Function.Periodic (fun x => V (pack (x, y, r))) (2 * Real.pi : ℂ) := by
      intro x
      have he : pack (x + 2 * Real.pi, y, r) = Function.update (pack (x, y, r)) 0
          (pack (x, y, r) 0 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change V (pack (x + 2 * (Real.pi : ℂ), y, r)) = V (pack (x, y, r))
      rw [he, hVper]
    have hY (x r : ℂ) : Function.Periodic (fun y => V (pack (x, y, r))) (2 * Real.pi : ℂ) := by
      intro y
      have he : pack (x, y + 2 * Real.pi, r) = Function.update (pack (x, y, r)) 1
          (pack (x, y, r) 1 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change V (pack (x, y + 2 * (Real.pi : ℂ), r)) = V (pack (x, y, r))
      rw [he, hVper]
    have hZ (x y : ℂ) : Function.Periodic (fun r => V (pack (x, y, r))) (2 * Real.pi : ℂ) := by
      intro r
      have he : pack (x, y, r + 2 * Real.pi) = Function.update (pack (x, y, r)) 2
          (pack (x, y, r) 2 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change V (pack (x, y, r + 2 * (Real.pi : ℂ))) = V (pack (x, y, r))
      rw [he, hVper]
    obtain ⟨a, M, ha, hM, hDecay⟩ := wannier_three_dimensional_joint_frame_decay (V ∘ pack)
      (pack ⁻¹' t) (ht.preimage hPack.continuous) hRP hX hY hZ
      (fun i => (hVhol i).comp hPack.differentiableOn (fun _ hz => hz))
    exact ⟨V, t, a, M, ht, hts, htReal, hVhol, hVper, hVframe, ha, hM, hDecay⟩
  · intro h
    exact (wannier_rank_one_three_dimensional_flux_zero_iff_unit_section Q hSmooth hRank hHerm hIdem
      hPerX hPerY hPerZ).mpr (wannier_three_dimensional_localized_has_unit_section Q hIdem P s hCompat h)

end Coelestis.SolidElectronic
