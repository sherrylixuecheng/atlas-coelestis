import Coelestis.SolidElectronic.WannierProjectedGram
import Coelestis.SolidElectronic.WannierTwoDimensionalStripDecay
import Mathlib.Topology.MetricSpace.Thickening

/-!
# BS-15 · Uniform two-dimensional Wannier localization from a joint analytic frame

Periodicity reduces both real parts to the angular cell. A compact thickening
of that cell fits inside any open domain of holomorphy containing the real
zone. Translations transfer differentiability and the common bound on this
compact neighborhood to the full complex tube. Restriction to either
coordinate and contour shifting now give exponential decay of all the
Wannier coefficients with one rate and one prefactor.

The rank-two specialization constructs the orthonormal frame from continuous
seeds by Fourier approximation and reflected Gram normalization. The
existence of continuous seeds from the Chern numbers and the spectral
projector construction for continuum Hamiltonians remain separate.
For the analytic Bloch frame localization argument see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix Set

namespace Coelestis.SolidElectronic

/-- Local analyticity near the real zone and global angular periodicity suffice for a
single exponential bound on every component of a finite frame. -/
theorem wannier_joint_periodic_frame_decay {ι : Type*} [Fintype ι]
    (V : ℂ × ℂ → ι → ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hPerX : ∀ w : ℂ, Function.Periodic (fun z => V (z, w)) (2 * Real.pi : ℂ))
    (hPerY : ∀ z : ℂ, Function.Periodic (fun w => V (z, w)) (2 * Real.pi : ℂ))
    (hHol : ∀ i, DifferentiableOn ℂ (fun p => V p i) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V (z, w) i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let embed (p : ℝ × ℝ) : ℂ × ℂ := (p.1, p.2)
  have hEmbed : Continuous embed := (continuous_ofReal.comp continuous_fst).prodMk
    (continuous_ofReal.comp continuous_snd)
  let R : Set (ℂ × ℂ) := embed '' (Icc 0 T ×ˢ Icc 0 T)
  have hRCompact : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image hEmbed
  have hRs : R ⊆ s := by
    rintro _ ⟨p, _, rfl⟩
    exact hReal p.1 p.2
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
  have hTranslate (n m : ℤ) :
      (fun p : ℂ × ℂ => V (p - (n • (T : ℂ), m • (T : ℂ)))) = V := by
    funext p
    change V (p.1 - n • (T : ℂ), p.2 - m • (T : ℂ)) = V p
    rw [hTC, ((hPerX _).zsmul n).sub_eq, ((hPerY _).zsmul m).sub_eq]
  have hReduced (p : ℂ × ℂ) (hx : |p.1.im| ≤ a) (hy : |p.2.im| ≤ a) :
      p - (shift p.1, shift p.2) ∈ K := by
    let q : ℂ × ℂ := p - (shift p.1, shift p.2)
    have hCenter : embed (q.1.re, q.2.re) ∈ R :=
      ⟨(q.1.re, q.2.re), ⟨hRe p.1, hRe p.2⟩, rfl⟩
    have hClose : dist q (embed (q.1.re, q.2.re)) ≤ a := by
      rw [Prod.dist_eq]
      change max (dist (p.1 - shift p.1) ((p.1 - shift p.1).re : ℂ))
        (dist (p.2 - shift p.2) ((p.2 - shift p.2).re : ℂ)) ≤ a
      rw [hDist, hDist, hIm, hIm]
      exact max_le hx hy
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hCenter hClose
  have hTube (p : ℂ × ℂ) (hx : |p.1.im| ≤ a) (hy : |p.2.im| ≤ a) :
      ‖V p‖ ≤ M := by
    have hMem := hReduced p hx hy
    have hBound : ‖V (p - (shift p.1, shift p.2))‖ ≤ M₀ :=
      hM₀ (mem_image_of_mem (fun q => ‖V q‖) hMem)
    have hEq := congrFun (hTranslate (off p.1) (off p.2)) p
    change V (p - (shift p.1, shift p.2)) = V p at hEq
    rw [hEq] at hBound
    exact hBound.trans (le_max_right _ _)
  have hAnalytic (i : ι) (p : ℂ × ℂ) (hx : |p.1.im| ≤ a) (hy : |p.2.im| ≤ a) :
      DifferentiableAt ℂ (fun q => V q i) p := by
    let C : ℂ × ℂ := (shift p.1, shift p.2)
    have hp : p - C ∈ s := hKs (hReduced p hx hy)
    have hDiff := ((hHol i) (p - C) hp).differentiableAt (hs.mem_nhds hp)
    have hComp := hDiff.comp p (differentiableAt_id.sub_const C)
    have hEq : (fun q : ℂ × ℂ => V (q - C) i) = fun q => V q i := by
      funext q
      exact congrFun (congrFun (hTranslate (off p.1) (off p.2)) q) i
    change DifferentiableAt ℂ (fun q => V (q - C) i) p at hComp
    rwa [hEq] at hComp
  refine ⟨a, M, ha, hM, fun i m n => ?_⟩
  apply wannier_two_dimensional_strip_decay (fun z w => V (z, w) i) ha hM _ _ _ _ _ _ _ m n
  · change Continuous (fun p : ℝ × ℝ => V (embed p) i)
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : embed p ∈ s := hReal p.1 p.2
    exact (((hHol i) _ hp).differentiableAt (hs.mem_nhds hp)).continuousAt.comp
      hEmbed.continuousAt
  · intro y z
    exact congrFun (hPerX y z) i
  · intro x w
    exact congrFun (hPerY x w) i
  · intro y z hz
    have hd := hAnalytic i (z, y) hz (by simpa using ha.le)
    have hPath : DifferentiableAt ℂ (fun t : ℂ => (t, (y : ℂ))) z := by fun_prop
    exact (hd.comp z hPath).differentiableWithinAt
  · intro x w hw
    have hd := hAnalytic i (x, w) (by simpa using ha.le) hw
    have hPath : DifferentiableAt ℂ (fun t : ℂ => ((x : ℂ), t)) w := by fun_prop
    exact (hd.comp w hPath).differentiableWithinAt
  · intro x y t ht
    have h := hTube ((x : ℂ) + (t : ℂ) * I, (y : ℂ))
      (by simpa [Complex.mul_im, ht]) (by simpa using ha.le)
    exact (norm_le_pi_norm _ i).trans h
  · intro x y t ht
    have h := hTube ((x : ℂ), (y : ℂ) + (t : ℂ) * I)
      (by simpa using ha.le) (by simpa [Complex.mul_im, ht])
    exact (norm_le_pi_norm _ i).trans h

/-- A rank-two analytic periodic projector with continuous independent seeds has an
orthonormal real frame with exponentially localized Wannier coefficients. -/
theorem wannier_projected_rank_two_localization {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ)
    (U : ι → Fin 2 → C(UnitAddTorus (Fin 2), ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun i => x i) * P (fun i => x i) = P (fun i => x i))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun i => x i)).rank = 2)
    (hFix : ∀ x : Fin 2 → ℝ,
      P (fun i => x i) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)))
    (hLower : ∀ (x : Fin 2 → ℝ) (w : Fin 2 → ℂ),
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun i => x i) *ᵥ v‖ ≤ B * ‖v‖)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (Fin 2 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 2 → ℝ, (fun i => (x i : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ (V : (Fin 2 → ℂ) → Matrix ι (Fin 2) ℂ) (a M : ℝ), 0 < a ∧ 0 ≤ M ∧
      (∀ x : Fin 2 → ℝ, (V (fun i => x i))ᴴ * V (fun i => x i) = 1 ∧
        (V (fun i => x i)).mulVecLin.range = (P (fun i => x i)).mulVecLin.range) ∧
      ∀ (i : ι) (j : Fin 2) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i j) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  obtain ⟨t, V, ht, _, hVreal, hVper, hVhol, hVorth⟩ :=
    wannier_projected_orthonormal_rank_two P U hA hB hIdem hRank hFix hLower hUpper
      hPer s hs hReal hHol
  let pack (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]
  let W (p : ℂ × ℂ) (ij : ι × Fin 2) : ℂ := V (pack p) ij.1 ij.2
  have hPack : Differentiable ℂ pack := by
    intro p
    refine differentiableAt_pi.mpr fun j => ?_
    fin_cases j
    · exact differentiableAt_fst
    · exact differentiableAt_snd
  have hRealPack (x y : ℝ) : pack (x, y) ∈ t := by
    have heq : pack (x, y) = fun i => ((![x, y] : Fin 2 → ℝ) i : ℂ) := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact hVreal _
  have hShiftX (z w : ℂ) : pack (z + 2 * Real.pi, w) =
      Function.update (pack (z, w)) 0 (z + 2 * Real.pi) := by
    funext i
    fin_cases i <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hShiftY (z w : ℂ) : pack (z, w + 2 * Real.pi) =
      Function.update (pack (z, w)) 1 (w + 2 * Real.pi) := by
    funext i
    fin_cases i <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hPerX (w : ℂ) : Function.Periodic (fun z => W (z, w)) (2 * Real.pi : ℂ) := by
    intro z
    funext ij
    change V (pack (z + 2 * Real.pi, w)) ij.1 ij.2 = V (pack (z, w)) ij.1 ij.2
    rw [hShiftX]
    exact congrArg (fun M : Matrix ι (Fin 2) ℂ => M ij.1 ij.2) (hVper (pack (z, w)) 0)
  have hPerY (z : ℂ) : Function.Periodic (fun w => W (z, w)) (2 * Real.pi : ℂ) := by
    intro w
    funext ij
    change V (pack (z, w + 2 * Real.pi)) ij.1 ij.2 = V (pack (z, w)) ij.1 ij.2
    rw [hShiftY]
    exact congrArg (fun M : Matrix ι (Fin 2) ℂ => M ij.1 ij.2) (hVper (pack (z, w)) 1)
  obtain ⟨a, M, ha, hM, hDecay⟩ := wannier_joint_periodic_frame_decay W (pack ⁻¹' t)
    (ht.preimage hPack.continuous) hRealPack hPerX hPerY fun ij =>
      (hVhol ij.1 ij.2).comp hPack.differentiableOn (fun _ hz => hz)
  exact ⟨V, a, M, ha, hM, hVorth, fun i j => hDecay (i, j)⟩

end Coelestis.SolidElectronic
