import Coelestis.ParticlePhysics.AxialAnomalyTorusL2
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space

/-!
# The completion of the magnetic-torus spinors is `L²` of the fundamental cell (PP-10)

Theory: the smooth magnetic-torus spinors `TorusL2 K Lₓ L_y` (from `AxialAnomalyTorusL2`) form a
pre-Hilbert space for the cell inner product `⟪ψ, φ⟫ = ∫_{[0,Lₓ]×[0,L_y]} (ψ̄₊φ₊ + ψ̄₋φ₋)`. Its
completion is the Hilbert space `L²(T²)²` of square-integrable spinor fields: restriction to the
fundamental cell extends to an isometric isomorphism of the completion onto
`L²([0,Lₓ]×[0,L_y])²`.

Setting and assumptions.
* `Lₓ, L_y > 0` (as `Fact` instances, as in `AxialAnomalyTorusL2`).
* Flux quantization `K Lₓ L_y = 2πN` with `N ∈ ℤ`, needed for surjectivity only: without it
  there are no nonzero magnetic-torus functions at all.
* `CellL2 Lₓ L_y` is the `L²` direct sum of two copies of `L²(cell)` (Lebesgue measure).

Results.
* `cellEmbed`: restriction to the cell, a linear isometry `TorusL2 → CellL2`
  (`cellEmbed_coeFn` identifies its components).
* `cellEmbedCompletion`: its extension to the completion.
* `cellEmbedCompletion_surjective`: under flux quantization the extension is onto, so the
  completion of the smooth spinors is all of `L²(cell)²`.

Proof sketch for surjectivity. The range of an isometry from a complete space is closed, so it
suffices that the smooth spinors are dense. Given `F ∈ L²(cell)` and `ε > 0`:
1. approximate the zero extension of `F` in `L²(ℝ²)` by a smooth `g`
   (`MemLp.exist_eLpNorm_sub_le`);
2. multiply by a smooth cutoff `χ ∈ [0, 1]` built from `Real.smoothTransition`, equal to `1` on
   the inner box `[2δ, Lₓ−2δ]×[2δ, L_y−2δ]` and vanishing outside `(δ, Lₓ−δ)×(δ, L_y−δ)`; the
   error is at most `‖g − F‖ + ‖F·1_{outside the inner box}‖`, and the second term is small by
   absolute continuity of the integral (`MemLp.eLpNorm_indicator_le`), since the boundary layer
   has area at most `4δ(Lₓ+L_y)`;
3. periodize magnetically: `ψ(x, y) = ∑ᶠ (m, n), e^{iKmLₓy} h(x − mLₓ, y − nL_y)`. The family
   is locally finite, so `ψ` is smooth; `ψ(x+Lₓ, y) = e^{iKLₓy}ψ(x, y)` by reindexing `m`;
   `ψ(x, y+L_y) = ψ(x, y)` by reindexing `n` and `e^{iKmLₓL_y} = e^{2πimN} = 1`; on the closed cell
   only the `(0, 0)` term is nonzero, so `ψ = h` there.
Both spinor components are approximated in this way.

Not covered.
* The `L²` closure of the Dirac operator and its essential self-adjointness on this Hilbert
  space.
* Identification of `L²(cell)` with sections of the magnetic line bundle over the torus as an
  abstract Hilbert bundle; here the cell model is used directly.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `CellL2`,
`measurableSet_torusCell`, `isFiniteMeasure_restrict_torusCell`, `memLp_cell`, `cellLp`,
`cellLp_coeFn`, `cellLp_add`, `cellLp_smul`, `inner_cellLp`, `cellEmbedLin`, `cellEmbedLin_inner`,
`cellEmbed`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate Filter Topology
open scoped ContDiff

noncomputable section

/-! ## Restriction to the cell -/

section Embed

variable {K Lx Ly : ℝ}

theorem cellEmbed_coeFn (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] (ψ : TorusL2 K Lx Ly) :
    ((cellEmbed K Lx Ly ψ 0 : Lp ℂ 2 _) : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)]
        (fun p => (ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) ∧
      ((cellEmbed K Lx Ly ψ 1 : Lp ℂ 2 _) : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)]
        (fun p => (ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) :=
  ⟨cellLp_coeFn ψ.1, cellLp_coeFn ψ.2⟩

/-- Its extension to the completion. -/
def cellEmbedCompletion (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    UniformSpace.Completion (TorusL2 K Lx Ly) →ₗᵢ[ℂ] CellL2 Lx Ly :=
  (cellEmbed K Lx Ly).fromCompletion

end Embed

/-! ## Magnetic periodization of a function supported in the open cell -/

section Periodize

variable {K Lx Ly : ℝ}

/-- The `(m, n)` lattice translate of `h`, with the magnetic phase `e^{iKmLₓy}`. -/
private def magTerm (K Lx Ly : ℝ) (h : ℝ × ℝ → ℂ) (i : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  cexp (↑(K * i.1 * Lx * p.2) * I) * h (p.1 - i.1 * Lx, p.2 - i.2 * Ly)

/-- The magnetic periodization `∑ᶠ (m, n), e^{iKmLₓy} h(x − mLₓ, y − nL_y)`. -/
private def magPer (K Lx Ly : ℝ) (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ᶠ i, magTerm K Lx Ly h i p

private lemma magTerm_ne_zero {h : ℝ × ℝ → ℂ}
    (hsupp : ∀ p, h p ≠ 0 → p ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly) {i : ℤ × ℤ} {p : ℝ × ℝ}
    (hne : magTerm K Lx Ly h i p ≠ 0) :
    0 < p.1 - i.1 * Lx ∧ p.1 - i.1 * Lx < Lx ∧ 0 < p.2 - i.2 * Ly ∧ p.2 - i.2 * Ly < Ly := by
  have hm := hsupp _ (right_ne_zero_of_mul hne)
  exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩

private lemma finite_int_window (L a : ℝ) (hL : 0 < L) :
    {m : ℤ | a - 1 - L < m * L ∧ m * L < a + 1}.Finite := by
  refine (Set.finite_Icc ⌊(a - 1 - L) / L⌋ ⌈(a + 1) / L⌉).subset ?_
  rintro m ⟨h1, h2⟩
  have e1 : (a - 1 - L) / L < m := by rw [div_lt_iff₀ hL]; exact h1
  have e2 : (m : ℝ) < (a + 1) / L := by rw [lt_div_iff₀ hL]; exact h2
  exact ⟨Int.floor_le_iff.2 (by linarith), (Int.lt_ceil.2 e2).le⟩

private lemma magTerm_locallyFinite (hLx : 0 < Lx) (hLy : 0 < Ly) {h : ℝ × ℝ → ℂ}
    (hsupp : ∀ p, h p ≠ 0 → p ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly) :
    LocallyFinite fun i => Function.support (magTerm K Lx Ly h i) := by
  intro p
  refine ⟨Ioo (p.1 - 1) (p.1 + 1) ×ˢ Ioo (p.2 - 1) (p.2 + 1),
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  refine ((finite_int_window Lx p.1 hLx).prod (finite_int_window Ly p.2 hLy)).subset ?_
  rintro i ⟨q, hq, hq1, hq2⟩
  obtain ⟨a1, a2, a3, a4⟩ := magTerm_ne_zero hsupp hq
  exact ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩

private lemma contDiff_magTerm {h : ℝ × ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (i : ℤ × ℤ) :
    ContDiff ℝ ∞ (magTerm K Lx Ly h i) := by
  unfold magTerm
  have e : ContDiff ℝ ∞ fun p : ℝ × ℝ => cexp (↑(K * i.1 * Lx * p.2) * I) :=
    Complex.contDiff_exp.comp
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)
  have s : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - i.1 * Lx, p.2 - i.2 * Ly) :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  exact e.mul (hh.comp s)

private lemma contDiff_magPer (hLx : 0 < Lx) (hLy : 0 < Ly) {h : ℝ × ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hsupp : ∀ p, h p ≠ 0 → p ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly) :
    ContDiff ℝ ∞ (magPer K Lx Ly h) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨s, hs⟩ := finsum_eventually_eq_sum (magTerm_locallyFinite (K := K) hLx hLy hsupp) p
  exact (ContDiffAt.sum fun i _ => (contDiff_magTerm hh i).contDiffAt).congr_of_eventuallyEq hs

private lemma magPer_shift_x (h : ℝ × ℝ → ℂ) (x y : ℝ) :
    magPer K Lx Ly h (x + Lx, y) = cexp (↑(K * Lx * y) * I) * magPer K Lx Ly h (x, y) := by
  unfold magPer
  rw [mul_finsum, ← finsum_comp_equiv (Equiv.addRight ((1, 0) : ℤ × ℤ))]
  congr 1
  funext j
  simp only [magTerm, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add,
    Int.cast_one]
  rw [← mul_assoc, ← Complex.exp_add,
    show x + Lx - ((j.1 : ℝ) + 1) * Lx = x - j.1 * Lx by ring]
  congr 2
  push_cast
  ring

private lemma magPer_shift_y (N : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (h : ℝ × ℝ → ℂ) (x y : ℝ) :
    magPer K Lx Ly h (x, y + Ly) = magPer K Lx Ly h (x, y) := by
  unfold magPer
  rw [← finsum_comp_equiv (Equiv.addRight ((0, 1) : ℤ × ℤ))]
  congr 1
  funext j
  simp only [magTerm, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add,
    Int.cast_one]
  rw [show y + Ly - ((j.2 : ℝ) + 1) * Ly = y - j.2 * Ly by ring]
  congr 1
  have hF : ((K * Lx * Ly : ℝ) : ℂ) = ((2 * Real.pi * N : ℝ) : ℂ) := by rw [hFlux]
  push_cast at hF
  have e : (↑(K * j.1 * Lx * (y + Ly)) * I : ℂ) =
      ↑(K * j.1 * Lx * y) * I + ((j.1 * N : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    linear_combination ((j.1 : ℂ) * I) * hF
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma int_eq_zero_of_window {m : ℤ} {L t : ℝ} (hL : 0 < L) (ht0 : 0 ≤ t) (htL : t ≤ L)
    (h1 : 0 < t - m * L) (h2 : t - m * L < L) : m = 0 := by
  have a : (m : ℝ) < 1 := by
    by_contra hc
    replace hc := not_lt.1 hc
    nlinarith
  have b : (-1 : ℝ) < m := by
    by_contra hc
    replace hc := not_lt.1 hc
    nlinarith
  have a' : m < 1 := by exact_mod_cast a
  have b' : -1 < m := by exact_mod_cast b
  omega

private lemma magPer_eq_on_cell (hLx : 0 < Lx) (hLy : 0 < Ly) {h : ℝ × ℝ → ℂ}
    (hsupp : ∀ p, h p ≠ 0 → p ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly) {p : ℝ × ℝ}
    (hp : p ∈ torusCell Lx Ly) : magPer K Lx Ly h p = h p := by
  unfold magPer
  rw [finsum_eq_single _ (0, 0)]
  · simp [magTerm]
  · intro i hi
    by_contra hne
    obtain ⟨a1, a2, a3, a4⟩ := magTerm_ne_zero hsupp hne
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hp
    exact hi (Prod.ext (int_eq_zero_of_window hLx b1 b2 a1 a2)
      (int_eq_zero_of_window hLy b3 b4 a3 a4))

end Periodize

/-! ## A smooth cutoff on the cell -/

section Cutoff

/-- A one-dimensional plateau: `0` outside `(δ, L − δ)`, `1` on `[2δ, L − 2δ]`. -/
private def plateau (δ L t : ℝ) : ℝ :=
  Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((L - δ - t) / δ)

private lemma contDiff_plateau (δ L : ℝ) : ContDiff ℝ ∞ (plateau δ L) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const δ))

private lemma plateau_nonneg (δ L t : ℝ) : 0 ≤ plateau δ L t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma plateau_le_one (δ L t : ℝ) : plateau δ L t ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

private lemma plateau_eq_zero_left {δ L t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : plateau δ L t = 0 := by
  rw [plateau, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma plateau_eq_zero_right {δ L t : ℝ} (hδ : 0 < δ) (ht : L - δ ≤ t) :
    plateau δ L t = 0 := by
  rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (L - δ - t) / δ), mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma plateau_eq_one {δ L t : ℝ} (hδ : 0 < δ) (h1 : 2 * δ ≤ t) (h2 : t ≤ L - 2 * δ) :
    plateau δ L t = 1 := by
  rw [plateau, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ hδ]; linarith
  · rw [le_div_iff₀ hδ]; linarith

end Cutoff

/-! ## Density of the smooth magnetic-torus functions in `L²(cell)` -/

section Dense

variable {K Lx Ly : ℝ}

/-- Every `L²` class on the cell is approximated by restrictions of smooth magnetic-torus
functions, under flux quantization. -/
theorem exists_torusSmooth_near (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℤ)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (F : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly))) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : torusSmooth K Lx Ly, dist (cellLp f) F < ε := by
  have hms : MeasurableSet (torusCell Lx Ly) := measurableSet_torusCell
  have hF : MemLp (F : ℝ × ℝ → ℂ) 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
    Lp.memLp F
  -- Step 1: a smooth approximation of the zero extension.
  have hF' : MemLp ((torusCell Lx Ly).indicator (F : ℝ × ℝ → ℂ)) 2 volume :=
    (memLp_indicator_iff_restrict hms.nullMeasurableSet).2 hF
  obtain ⟨g, -, hg, hgF⟩ :=
    hF'.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (ε := ε / 4) (by positivity)
  have hgF' : eLpNorm ((F : ℝ × ℝ → ℂ) - g) 2
      ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) ≤ ENNReal.ofReal (ε / 4) := by
    calc eLpNorm ((F : ℝ × ℝ → ℂ) - g) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly))
        = eLpNorm ((torusCell Lx Ly).indicator (F : ℝ × ℝ → ℂ) - g) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [indicator_ae_eq_restrict (μ := volume) (f := (F : ℝ × ℝ → ℂ))
            hms.nullMeasurableSet] with p hp
          simp only [Pi.sub_apply, hp]
      _ ≤ eLpNorm ((torusCell Lx Ly).indicator (F : ℝ × ℝ → ℂ) - g) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ _ := hgF
  -- Step 2: the boundary layer carries little of `F`.
  obtain ⟨η, hη, hηF⟩ :=
    hF.eLpNorm_indicator_le (by norm_num) (by norm_num) (ε := ENNReal.ofReal (ε / 4))
      (by simp; positivity)
  obtain ⟨r, -, hr, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr
  set δ : ℝ := min (min (Lx / 8) (Ly / 8)) (r / (8 * (Lx + Ly))) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδx : δ ≤ Lx / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδy : δ ≤ Ly / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ * (8 * (Lx + Ly)) ≤ r := by
    have := min_le_right (min (Lx / 8) (Ly / 8)) (r / (8 * (Lx + Ly)))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this
    exact this
  set B : Set (ℝ × ℝ) := Icc (2 * δ) (Lx - 2 * δ) ×ˢ Icc (2 * δ) (Ly - 2 * δ) with hBdef
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hBsub : B ⊆ torusCell Lx Ly := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hμB : ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) Bᶜ ≤ ENNReal.ofReal r := by
    rw [measure_compl hBm (measure_ne_top _ _), Measure.restrict_apply_univ,
      Measure.restrict_apply hBm, inter_eq_left.2 hBsub, hBdef, torusCell,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_sub _ (by nlinarith)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hind : eLpNorm (Bᶜ.indicator (F : ℝ × ℝ → ℂ)) 2
      ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) ≤ ENNReal.ofReal (ε / 4) :=
    hηF _ hBm.compl.nullMeasurableSet (hμB.trans hrη.le)
  -- Step 3: cut off and periodize.
  set u : ℝ × ℝ → ℂ := fun p => ((plateau δ Lx p.1 * plateau δ Ly p.2 : ℝ) : ℂ) * g p with hudef
  have hu : ContDiff ℝ ∞ u :=
    (ofRealCLM.contDiff.comp (((contDiff_plateau δ Lx).comp contDiff_fst).mul
      ((contDiff_plateau δ Ly).comp contDiff_snd))).mul hg
  have hsupp : ∀ p, u p ≠ 0 → p ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly := by
    intro p hp
    have h1 : plateau δ Lx p.1 * plateau δ Ly p.2 ≠ 0 := by
      intro h0
      apply hp
      simp only [hudef, h0, Complex.ofReal_zero, zero_mul]
    have hx := left_ne_zero_of_mul h1
    have hy := right_ne_zero_of_mul h1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra hc; replace hc := not_lt.1 hc; exact hx (plateau_eq_zero_left hδ (by linarith))
    · by_contra hc; replace hc := not_lt.1 hc; exact hx (plateau_eq_zero_right hδ (by linarith))
    · by_contra hc; replace hc := not_lt.1 hc; exact hy (plateau_eq_zero_left hδ (by linarith))
    · by_contra hc; replace hc := not_lt.1 hc; exact hy (plateau_eq_zero_right hδ (by linarith))
  let f : torusSmooth K Lx Ly :=
    ⟨fun x y => magPer K Lx Ly u (x, y), contDiff_magPer hLx hLy hu hsupp,
      fun x y => magPer_shift_y N hFlux u x y, fun x y => magPer_shift_x u x y⟩
  refine ⟨f, ?_⟩
  rw [← edist_lt_ofReal, Lp.edist_def]
  have hae : (⇑(cellLp f) - ⇑F) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)]
      (u - ⇑F) := by
    filter_upwards [cellLp_coeFn f, ae_restrict_mem hms] with p hp hpc
    simp only [Pi.sub_apply, hp]
    exact congrArg (· - F p) (magPer_eq_on_cell hLx hLy hsupp hpc)
  rw [eLpNorm_congr_ae hae]
  have hgm : AEStronglyMeasurable (g - ⇑F)
      ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
    hg.continuous.aestronglyMeasurable.sub (Lp.aestronglyMeasurable F)
  have him : AEStronglyMeasurable (Bᶜ.indicator ⇑F)
      ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
    (Lp.aestronglyMeasurable F).indicator hBm.compl
  have hpt : ∀ p, ‖(u - ⇑F) p‖ ≤ ‖(g - ⇑F) p‖ + ‖Bᶜ.indicator (⇑F) p‖ := by
    intro p
    have hχ0 : 0 ≤ plateau δ Lx p.1 * plateau δ Ly p.2 :=
      mul_nonneg (plateau_nonneg _ _ _) (plateau_nonneg _ _ _)
    have hχ1 : plateau δ Lx p.1 * plateau δ Ly p.2 ≤ 1 :=
      (mul_le_of_le_one_left (plateau_nonneg _ _ _) (plateau_le_one _ _ _)).trans
        (plateau_le_one _ _ _)
    have e : (u - ⇑F) p = ((plateau δ Lx p.1 * plateau δ Ly p.2 : ℝ) : ℂ) * (g p - F p) +
        (((plateau δ Lx p.1 * plateau δ Ly p.2 - 1 : ℝ)) : ℂ) * F p := by
      simp only [Pi.sub_apply, hudef]
      push_cast
      ring
    rw [e, Pi.sub_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hχ1
    · by_cases hpB : p ∈ B
      · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hpB
        rw [plateau_eq_one hδ h1 h2, plateau_eq_one hδ h3 h4]
        simp
      · rw [indicator_of_mem (mem_compl hpB), norm_mul, Complex.norm_real]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
  calc eLpNorm (u - ⇑F) 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly))
      ≤ eLpNorm ((fun p => ‖(g - ⇑F) p‖) + fun p => ‖Bᶜ.indicator (⇑F) p‖) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
        eLpNorm_mono_real (hu.continuous.aestronglyMeasurable.sub (Lp.aestronglyMeasurable F))
          hpt
    _ ≤ eLpNorm (fun p => ‖(g - ⇑F) p‖) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) +
        eLpNorm (fun p => ‖Bᶜ.indicator (⇑F) p‖) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
        eLpNorm_add_le (by norm_num)
    _ = eLpNorm ((F : ℝ × ℝ → ℂ) - g) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) +
        eLpNorm (Bᶜ.indicator (F : ℝ × ℝ → ℂ)) 2
          ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) := by
        rw [eLpNorm_norm _ hgm, eLpNorm_norm _ him, eLpNorm_sub_comm]
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := add_le_add hgF' hind
    _ < ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

/-- Under flux quantization the restrictions of smooth spinors are dense in `L²(cell)²`. -/
theorem cellEmbed_denseRange {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] (N : ℤ)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : DenseRange (cellEmbed K Lx Ly) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨f0, hf0⟩ := exists_torusSmooth_near (K := K) Fact.out Fact.out N hFlux (x 0)
    (half_pos hr)
  obtain ⟨f1, hf1⟩ := exists_torusSmooth_near (K := K) Fact.out Fact.out N hFlux (x 1)
    (half_pos hr)
  refine ⟨((f0, f1) : TorusSpinor K Lx Ly), ?_⟩
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  change √(dist (x 0) (cellLp f0) ^ 2 + dist (x 1) (cellLp f1) ^ 2) < r
  rw [dist_comm (x 0), dist_comm (x 1), Real.sqrt_lt' hr]
  nlinarith [dist_nonneg (x := cellLp f0) (y := x 0), dist_nonneg (x := cellLp f1) (y := x 1)]

/-- **The completion is all of `L²` of the cell.** Under flux quantization the smooth
magnetic-torus spinors are dense in `L²(cell)²`, so the isometric extension is onto. -/
theorem cellEmbedCompletion_surjective {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (N : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Function.Surjective (cellEmbedCompletion K Lx Ly) := by
  have hcl : IsClosed (range (cellEmbedCompletion K Lx Ly)) :=
    (cellEmbedCompletion K Lx Ly).isometry.isClosedEmbedding.isClosed_range
  have hsub : range (cellEmbed K Lx Ly) ⊆ range (cellEmbedCompletion K Lx Ly) := by
    rintro _ ⟨ψ, rfl⟩
    exact ⟨ψ, LinearIsometry.fromCompletion_apply_coe _ ψ⟩
  intro z
  exact hcl.closure_subset_iff.2 hsub (cellEmbed_denseRange N hFlux z)

end Dense

end

end Coelestis.ParticlePhysics
