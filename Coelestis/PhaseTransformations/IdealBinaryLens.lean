import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
# PT-19 · Ideal binary lens phase diagram: solidus and liquidus (proof)

**Theory.** Two components A and B that are completely miscible in both the solid and the liquid
form an ideal binary "lens" (isomorphous) phase diagram. Between the two melting points the
solid and the liquid coexist with compositions on the solidus and the liquidus; the solid is
richer in the higher-melting component.

**Setting and assumptions** (each an explicit hypothesis below). Pure A melts at `T_A`, pure B at
`T_B`, with `0 < T_B < T_A`; gas constant `R > 0`; temperature `T > 0`; molar enthalpies of
fusion `ΔH_A, ΔH_B > 0`, independent of temperature (`ΔC_p = 0`).
* Fusion Gibbs energies (liquid minus solid of the pure component):
  `G_i^l − G_i^s = ΔG_i(T) = ΔH_i (1 − T/T_i)` (`fusionGibbs`), as hypotheses `hGA`, `hGB`.
* Both phases are ideal solutions: with `x` the mole fraction of A in a phase,
  `μ_A = G_A + RT ln x` and `μ_B = G_B + RT ln (1 − x)` (`idealChemPot`). These are the binary
  case of the ideal-mixture chemical potentials `μ_i = μ_i⁰ + RT ln x_i` of TH-33; they are
  restated here for two scalar compositions rather than imported, since TH-33's definitions are
  over amount vectors of a single phase.
* Two-phase equilibrium is equality of `μ_A` and of `μ_B` between solid and liquid
  (`IsLensEquilibrium`), for compositions `x_s, x_l ∈ (0, 1)` (mole fraction of A in solid and
  liquid).

With the partition ratios `k_i = exp(−ΔG_i/(RT))` (`partitionRatio`) the equilibrium conditions
are `x_l = k_A x_s` and `1 − x_l = k_B (1 − x_s)` (`LensRelations`).

**Results.**
* (k level) If `k_A < 1 < k_B`, the relations hold iff `x_s = (k_B − 1)/(k_B − k_A)` and
  `x_l = k_A x_s`; this point lies in `(0, 1)²` (for `k_A > 0`) with `x_l < x_s`. If
  `1 ≤ k_A` and `1 < k_B`, or `k_A < 1` and `k_B ≤ 1`, no point of `(0, 1)²` satisfies them.
* `k_A < 1 < k_B` iff `T_B < T < T_A`.
* (i) For `T_B < T < T_A` there is exactly one equilibrium pair `(x_s, x_l) ∈ (0, 1)²`, namely
  the solidus and liquidus compositions above, and `x_l < x_s`.
* (ii) For `T ≥ T_A` or `T ≤ T_B` there is none.
* (iii) `x_s, x_l → 1` as `T → T_A⁻` and `x_s, x_l → 0` as `T → T_B⁺`.

The relative amounts of the two phases at an overall composition between `x_l` and `x_s` follow
from the lever rule (TH-09), which is not restated here.

**Proof sketch.** `RT ln(x_l/x_s) = −ΔG_A` is `x_l = k_A x_s`, and likewise for B. Eliminating
`x_l` gives `x_s (k_B − k_A) = k_B − 1`. Writing `−ΔG_i/(RT) = ΔH_i (T − T_i)/(T_i R T)` shows
`k_i < 1 ⇔ T < T_i` and `k_i > 1 ⇔ T > T_i`. The two relations give
`(k_A − 1) x_s = (1 − k_B)(1 − x_s)`, whose sides have opposite strict/weak signs outside the
lens. The limits follow from continuity of `k_i` in `T` with `k_A(T_A) = 1`, `k_B(T_B) = 1`.

**Not covered.** Temperature-dependent `ΔH` or `ΔC_p ≠ 0`; non-ideal (regular) solid or liquid
(PT-09 treats the regular solution only for one phase); the ideal eutectic with immiscible
solids; stability of the two-phase state against the single phases (common tangent, PT-02);
pressure dependence.

Catalogue id: PT-?? (proposed extension of PT-09; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- Molar Gibbs energy of fusion `ΔG(T) = ΔH (1 − T/T_m)` (liquid minus solid) of a pure
component with temperature-independent enthalpy of fusion `ΔH` and melting point `T_m`. -/
noncomputable def fusionGibbs (ΔH Tm T : ℝ) : ℝ := ΔH * (1 - T / Tm)

/-- Partition ratio `k = exp(−ΔG(T)/(RT))` of a component between liquid and solid. -/
noncomputable def partitionRatio (ΔH Tm R T : ℝ) : ℝ := Real.exp (-fusionGibbs ΔH Tm T / (R * T))

/-- Ideal-solution chemical potential `G + RT ln x` of a component of pure molar Gibbs energy `G`
at mole fraction `x`. -/
noncomputable def idealChemPot (G RT x : ℝ) : ℝ := G + RT * Real.log x

/-- Solid–liquid equilibrium of an ideal binary A–B system: equal `μ_A` and equal `μ_B` in the
solid (A mole fraction `xs`) and the liquid (A mole fraction `xl`). `GAs, GAl, GBs, GBl` are the
pure-component molar Gibbs energies of solid and liquid A and B, `RT` the thermal energy. -/
def IsLensEquilibrium (GAs GAl GBs GBl RT xs xl : ℝ) : Prop :=
  idealChemPot GAs RT xs = idealChemPot GAl RT xl ∧
    idealChemPot GBs RT (1 - xs) = idealChemPot GBl RT (1 - xl)

/-- The equilibrium relations `x_l = k_A x_s`, `1 − x_l = k_B (1 − x_s)`. -/
def LensRelations (kA kB xs xl : ℝ) : Prop :=
  xl = kA * xs ∧ 1 - xl = kB * (1 - xs)

/-- Solidus composition `(k_B − 1)/(k_B − k_A)` at the level of the partition ratios. -/
noncomputable def lensSolidus (kA kB : ℝ) : ℝ := (kB - 1) / (kB - kA)

/-- Solidus composition `x_s(T)` (mole fraction of A in the solid). -/
noncomputable def solidusComposition (ΔHA TA ΔHB TB R T : ℝ) : ℝ :=
  lensSolidus (partitionRatio ΔHA TA R T) (partitionRatio ΔHB TB R T)

/-- Liquidus composition `x_l(T) = k_A(T) x_s(T)` (mole fraction of A in the liquid). -/
noncomputable def liquidusComposition (ΔHA TA ΔHB TB R T : ℝ) : ℝ :=
  partitionRatio ΔHA TA R T * solidusComposition ΔHA TA ΔHB TB R T

/-! ### Ideal chemical potentials and the partition ratio -/

/-- Equality of ideal chemical potentials of one component in two phases is the partition law
`y = exp(−(G_l − G_s)/RT) x`. -/
theorem idealChemPot_eq_iff {Gs Gl RT x y : ℝ} (hRT : 0 < RT) (hx : 0 < x) (hy : 0 < y) :
    idealChemPot Gs RT x = idealChemPot Gl RT y ↔ y = Real.exp (-(Gl - Gs) / RT) * x := by
  unfold idealChemPot
  constructor
  · intro h
    have hmul : RT * Real.log y = RT * (-(Gl - Gs) / RT + Real.log x) := by
      rw [mul_add, mul_div_cancel₀ _ hRT.ne']
      linarith
    have hlog : Real.log y = -(Gl - Gs) / RT + Real.log x := mul_left_cancel₀ hRT.ne' hmul
    calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
      _ = Real.exp (-(Gl - Gs) / RT) * x := by rw [hlog, Real.exp_add, Real.exp_log hx]
  · intro h
    rw [h, Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp, mul_add,
      mul_div_cancel₀ _ hRT.ne']
    ring

/-- For compositions in `(0, 1)`, the equilibrium is exactly the pair of partition laws. -/
theorem isLensEquilibrium_iff_lensRelations {GAs GAl GBs GBl RT xs xl : ℝ} (hRT : 0 < RT)
    (hxs : xs ∈ Ioo (0 : ℝ) 1) (hxl : xl ∈ Ioo (0 : ℝ) 1) :
    IsLensEquilibrium GAs GAl GBs GBl RT xs xl ↔
      LensRelations (Real.exp (-(GAl - GAs) / RT)) (Real.exp (-(GBl - GBs) / RT)) xs xl := by
  unfold IsLensEquilibrium LensRelations
  rw [idealChemPot_eq_iff hRT hxs.1 hxl.1,
    idealChemPot_eq_iff hRT (sub_pos.2 hxs.2) (sub_pos.2 hxl.2)]

/-- Under the fusion hypotheses, the equilibrium is `LensRelations k_A k_B`. -/
theorem isLensEquilibrium_iff_partitionRatio {R T TA TB ΔHA ΔHB GAs GAl GBs GBl xs xl : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hGA : GAl - GAs = fusionGibbs ΔHA TA T) (hGB : GBl - GBs = fusionGibbs ΔHB TB T)
    (hxs : xs ∈ Ioo (0 : ℝ) 1) (hxl : xl ∈ Ioo (0 : ℝ) 1) :
    IsLensEquilibrium GAs GAl GBs GBl (R * T) xs xl ↔
      LensRelations (partitionRatio ΔHA TA R T) (partitionRatio ΔHB TB R T) xs xl := by
  simp only [partitionRatio]
  rw [isLensEquilibrium_iff_lensRelations (mul_pos hR hT) hxs hxl, hGA, hGB]

private theorem partitionRatio_eq_exp {ΔH Tm R T : ℝ} (hTm : Tm ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) :
    partitionRatio ΔH Tm R T = Real.exp (ΔH / (Tm * R * T) * (T - Tm)) := by
  unfold partitionRatio fusionGibbs
  congr 1
  field_simp <;> ring

/-- `k < 1` exactly below the melting point. -/
theorem partitionRatio_lt_one_iff {ΔH Tm R T : ℝ} (hH : 0 < ΔH) (hTm : 0 < Tm) (hR : 0 < R)
    (hT : 0 < T) : partitionRatio ΔH Tm R T < 1 ↔ T < Tm := by
  have hc : 0 < ΔH / (Tm * R * T) := div_pos hH (mul_pos (mul_pos hTm hR) hT)
  rw [partitionRatio_eq_exp hTm.ne' hR.ne' hT.ne', ← Real.exp_zero, Real.exp_lt_exp]
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    exact absurd h (not_lt.2 (mul_nonneg hc.le (sub_nonneg.2 hle)))
  · intro h
    exact mul_neg_of_pos_of_neg hc (sub_neg.2 h)

/-- `k > 1` exactly above the melting point. -/
theorem one_lt_partitionRatio_iff {ΔH Tm R T : ℝ} (hH : 0 < ΔH) (hTm : 0 < Tm) (hR : 0 < R)
    (hT : 0 < T) : 1 < partitionRatio ΔH Tm R T ↔ Tm < T := by
  have hc : 0 < ΔH / (Tm * R * T) := div_pos hH (mul_pos (mul_pos hTm hR) hT)
  rw [partitionRatio_eq_exp hTm.ne' hR.ne' hT.ne', ← Real.exp_zero, Real.exp_lt_exp]
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.2 hle)))
  · intro h
    exact mul_pos hc (sub_pos.2 h)

/-- At the melting point the partition ratio is `1`. -/
theorem partitionRatio_self (ΔH R : ℝ) {Tm : ℝ} (hTm : Tm ≠ 0) :
    partitionRatio ΔH Tm R Tm = 1 := by
  unfold partitionRatio fusionGibbs
  rw [div_self hTm, sub_self, mul_zero, neg_zero, zero_div, Real.exp_zero]

/-- The lens window at the level of the partition ratios: `k_A < 1 < k_B ⇔ T_B < T < T_A`. -/
theorem partitionRatio_lens_iff {R T TA TB ΔHA ΔHB : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hTA : 0 < TA) (hTB : 0 < TB) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB) :
    (partitionRatio ΔHA TA R T < 1 ∧ 1 < partitionRatio ΔHB TB R T) ↔ (TB < T ∧ T < TA) := by
  rw [partitionRatio_lt_one_iff hHA hTA hR hT, one_lt_partitionRatio_iff hHB hTB hR hT]
  exact And.comm

/-! ### The lens at the level of the partition ratios -/

/-- If `k_A < 1 < k_B`, the relations hold iff `x_s = (k_B − 1)/(k_B − k_A)` and `x_l = k_A x_s`. -/
theorem lensRelations_iff {kA kB xs xl : ℝ} (hA : kA < 1) (hB : 1 < kB) :
    LensRelations kA kB xs xl ↔ xs = lensSolidus kA kB ∧ xl = kA * lensSolidus kA kB := by
  have hne : kB - kA ≠ 0 := by linarith
  unfold LensRelations
  constructor
  · rintro ⟨h1, h2⟩
    have hs : xs = lensSolidus kA kB := by
      rw [lensSolidus, eq_div_iff hne]
      linear_combination h2 + h1
    exact ⟨hs, by rw [h1, hs]⟩
  · rintro ⟨h1, h2⟩
    have hs : lensSolidus kA kB * (kB - kA) = kB - 1 := div_mul_cancel₀ _ hne
    refine ⟨by rw [h2, h1], ?_⟩
    rw [h1, h2]
    linear_combination hs

/-- The solidus composition lies in `(0, 1)` when `k_A < 1 < k_B`. -/
theorem lensSolidus_mem {kA kB : ℝ} (hA : kA < 1) (hB : 1 < kB) :
    lensSolidus kA kB ∈ Ioo (0 : ℝ) 1 := by
  have hden : 0 < kB - kA := by linarith
  refine ⟨div_pos (sub_pos.2 hB) hden, ?_⟩
  rw [lensSolidus, div_lt_one hden]
  linarith

/-- The liquidus composition `k_A x_s` lies in `(0, 1)` when `0 < k_A < 1 < k_B`. -/
theorem lensLiquidus_mem {kA kB : ℝ} (hA0 : 0 < kA) (hA : kA < 1) (hB : 1 < kB) :
    kA * lensSolidus kA kB ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := lensSolidus_mem hA hB
  refine ⟨mul_pos hA0 hs0, ?_⟩
  nlinarith [mul_pos hs0 (sub_pos.2 hA)]

/-- The liquid is poorer in A than the solid: `k_A x_s < x_s`. -/
theorem lensLiquidus_lt_lensSolidus {kA kB : ℝ} (hA : kA < 1) (hB : 1 < kB) :
    kA * lensSolidus kA kB < lensSolidus kA kB := by
  have hs0 := (lensSolidus_mem hA hB).1
  nlinarith [mul_pos hs0 (sub_pos.2 hA)]

/-- Outside the window `k_A < 1 < k_B` (in the two cases realized by temperatures outside
`(T_B, T_A)`), no point of `(0, 1)²` satisfies the relations. -/
theorem lensRelations_no_solution {kA kB xs xl : ℝ}
    (hk : (1 ≤ kA ∧ 1 < kB) ∨ (kA < 1 ∧ kB ≤ 1)) (hxs : xs ∈ Ioo (0 : ℝ) 1) :
    ¬ LensRelations kA kB xs xl := by
  rintro ⟨h1, h2⟩
  have key : (kA - 1) * xs = (1 - kB) * (1 - xs) := by linear_combination -h1 - h2
  have hxs0 : 0 < xs := hxs.1
  have hxs1 : 0 < 1 - xs := sub_pos.2 hxs.2
  rcases hk with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hl : 0 ≤ (kA - 1) * xs := mul_nonneg (sub_nonneg.2 hA) hxs0.le
    have hr : (1 - kB) * (1 - xs) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hB) hxs1
    linarith
  · have hl : (kA - 1) * xs < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hA) hxs0
    have hr : 0 ≤ (1 - kB) * (1 - xs) := mul_nonneg (sub_nonneg.2 hB) hxs1.le
    linarith

/-! ### Headline statements in temperature -/

/-- (i, explicit) For `T_B < T < T_A`, any equilibrium pair in `(0, 1)²` is the solidus–liquidus
pair, and the solid is richer in A than the liquid. -/
theorem idealBinaryLens_eq {R T TA TB ΔHA ΔHB GAs GAl GBs GBl xs xl : ℝ}
    (hR : 0 < R) (hTB : 0 < TB) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB)
    (hGA : GAl - GAs = fusionGibbs ΔHA TA T) (hGB : GBl - GBs = fusionGibbs ΔHB TB T)
    (hT : TB < T ∧ T < TA) (hxs : xs ∈ Ioo (0 : ℝ) 1) (hxl : xl ∈ Ioo (0 : ℝ) 1)
    (hEq : IsLensEquilibrium GAs GAl GBs GBl (R * T) xs xl) :
    xs = solidusComposition ΔHA TA ΔHB TB R T ∧ xl = liquidusComposition ΔHA TA ΔHB TB R T ∧
      xl < xs := by
  have hT0 : 0 < T := hTB.trans hT.1
  have hTA : 0 < TA := hT0.trans hT.2
  have hk := (isLensEquilibrium_iff_partitionRatio hR hT0 hGA hGB hxs hxl).1 hEq
  have hA : partitionRatio ΔHA TA R T < 1 := (partitionRatio_lt_one_iff hHA hTA hR hT0).2 hT.2
  have hB : 1 < partitionRatio ΔHB TB R T := (one_lt_partitionRatio_iff hHB hTB hR hT0).2 hT.1
  obtain ⟨h1, h2⟩ := (lensRelations_iff hA hB).1 hk
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact lensLiquidus_lt_lensSolidus hA hB

/-- (i) For `T_B < T < T_A` there is exactly one equilibrium pair `(x_s, x_l) ∈ (0, 1)²`. -/
theorem idealBinaryLens_existsUnique {R T TA TB ΔHA ΔHB GAs GAl GBs GBl : ℝ}
    (hR : 0 < R) (hTB : 0 < TB) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB)
    (hGA : GAl - GAs = fusionGibbs ΔHA TA T) (hGB : GBl - GBs = fusionGibbs ΔHB TB T)
    (hT : TB < T ∧ T < TA) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
      IsLensEquilibrium GAs GAl GBs GBl (R * T) p.1 p.2 := by
  have hT0 : 0 < T := hTB.trans hT.1
  have hTA : 0 < TA := hT0.trans hT.2
  have hA : partitionRatio ΔHA TA R T < 1 := (partitionRatio_lt_one_iff hHA hTA hR hT0).2 hT.2
  have hB : 1 < partitionRatio ΔHB TB R T := (one_lt_partitionRatio_iff hHB hTB hR hT0).2 hT.1
  have hA0 : 0 < partitionRatio ΔHA TA R T := Real.exp_pos _
  have hs := lensSolidus_mem hA hB
  have hl := lensLiquidus_mem hA0 hA hB
  refine ⟨(solidusComposition ΔHA TA ΔHB TB R T, liquidusComposition ΔHA TA ΔHB TB R T),
    ⟨hs, hl, ?_⟩, ?_⟩
  · exact (isLensEquilibrium_iff_partitionRatio hR hT0 hGA hGB hs hl).2
      ((lensRelations_iff hA hB).2 ⟨rfl, rfl⟩)
  · rintro ⟨a, b⟩ ⟨ha, hb, hE⟩
    obtain ⟨h1, h2, -⟩ := idealBinaryLens_eq hR hTB hHA hHB hGA hGB hT ha hb hE
    exact Prod.ext h1 h2

/-- (ii) For `T ≥ T_A` or `T ≤ T_B` there is no equilibrium pair in `(0, 1)²`. -/
theorem idealBinaryLens_no_solution {R T TA TB ΔHA ΔHB GAs GAl GBs GBl : ℝ}
    (hR : 0 < R) (hT0 : 0 < T) (hTB : 0 < TB) (hTAB : TB < TA) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB)
    (hGA : GAl - GAs = fusionGibbs ΔHA TA T) (hGB : GBl - GBs = fusionGibbs ΔHB TB T)
    (hT : TA ≤ T ∨ T ≤ TB) :
    ¬ ∃ xs xl : ℝ, xs ∈ Ioo (0 : ℝ) 1 ∧ xl ∈ Ioo (0 : ℝ) 1 ∧
      IsLensEquilibrium GAs GAl GBs GBl (R * T) xs xl := by
  rintro ⟨xs, xl, hxs, hxl, hEq⟩
  have hTA : 0 < TA := hTB.trans hTAB
  have hk := (isLensEquilibrium_iff_partitionRatio hR hT0 hGA hGB hxs hxl).1 hEq
  refine lensRelations_no_solution ?_ hxs hk
  rcases hT with hT | hT
  · left
    refine ⟨not_lt.1 fun h => ?_, (one_lt_partitionRatio_iff hHB hTB hR hT0).2 (hTAB.trans_le hT)⟩
    exact absurd ((partitionRatio_lt_one_iff hHA hTA hR hT0).1 h) (not_lt.2 hT)
  · right
    refine ⟨(partitionRatio_lt_one_iff hHA hTA hR hT0).2 (hT.trans_lt hTAB), not_lt.1 fun h => ?_⟩
    exact absurd ((one_lt_partitionRatio_iff hHB hTB hR hT0).1 h) (not_lt.2 hT)

private theorem continuousAt_partitionRatio (ΔH : ℝ) {Tm R T : ℝ} (hTm : Tm ≠ 0) (hR : R ≠ 0)
    (hT : T ≠ 0) : ContinuousAt (partitionRatio ΔH Tm R) T := by
  have h1 : ContinuousAt (fun t : ℝ => -fusionGibbs ΔH Tm t / (R * t)) T :=
    ContinuousAt.div (f := fun t : ℝ => -fusionGibbs ΔH Tm t) (g := fun t : ℝ => R * t)
      (by unfold fusionGibbs; fun_prop) (by fun_prop) (mul_ne_zero hR hT)
  exact Real.continuous_exp.continuousAt.comp h1

/-- (iii) As `T → T_A⁻` both the solidus and the liquidus compositions tend to `1` (pure A). -/
theorem idealBinaryLens_tendsto_TA {R TA TB ΔHA ΔHB : ℝ}
    (hR : 0 < R) (hTB : 0 < TB) (hTAB : TB < TA) (hHB : 0 < ΔHB) :
    Tendsto (solidusComposition ΔHA TA ΔHB TB R) (𝓝[<] TA) (𝓝 1) ∧
      Tendsto (liquidusComposition ΔHA TA ΔHB TB R) (𝓝[<] TA) (𝓝 1) := by
  have hTA : 0 < TA := hTB.trans hTAB
  have hkA := continuousAt_partitionRatio ΔHA hTA.ne' hR.ne' hTA.ne'
  have hkB := continuousAt_partitionRatio ΔHB hTB.ne' hR.ne' hTA.ne'
  have hA1 : partitionRatio ΔHA TA R TA = 1 := partitionRatio_self ΔHA R hTA.ne'
  have hB1 : 1 < partitionRatio ΔHB TB R TA := (one_lt_partitionRatio_iff hHB hTB hR hTA).2 hTAB
  have hden : partitionRatio ΔHB TB R TA - partitionRatio ΔHA TA R TA ≠ 0 := by
    rw [hA1]; exact (sub_pos.2 hB1).ne'
  have hs : ContinuousAt (solidusComposition ΔHA TA ΔHB TB R) TA := by
    show ContinuousAt (fun T => (partitionRatio ΔHB TB R T - 1) /
      (partitionRatio ΔHB TB R T - partitionRatio ΔHA TA R T)) TA
    exact (hkB.sub (continuousAt_const (y := (1 : ℝ)))).div (hkB.sub hkA) hden
  have hs1 : solidusComposition ΔHA TA ΔHB TB R TA = 1 := by
    show (partitionRatio ΔHB TB R TA - 1) /
      (partitionRatio ΔHB TB R TA - partitionRatio ΔHA TA R TA) = 1
    rw [hA1]; exact div_self (sub_pos.2 hB1).ne'
  have hl : ContinuousAt (liquidusComposition ΔHA TA ΔHB TB R) TA := by
    show ContinuousAt (fun T => partitionRatio ΔHA TA R T * solidusComposition ΔHA TA ΔHB TB R T) TA
    exact hkA.mul hs
  have hl1 : liquidusComposition ΔHA TA ΔHB TB R TA = 1 := by
    show partitionRatio ΔHA TA R TA * solidusComposition ΔHA TA ΔHB TB R TA = 1
    rw [hA1, hs1, one_mul]
  constructor
  · have h := hs.tendsto
    rw [hs1] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := hl.tendsto
    rw [hl1] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- (iii) As `T → T_B⁺` both the solidus and the liquidus compositions tend to `0` (pure B). -/
theorem idealBinaryLens_tendsto_TB {R TA TB ΔHA ΔHB : ℝ}
    (hR : 0 < R) (hTB : 0 < TB) (hTAB : TB < TA) (hHA : 0 < ΔHA) :
    Tendsto (solidusComposition ΔHA TA ΔHB TB R) (𝓝[>] TB) (𝓝 0) ∧
      Tendsto (liquidusComposition ΔHA TA ΔHB TB R) (𝓝[>] TB) (𝓝 0) := by
  have hTA : 0 < TA := hTB.trans hTAB
  have hkA := continuousAt_partitionRatio ΔHA hTA.ne' hR.ne' hTB.ne'
  have hkB := continuousAt_partitionRatio ΔHB hTB.ne' hR.ne' hTB.ne'
  have hB1 : partitionRatio ΔHB TB R TB = 1 := partitionRatio_self ΔHB R hTB.ne'
  have hA1 : partitionRatio ΔHA TA R TB < 1 := (partitionRatio_lt_one_iff hHA hTA hR hTB).2 hTAB
  have hden : partitionRatio ΔHB TB R TB - partitionRatio ΔHA TA R TB ≠ 0 := by
    rw [hB1]; exact (sub_pos.2 hA1).ne'
  have hs : ContinuousAt (solidusComposition ΔHA TA ΔHB TB R) TB := by
    show ContinuousAt (fun T => (partitionRatio ΔHB TB R T - 1) /
      (partitionRatio ΔHB TB R T - partitionRatio ΔHA TA R T)) TB
    exact (hkB.sub (continuousAt_const (y := (1 : ℝ)))).div (hkB.sub hkA) hden
  have hs0 : solidusComposition ΔHA TA ΔHB TB R TB = 0 := by
    show (partitionRatio ΔHB TB R TB - 1) /
      (partitionRatio ΔHB TB R TB - partitionRatio ΔHA TA R TB) = 0
    rw [hB1, sub_self, zero_div]
  have hl : ContinuousAt (liquidusComposition ΔHA TA ΔHB TB R) TB := by
    show ContinuousAt (fun T => partitionRatio ΔHA TA R T * solidusComposition ΔHA TA ΔHB TB R T) TB
    exact hkA.mul hs
  have hl0 : liquidusComposition ΔHA TA ΔHB TB R TB = 0 := by
    show partitionRatio ΔHA TA R TB * solidusComposition ΔHA TA ΔHB TB R TB = 0
    rw [hs0, mul_zero]
  constructor
  · have h := hs.tendsto
    rw [hs0] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := hl.tendsto
    rw [hl0] at h
    exact h.mono_left nhdsWithin_le_nhds

end Coelestis.PhaseTransformations
