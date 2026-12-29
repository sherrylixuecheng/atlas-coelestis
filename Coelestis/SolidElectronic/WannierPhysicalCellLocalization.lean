import Coelestis.SolidElectronic.WannierTwoDimensionalPhysicalLocalization
import CoelestisShared.WannierPhysicalCellRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Function.Floor

/-!
# BS-15 · Exponential localization on physical space

The floor coordinates partition physical space into measurable half-open
unit cells. Exponential weights in the physical position and in the cell
index differ by a fixed factor, independent of the cell.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*,
Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, for the physical Wannier localization.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace Coelestis.SolidElectronic

variable {d : Type*} [Fintype d]

/-- The floor coordinate labels the unique half-open physical cell. -/
theorem wannier_physical_cell_mem (x : d → ℝ) (n : d → ℤ) :
    x ∈ wannierPhysicalCell n ↔ (fun j => ⌊x j⌋) = n := by
  constructor
  · intro hx
    funext j
    exact Int.floor_eq_iff.mpr (hx j (mem_univ j))
  · intro h j _
    exact Int.floor_eq_iff.mp (congrFun h j)

private lemma physicalCell_measurable (n : d → ℤ) : MeasurableSet (wannierPhysicalCell n) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)

/-- Physical space is the disjoint union of its half-open cells. -/
theorem wannier_physical_cells_partition :
    (⋃ n : d → ℤ, wannierPhysicalCell n) = (univ : Set (d → ℝ)) ∧
      Pairwise (fun m n : d → ℤ => Disjoint (wannierPhysicalCell m) (wannierPhysicalCell n)) := by
  constructor
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨fun j => ⌊x j⌋, (wannier_physical_cell_mem x _).mpr rfl⟩
  · intro m n hmn
    rw [Set.disjoint_left]
    intro x hx hy
    exact hmn (((wannier_physical_cell_mem x m).mp hx).symm.trans ((wannier_physical_cell_mem x n).mp hy))

/-- The nonnegative integral on physical space splits exactly into cell
integrals. This also applies to the weighted squared norm. -/
theorem wannier_lintegral_physical_cells (f : (d → ℝ) → ℝ≥0∞) :
    (∫⁻ x, f x ∂volume) = ∑' n : d → ℤ, ∫⁻ x in wannierPhysicalCell n, f x ∂volume := by
  obtain ⟨hU, hDisjoint⟩ := wannier_physical_cells_partition (d := d)
  have h := lintegral_iUnion (μ := (volume : Measure (d → ℝ)))
    physicalCell_measurable hDisjoint f
  rw [hU, Measure.restrict_univ] at h
  exact h

/-- The physical exponential weight is taken in the sum of absolute
Cartesian positions. -/
noncomputable def wannierPhysicalRadius (x : d → ℝ) : ℝ := ∑ j, |x j|

/-- The lattice radius of a cell is the sum of the absolute integer
coordinates of its lower vertex. -/
noncomputable def wannierLatticeRadius (n : d → ℤ) : ℝ := ∑ j, |(n j : ℝ)|

/-- Inside a unit cell, the physical and lattice radii differ by at most
the number of spatial dimensions. -/
theorem wannier_cell_radius_comparison {x : d → ℝ} {n : d → ℤ}
    (hx : x ∈ wannierPhysicalCell n) :
    wannierLatticeRadius n - Fintype.card d ≤ wannierPhysicalRadius x ∧
      wannierPhysicalRadius x ≤ wannierLatticeRadius n + Fintype.card d := by
  have hDelta (j : d) : |x j - (n j : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hx j (mem_univ j)).1)]
    have he := (hx j (mem_univ j)).2
    linarith
  have h₁ (j : d) : |(n j : ℝ)| ≤ |x j| + 1 := by
    have he := abs_add_le (x j) (-(x j - (n j : ℝ)))
    rw [show x j + -(x j - (n j : ℝ)) = (n j : ℝ) by ring, abs_neg] at he
    linarith [hDelta j]
  have h₂ (j : d) : |x j| ≤ |(n j : ℝ)| + 1 := by
    have he := abs_add_le (x j - (n j : ℝ)) (n j : ℝ)
    rw [sub_add_cancel] at he
    linarith [hDelta j]
  have hSum₁ := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h₁ j)
  have hSum₂ := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h₂ j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hSum₁ hSum₂
  unfold wannierPhysicalRadius wannierLatticeRadius
  exact ⟨by linarith, hSum₂⟩

/-- Exponential integrability in physical space is equivalent to
summability of the exponentially weighted squared cell masses, at the
same exponent. -/
theorem wannier_physical_weighted_cell_iff (g : (d → ℝ) → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * g x ∂volume) < ∞ ↔
    (∑' n : d → ℤ, ENNReal.ofReal (Real.exp (a * wannierLatticeRadius n)) *
      ∫⁻ x in wannierPhysicalCell n, g x ∂volume) < ∞ := by
  let C := ENNReal.ofReal (Real.exp (a * Fintype.card d))
  let X (x : d → ℝ) := ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x))
  let N (n : d → ℤ) := ENNReal.ofReal (Real.exp (a * wannierLatticeRadius n))
  have hC : C < ∞ := ENNReal.ofReal_lt_top
  have hUpper {n : d → ℤ} {x : d → ℝ} (hx : x ∈ wannierPhysicalCell n) : X x ≤ C * N n := by
    have he := (wannier_cell_radius_comparison hx).2
    dsimp [C, X, N]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left he ha]
  have hLower {n : d → ℤ} {x : d → ℝ} (hx : x ∈ wannierPhysicalCell n) : N n ≤ C * X x := by
    have he := (wannier_cell_radius_comparison hx).1
    dsimp [C, X, N]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hi : wannierLatticeRadius n ≤ wannierPhysicalRadius x + Fintype.card d := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hi ha]
  have hX (n : d → ℤ) : (∫⁻ x in wannierPhysicalCell n, X x * g x ∂volume) ≤
      C * (N n * ∫⁻ x in wannierPhysicalCell n, g x ∂volume) := by
    rw [← mul_assoc, ← lintegral_const_mul' (C * N n) _ (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne]
    apply lintegral_mono_ae
    exact (ae_restrict_mem (physicalCell_measurable n)).mono fun x hx => by
      gcongr
      exact hUpper hx
  have hN (n : d → ℤ) : N n * (∫⁻ x in wannierPhysicalCell n, g x ∂volume) ≤
      C * ∫⁻ x in wannierPhysicalCell n, X x * g x ∂volume := by
    rw [← lintegral_const_mul' (N n) _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' C _ hC.ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (physicalCell_measurable n)] with x hx
    rw [← mul_assoc]
    gcongr
    exact hLower hx
  change (∫⁻ x, X x * g x ∂volume) < ∞ ↔ _
  rw [wannier_lintegral_physical_cells]
  constructor
  · intro h
    have he := ENNReal.tsum_le_tsum hN
    rw [ENNReal.tsum_mul_left] at he
    exact he.trans_lt (ENNReal.mul_lt_top hC h)
  · intro h
    have he := ENNReal.tsum_le_tsum hX
    rw [ENNReal.tsum_mul_left] at he
    exact he.trans_lt (ENNReal.mul_lt_top hC h)

private lemma physical_l2_mass {μ : Measure (d → ℝ)} (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  have he := (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
    (Lp.aestronglyMeasurable f)).symm
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at he
  rw [← Lp.eNorm_def] at he
  simpa [ENNReal.rpow_two, ofReal_norm, ENNReal.ofReal_pow (norm_nonneg f)] using he

/-- Its squared norm is exactly the physical mass on that lattice cell. -/
theorem wannier_physical_cell_restriction_norm (n : d → ℤ) (f : Lp ℂ 2 (volume : Measure (d → ℝ))) :
    ENNReal.ofReal (‖wannierPhysicalCellRestriction n f‖^2) =
      ∫⁻ x in wannierPhysicalCell n, ‖f x‖ₑ ^ 2 ∂volume := by
  let g := LpToLpRestrictCLM (d → ℝ) ℂ ℂ volume 2 (wannierPhysicalCell n) f
  have he : ‖wannierPhysicalCellRestriction n f‖ = ‖g‖ := by
    let h : MeasurePreserving (wannierPhysicalCellTranslation n) (volume.restrict (wannierPhysicalCell 0))
        (volume.restrict (wannierPhysicalCell n)) := by
      simpa only [zero_add] using wannier_physical_cell_translation_measurePreserving n 0
    change ‖Lp.compMeasurePreservingₗᵢ ℂ (wannierPhysicalCellTranslation n) h g‖ = ‖g‖
    exact (Lp.compMeasurePreservingₗᵢ ℂ (wannierPhysicalCellTranslation n) h).norm_map g
  rw [he, ← physical_l2_mass]
  apply lintegral_congr_ae
  exact (LpToLpRestrictCLM_coeFn ℂ (wannierPhysicalCell n) f).mono fun x hx => by
    change ‖g x‖ₑ ^ 2 = ‖f x‖ₑ ^ 2
    exact congrArg (fun a : ℂ => ‖a‖ₑ ^ 2) hx

private lemma physical_cell_hasSum_norm (f : Lp ℂ 2 (volume : Measure (d → ℝ))) :
    HasSum (fun n : d → ℤ => ‖wannierPhysicalCellRestriction n f‖^2) (‖f‖^2) := by
  have h := wannier_lintegral_physical_cells (fun x => ‖f x‖ₑ ^ 2)
  rw [physical_l2_mass] at h
  simp only [← wannier_physical_cell_restriction_norm] at h
  have hs : Summable (fun n : d → ℤ => ‖wannierPhysicalCellRestriction n f‖^2) := by
    simpa using ENNReal.summable_toReal (show
      (∑' n : d → ℤ, ENNReal.ofReal (‖wannierPhysicalCellRestriction n f‖^2)) ≠ ∞ by
      rw [← h]; exact ENNReal.ofReal_ne_top)
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at he
  have hEq : ‖f‖^2 = ∑' n : d → ℤ, ‖wannierPhysicalCellRestriction n f‖^2 := by simpa using he
  exact hEq.symm ▸ hs.hasSum

/-- The cell decomposition sends physical functions isometrically into
the square-summable sequences of reference-cell functions. -/
noncomputable def wannierPhysicalCellDecomposition :
    Lp ℂ 2 (volume : Measure (d → ℝ)) →ₗᵢ[ℂ] lp (fun _ : d → ℤ => WannierReferenceCellL2 d) 2 where
  toFun f := ⟨fun n => wannierPhysicalCellRestriction n f, memℓp_gen (by
    simpa [Real.rpow_natCast] using (physical_cell_hasSum_norm f).summable)⟩
  map_add' := by intro f g; apply lp.ext; funext n; exact map_add (wannierPhysicalCellRestriction n) f g
  map_smul' := by intro c f; apply lp.ext; funext n; exact map_smul (wannierPhysicalCellRestriction n) c f
  norm_map' := by
    intro f
    let g : lp (fun _ : d → ℤ => WannierReferenceCellL2 d) 2 :=
      ⟨fun n => wannierPhysicalCellRestriction n f, memℓp_gen (by
        simpa [Real.rpow_natCast] using (physical_cell_hasSum_norm f).summable)⟩
    change ‖g‖ = ‖f‖
    have h := (lp.hasSum_norm (p := 2) (by norm_num) g).unique
      (show HasSum (fun n => ‖g n‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖^2) from by
        simpa [g, Real.rpow_natCast] using physical_cell_hasSum_norm f)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [Real.rpow_natCast] using h

private lemma physical_cell_restriction_ae (n : d → ℤ) (f : Lp ℂ 2 (volume : Measure (d → ℝ))) :
    wannierPhysicalCellRestriction n f =ᵐ[(volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0)]
      fun x => f (wannierPhysicalCellTranslation n x) := by
  let g := LpToLpRestrictCLM (d → ℝ) ℂ ℂ volume 2 (wannierPhysicalCell n) f
  have h : MeasurePreserving (wannierPhysicalCellTranslation n) (volume.restrict (wannierPhysicalCell 0))
      (volume.restrict (wannierPhysicalCell n)) := by
    simpa only [zero_add] using wannier_physical_cell_translation_measurePreserving n 0
  exact (Lp.coeFn_compMeasurePreserving g h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (LpToLpRestrictCLM_coeFn ℂ (wannierPhysicalCell n) f))

private lemma physical_cell_unsplit_norm
    (u : lp (fun _ : d → ℤ => WannierReferenceCellL2 d) 2) :
    ∃ f : Lp ℂ 2 (volume : Measure (d → ℝ)), wannierPhysicalCellDecomposition f = u := by
  let g (x : d → ℝ) := u (fun j => ⌊x j⌋) (wannierPhysicalCellTranslation (-(fun j => ⌊x j⌋)) x)
  have hAE (n : d → ℤ) : g =ᵐ[(volume : Measure (d → ℝ)).restrict (wannierPhysicalCell n)]
      fun x => u n (wannierPhysicalCellTranslation (-n) x) := by
    filter_upwards [ae_restrict_mem (physicalCell_measurable n)] with x hx
    change u (fun j => ⌊x j⌋) (wannierPhysicalCellTranslation (-(fun j => ⌊x j⌋)) x) = _
    rw [(wannier_physical_cell_mem x n).mp hx]
  have hp (n : d → ℤ) : MeasurePreserving (wannierPhysicalCellTranslation (-n))
      ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell n))
      (volume.restrict (wannierPhysicalCell 0)) := by
    simpa only [add_neg_cancel] using wannier_physical_cell_translation_measurePreserving (-n) n
  have hgCell (n : d → ℤ) : MemLp g 2 ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell n)) :=
    (memLp_congr_ae (hAE n)).mpr ((Lp.memLp (u n)).comp_measurePreserving (hp n))
  have hGlobal : AEStronglyMeasurable g (volume : Measure (d → ℝ)) := by
    have he := AEStronglyMeasurable.iUnion (fun n => (hgCell n).aestronglyMeasurable)
    rwa [(wannier_physical_cells_partition (d := d)).1, Measure.restrict_univ] at he
  have hMass (n : d → ℤ) : (∫⁻ x in wannierPhysicalCell n, ‖g x‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal (‖u n‖^2) := by
    have he := (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
      (hgCell n).aestronglyMeasurable).symm
    have hNorm : eLpNorm g 2 ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell n)) =
        eLpNorm (u n) 2 ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0)) := by
      rw [eLpNorm_congr_ae (hAE n)]
      exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (u n)) (hp n)
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at he
    rw [hNorm, ← Lp.eNorm_def] at he
    simpa [ENNReal.rpow_two, ofReal_norm, ENNReal.ofReal_pow (norm_nonneg (u n))] using he
  have hFinite : (∫⁻ x, ‖g x‖ₑ ^ 2 ∂volume) < ∞ := by
    rw [wannier_lintegral_physical_cells]
    simp only [hMass]
    have hu : Summable (fun n : d → ℤ => ‖u n‖^2) := by
      simpa [Real.rpow_natCast] using (lp.hasSum_norm (p := 2) (by norm_num) u).summable
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖u n‖) hu]
    exact ENNReal.ofReal_lt_top
  have hMem : MemLp g 2 volume := by
    apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
    by_contra! hh
    have hE : eLpNorm g 2 volume = ∞ := top_le_iff.mp hh
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hGlobal
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, hE] at he
    rw [← he] at hFinite
    simpa using hFinite
  let f := hMem.toLp g
  refine ⟨f, ?_⟩
  apply lp.ext
  funext n
  apply Lp.ext
  change wannierPhysicalCellRestriction n f =ᵐ[(volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0)] u n
  have ht : MeasurePreserving (wannierPhysicalCellTranslation n)
      ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0))
      (volume.restrict (wannierPhysicalCell n)) := by
    simpa only [zero_add] using wannier_physical_cell_translation_measurePreserving n 0
  have hf : f =ᵐ[(volume : Measure (d → ℝ)).restrict (wannierPhysicalCell n)] g :=
    ae_mono Measure.restrict_le_self hMem.coeFn_toLp
  filter_upwards [physical_cell_restriction_ae n f,
    ht.quasiMeasurePreserving.ae_eq_comp (hf.trans (hAE n))] with x h₁ h₂
  rw [h₁]
  change f (wannierPhysicalCellTranslation n x) =
    u n (wannierPhysicalCellTranslation (-n) (wannierPhysicalCellTranslation n x)) at h₂
  rw [h₂]
  congr 1
  funext j
  simp [wannierPhysicalCellTranslation]

/-- The physical Hilbert space is unitarily equivalent to the square
summable sequence of translated reference-cell Hilbert spaces. -/
noncomputable def wannierPhysicalCellEquiv :
    Lp ℂ 2 (volume : Measure (d → ℝ)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ => WannierReferenceCellL2 d) 2 :=
  LinearIsometryEquiv.ofSurjective wannierPhysicalCellDecomposition physical_cell_unsplit_norm

/-- The unitary decomposition is the actual translated restriction. -/
theorem wannier_physical_cell_equiv_apply (f : Lp ℂ 2 (volume : Measure (d → ℝ))) (n : d → ℤ) :
    wannierPhysicalCellEquiv f n = wannierPhysicalCellRestriction n f := rfl

/-- The exponential physical weight is finite exactly when the cell
sequence from the unitary decomposition has a square-summable
exponential weight. -/
theorem wannier_physical_cell_weighted_l2 (f : Lp ℂ 2 (volume : Measure (d → ℝ))) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * ‖f x‖ₑ ^ 2 ∂volume) < ∞ ↔
    (∑' n : d → ℤ, ENNReal.ofReal (Real.exp (a * wannierLatticeRadius n)) *
      ENNReal.ofReal (‖wannierPhysicalCellEquiv f n‖^2)) < ∞ := by
  simpa only [wannier_physical_cell_equiv_apply, wannier_physical_cell_restriction_norm] using
    wannier_physical_weighted_cell_iff (d := d) (fun x => ‖f x‖ₑ ^ 2) a ha

private lemma integer_exponential_mass_finite (a : ℝ) (ha : 0 < a) :
    (∑' n : ℤ, ENNReal.ofReal (Real.exp (-a * |(n : ℝ)|))) < ∞ := by
  have h : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
    simp only [mul_comm (-a), Real.exp_natCast_mul]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hZ : Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have hAbs (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by positivity)
    constructor
    · simpa only [Int.cast_natCast, hAbs] using h
    · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, hAbs] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hZ]
  exact ENNReal.ofReal_lt_top

theorem wannier_lattice_exponential_mass_finite (a : ℝ) (ha : 0 < a) :
    (∑' n : d → ℤ, ENNReal.ofReal (Real.exp (-a * wannierLatticeRadius n))) < ∞ := by
  have hFin : ∀ k : ℕ, (∑' n : Fin k → ℤ,
      ENNReal.ofReal (Real.exp (-a * wannierLatticeRadius n))) < ∞ := by
    intro k
    induction k with
    | zero => simp [wannierLatticeRadius]
    | succ k ih =>
      let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
      rw [← e.tsum_eq]
      have he (p : ℤ × (Fin k → ℤ)) :
          ENNReal.ofReal (Real.exp (-a * wannierLatticeRadius (e p))) =
            ENNReal.ofReal (Real.exp (-a * |(p.1 : ℝ)|)) *
              ENNReal.ofReal (Real.exp (-a * wannierLatticeRadius p.2)) := by
        have hr : wannierLatticeRadius (e p) = |(p.1 : ℝ)| + wannierLatticeRadius p.2 := by
          simp [e, wannierLatticeRadius, Fin.sum_univ_succ]
        rw [hr, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp only [he, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top (integer_exponential_mass_finite a ha) ih
  let e : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
  let E : (Fin (Fintype.card d) → ℤ) ≃ (d → ℤ) := Equiv.arrowCongr e.symm (Equiv.refl ℤ)
  rw [← E.tsum_eq]
  have he (n : Fin (Fintype.card d) → ℤ) : wannierLatticeRadius (E n) = wannierLatticeRadius n := by
    unfold wannierLatticeRadius
    exact e.sum_comp (fun i => |(n i : ℝ)|)
  simpa only [he] using hFin (Fintype.card d)

/-- Exponential bounds on the translated reference-cell norms are
equivalent to integrability of the physical squared norm against some
positive exponential weight. Rates may decrease in either conversion. -/
theorem wannier_physical_exponential_localization_iff_cells
    (f : Lp ℂ 2 (volume : Measure (d → ℝ))) :
    (∃ a : ℝ, 0 < a ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * ‖f x‖ₑ ^ 2 ∂volume) < ∞) ↔
    ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ n : d → ℤ,
      ‖wannierPhysicalCellEquiv f n‖ ≤ M * Real.exp (-b * wannierLatticeRadius n) := by
  let u := wannierPhysicalCellEquiv f
  constructor
  · rintro ⟨a, ha, h⟩
    let S := ∑' n : d → ℤ, ENNReal.ofReal (Real.exp (a * wannierLatticeRadius n)) *
      ENNReal.ofReal (‖u n‖^2)
    have hS : S < ∞ := (wannier_physical_cell_weighted_l2 f a ha.le).mp h
    let M := Real.sqrt S.toReal
    refine ⟨a / 2, M, by positivity, Real.sqrt_nonneg _, fun n => ?_⟩
    have hTerm :
        ENNReal.ofReal (Real.exp (a * wannierLatticeRadius n) * ‖u n‖^2) ≤ S := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.le_tsum (f := fun j : d → ℤ =>
        ENNReal.ofReal (Real.exp (a * wannierLatticeRadius j)) * ENNReal.ofReal (‖u j‖^2)) n
    have he := (ENNReal.ofReal_le_iff_le_toReal hS.ne).mp hTerm
    have hSq : (Real.exp (a / 2 * wannierLatticeRadius n) * ‖u n‖)^2 ≤ M^2 := by
      rw [mul_pow, ← Real.exp_natCast_mul, Real.sq_sqrt ENNReal.toReal_nonneg]
      convert he using 2 <;> ring
    have hb := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hSq
    calc
      ‖u n‖ = (Real.exp (a / 2 * wannierLatticeRadius n) * ‖u n‖) *
          Real.exp (-(a / 2) * wannierLatticeRadius n) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, show
          a / 2 * wannierLatticeRadius n + -(a / 2) * wannierLatticeRadius n = 0 by ring,
          Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  · rintro ⟨b, M, hb, hM, h⟩
    refine ⟨b, hb, (wannier_physical_cell_weighted_l2 f b hb.le).mpr ?_⟩
    have he (n : d → ℤ) :
        ENNReal.ofReal (Real.exp (b * wannierLatticeRadius n)) * ENNReal.ofReal (‖u n‖^2) ≤
          ENNReal.ofReal (M^2) * ENNReal.ofReal (Real.exp (-b * wannierLatticeRadius n)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg M)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp (b * wannierLatticeRadius n) * (M * Real.exp (-b * wannierLatticeRadius n))^2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (h n)) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_pow, mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_add]
          congr 2
          ring
    have hSum := ENNReal.tsum_le_tsum he
    rw [ENNReal.tsum_mul_left] at hSum
    exact hSum.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wannier_lattice_exponential_mass_finite b hb))

end Coelestis.SolidElectronic
