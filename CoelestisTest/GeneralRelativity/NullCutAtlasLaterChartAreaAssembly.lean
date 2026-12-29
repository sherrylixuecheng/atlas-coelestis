import Coelestis.GeneralRelativity.NullCutAtlasLaterChartAreaAssembly

/-! # GR-27 · An old cohort in a strictly larger later coordinate region -/

set_option autoImplicit false

open MeasureTheory Set Coelestis.GeneralRelativity
open scoped ENNReal

local notation "L" => Fin 1 → ℝ

private def lineMetric (_ : L) : Matrix (Fin 1) (Fin 1) ℝ := 1

private def oldRegion : Set L := (fun y : L => y 0) ⁻¹' Ioo 0 1
private def fullLaterRegion : Set L := (fun y : L => y 0) ⁻¹' Ioo 0 2

private theorem lineDensity_eq_one (y : L) :
    ENNReal.ofReal (Real.sqrt (nullCutGraphMetric lineMetric id y).det) = 1 := by
  have hJac : (Matrix.of fun a A : Fin 1 => fderiv ℝ (@id L) y (Pi.single A 1) a) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  unfold nullCutGraphMetric
  dsimp only
  rw [hJac]
  simp [lineMetric]

private theorem labelInterval_volume (r : ℝ) :
    (volume : Measure L) ((fun y : L => y 0) ⁻¹' Ioo 0 r) = ENNReal.ofReal r := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := r)).nullMeasurableSet
  change (volume : Measure L) ((fun y : L => y 0) ⁻¹' Ioo 0 r) =
    (volume : Measure ℝ) (Ioo 0 r) at h
  rw [h, Real.volume_Ioo, sub_zero]

/-- With the identity transition the first region has area 1 and the
containing later chart region has area 2. -/
example :
    (∫⁻ _ in oldRegion, (1 : ℝ≥0∞) ∂volume) ≤
      (∫⁻ z in fullLaterRegion,
        ENNReal.ofReal (Real.sqrt (nullCutGraphMetric lineMetric id z).det) ∂volume) ∧
    (∫⁻ _ in oldRegion, (1 : ℝ≥0∞) ∂volume) <
      (∫⁻ z in fullLaterRegion,
        ENNReal.ofReal (Real.sqrt (nullCutGraphMetric lineMetric id z).det) ∂volume) := by
  have hA : IsOpen oldRegion := isOpen_Ioo.preimage (continuous_apply 0)
  have hCoverage : id '' oldRegion ⊆ fullLaterRegion := by
    rw [image_id]
    intro y hy
    change (0 : ℝ) < y 0 ∧ y 0 < 1 at hy
    exact ⟨hy.1, hy.2.trans (by norm_num)⟩
  refine ⟨null_cut_later_chart_area_le_of_density_le volume lineMetric (fun _ => 1)
    (old := @id L) (chart := @id L) (ψ := @id L) hA (fun _ _ => rfl)
    (fun _ _ => differentiableAt_id) (fun _ _ => differentiableAt_id)
    (fun _ _ _ _ h => h) hCoverage (fun y _ => by rw [lineDensity_eq_one]), ?_⟩
  simp only [lineDensity_eq_one, setLIntegral_const, one_mul]
  change (volume : Measure L) ((fun y : L => y 0) ⁻¹' Ioo 0 1) <
    (volume : Measure L) ((fun y : L => y 0) ⁻¹' Ioo 0 2)
  rw [labelInterval_volume, labelInterval_volume]
  norm_num
