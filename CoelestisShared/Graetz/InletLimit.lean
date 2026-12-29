import CoelestisShared.Graetz.Completeness
import ForMathlib.Analysis.SturmLiouville.Expand

/-!
# CE-10 · Graetz InletLimit

Shared definitions and their proofs for the radial Graetz problem on the unit interval.
These are extracted from the original Graetz modules so both sides use the same
proofs in the operator, Hilbert basis and inlet-vector constructions.
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology SturmLiouville Submodule

abbrev GraetzIndex := {q : ℝ // graetzSeries q 1 = 0}

theorem graetzIndex_pos (i : GraetzIndex) : 0 < i.1 := by
  linarith [graetz_series_eigenvalue_gt i.1 i.2]

theorem graetzSymMode_inner_eq_zero {q q' : ℝ} (hq : graetzSeries q 1 = 0)
    (hq' : graetzSeries q' 1 = 0) (hne : q ≠ q') :
    inner ℝ (graetzSymMode q) (graetzSymMode q') = 0 := by
  have h := graetzOp_symm (graetzSymMode q) (graetzSymMode q')
  rw [graetzOp_mode_eigen q hq, graetzOp_mode_eigen q' hq', real_inner_smul_left,
    real_inner_smul_right] at h
  have hq0 : q ≠ 0 := by linarith [graetz_series_eigenvalue_gt q hq]
  have hq0' : q' ≠ 0 := by linarith [graetz_series_eigenvalue_gt q' hq']
  have hinv : 1 / q - 1 / q' ≠ 0 := by
    intro h0
    apply hne
    have : 1 / q = 1 / q' := sub_eq_zero.mp h0
    rwa [one_div, one_div, inv_inj] at this
  have : (1 / q - 1 / q') * inner ℝ (graetzSymMode q) (graetzSymMode q') = 0 := by
    rw [sub_mul]; linarith
  exact (mul_eq_zero.mp this).resolve_left hinv

noncomputable def graetzUnitMode (i : GraetzIndex) : HL :=
  ‖graetzSymMode i.1‖⁻¹ • graetzSymMode i.1

theorem graetzUnitMode_orthonormal : Orthonormal ℝ graetzUnitMode := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold graetzUnitMode
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (graetzSymMode_ne_zero i.1))]
  · show inner ℝ (graetzUnitMode i) (graetzUnitMode j) = 0
    unfold graetzUnitMode
    rw [real_inner_smul_left, real_inner_smul_right,
      graetzSymMode_inner_eq_zero i.2 j.2 (fun h => hij (Subtype.ext h))]
    ring

theorem graetzUnitMode_span_orthogonal :
    (span ℝ (Set.range graetzUnitMode))ᗮ = ⊥ := by
  have hle : span ℝ (Set.range fun q : GraetzIndex => graetzSymMode q.1) ≤
      span ℝ (Set.range graetzUnitMode) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    show graetzSymMode i.1 ∈ _
    have hne : ‖graetzSymMode i.1‖ ≠ 0 := norm_ne_zero_iff.mpr (graetzSymMode_ne_zero i.1)
    have e : graetzSymMode i.1 = ‖graetzSymMode i.1‖ • graetzUnitMode i := by
      rw [graetzUnitMode, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [e]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  rw [eq_bot_iff]
  calc (span ℝ (Set.range graetzUnitMode))ᗮ
      ≤ (span ℝ (Set.range fun q : GraetzIndex => graetzSymMode q.1))ᗮ := orthogonal_le hle
    _ = ⊥ := graetz_modes_complete
    _ ≤ ⊥ := le_rfl

noncomputable def graetzBasis : HilbertBasis GraetzIndex ℝ HL :=
  HilbertBasis.mkOfOrthogonalEqBot graetzUnitMode_orthonormal graetzUnitMode_span_orthogonal

noncomputable def graetzDecay (z : ℝ) (i : GraetzIndex) : ℝ := Real.exp (-(i.1 * max z 0))

theorem graetzDecay_le_one (z : ℝ) (i : GraetzIndex) : graetzDecay z i ≤ 1 := by
  unfold graetzDecay
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (graetzIndex_pos i).le (le_max_right _ _)

theorem graetzDecay_memℓp (z : ℝ) (c : lp (fun _ : GraetzIndex => ℝ) 2) :
    Memℓp (fun i => graetzDecay z i * c i) 2 :=
  (lp.memℓp c).mono' fun i => by
    have hpos : 0 < graetzDecay z i := Real.exp_pos _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_of_le_one_left (norm_nonneg _) (graetzDecay_le_one z i)

noncomputable def graetzFlowCoeff (z : ℝ) (F : HL) : lp (fun _ : GraetzIndex => ℝ) 2 :=
  ⟨fun i => graetzDecay z i * graetzBasis.repr F i, graetzDecay_memℓp z (graetzBasis.repr F)⟩

noncomputable def graetzFlow (z : ℝ) (F : HL) : HL :=
  graetzBasis.repr.symm (graetzFlowCoeff z F)

end Coelestis.ChemicalEngineering
