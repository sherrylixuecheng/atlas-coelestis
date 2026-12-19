import Coelestis.CriticalPhenomena.BerlinKacCondensedAction

/-!
# CP-57 · Uniform Fourier cells for the periodic hypercube

Partition the unit cube by half-open cells with a left-endpoint Fourier
label in each coordinate. Each carries exactly the reciprocal cardinality.
The continuum dispersion uses 1 − cos, matching berlinKacTorusGap rather
than the twice-as-large convention used for the infrared test.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

noncomputable def bkCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ fun _ => Ico 0 1

noncomputable def bkTile {d L : ℕ} (k : Fin d → Fin (L+1)) : Set (Fin d → ℝ) :=
  Set.pi univ fun j => Ico ((k j).val / (L+1:ℝ)) (((k j).val + 1:ℝ) / (L+1:ℝ))

noncomputable def bkCell {d : ℕ} (L : ℕ) (x : Fin d → ℝ) (j : Fin d) : Fin (L+1) :=
  if h : ⌊x j * (L+1:ℝ)⌋₊ < L+1 then ⟨_,h⟩ else 0

noncomputable def bkCubeGap {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j, (1 - Real.cos (2 * Real.pi * x j))

variable {d L : ℕ}

theorem bk_cube_measurable (d : ℕ) : MeasurableSet (bkCube d) :=
  MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico

theorem bk_tile_subset (k : Fin d → Fin (L+1)) : bkTile k ⊆ bkCube d := by
  intro x hx j hj
  obtain ⟨hl,hu⟩ := hx j hj
  refine ⟨le_trans (by positivity) hl, hu.trans_le ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (L+1:ℝ)), one_mul]
  exact_mod_cast Nat.succ_le_of_lt (k j).isLt

theorem bk_tile_index (k : Fin d → Fin (L+1)) (x : Fin d → ℝ) (hx : x ∈ bkCube d) :
    x ∈ bkTile k ↔ bkCell L x = k := by
  have h (j : Fin d) : bkCell L x j = k j ↔
      x j ∈ Ico ((k j).val / (L+1:ℝ)) (((k j).val + 1:ℝ) / (L+1:ℝ)) := by
    obtain ⟨ha,hb⟩ := hx j (mem_univ j)
    have hp : 0 < (L+1:ℝ) := by positivity
    have hn : 0 ≤ x j * (L+1:ℝ) := mul_nonneg ha hp.le
    have hf : ⌊x j * (L+1:ℝ)⌋₊ < L+1 := by
      have ht := (Nat.floor_le hn).trans_lt (mul_lt_mul_of_pos_right hb hp)
      rw [one_mul] at ht
      exact_mod_cast ht
    rw [bkCell, dif_pos hf, Fin.ext_iff, mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp]
    exact Nat.floor_eq_iff hn
  exact ⟨fun hm => funext fun j => (h j).mpr (hm j (mem_univ j)),
    fun he j _ => (h j).mp (congrFun he j)⟩

theorem bk_tile_volume (k : Fin d → Fin (L+1)) :
    (volume.restrict (bkCube d)).real (bkTile k) =
      (Fintype.card (Fin d → Fin (L+1)) : ℝ)⁻¹ := by
  have hm : MeasurableSet (bkTile k) :=
    MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico
  rw [Measure.real, Measure.restrict_apply hm, inter_eq_left.mpr (bk_tile_subset k),
    bkTile, volume_pi_pi, ENNReal.toReal_prod]
  have ht (j : Fin d) : (volume (Ico ((k j).val / (L+1:ℝ))
      (((k j).val + 1:ℝ) / (L+1:ℝ)))).toReal = (L+1:ℝ)⁻¹ := by
    rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div,
      ENNReal.toReal_ofReal (by positivity)]
  simp only [ht]
  simp [Fintype.card_fun, inv_pow]

theorem bk_uniform_cells (d L : ℕ) :
    BKCells (volume.restrict (bkCube d)) (bkCell (d := d) L) := by
  classical
  let Tile := bkTile (d := d) (L := L)
  have hmeas (k) : MeasurableSet (Tile k) :=
    MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico
  have hcover : (⋃ k, Tile k) = bkCube d := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨k, hx⟩ => bk_tile_subset k hx,
      fun hx => ⟨bkCell L x, (bk_tile_index (bkCell L x) x hx).mpr rfl⟩⟩
  have hdisj : Pairwise (fun k l => Disjoint (Tile k) (Tile l)) := by
    intro k l hne
    apply Set.disjoint_left.mpr
    intro x hk hl
    have hx := bk_tile_subset k hk
    exact hne (((bk_tile_index k x hx).mp hk).symm.trans ((bk_tile_index l x hx).mp hl))
  have hfinite : volume (bkCube d) < ⊤ := by
    simp [bkCube, volume_pi_pi, Real.volume_Ico]
  have hconst (f : (Fin d → Fin (L+1)) → ℝ) k :
      (fun x => f (bkCell L x)) =ᵐ[volume.restrict (Tile k)] fun _ => f k := by
    filter_upwards [ae_restrict_mem (hmeas k)] with x hx
    exact congrArg f ((bk_tile_index k x (bk_tile_subset k hx)).mp hx)
  have hint (f : (Fin d → Fin (L+1)) → ℝ) k :
      IntegrableOn (fun x => f (bkCell L x)) (Tile k) volume :=
    (integrableOn_const ((measure_mono (bk_tile_subset k)).trans_lt hfinite).ne).congr
      (hconst f k).symm
  have hvolume (k) : volume.real (Tile k) = (Fintype.card (Fin d → Fin (L+1)) : ℝ)⁻¹ := by
    have h := bk_tile_volume k
    rwa [Measure.real, Measure.restrict_apply (hmeas k),
      inter_eq_left.mpr (bk_tile_subset k)] at h
  constructor
  · intro f
    change IntegrableOn (fun x => f (bkCell L x)) (bkCube d) volume
    rw [← hcover, integrableOn_finite_iUnion]
    exact hint f
  · intro f
    rw [← hcover, integral_iUnion_fintype hmeas hdisj (hint f), div_eq_inv_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_congr_ae (hconst f k), setIntegral_const, smul_eq_mul, hvolume k]

theorem bk_cube_mesh_error (d L : ℕ) :
    ∀ᵐ x ∂volume.restrict (bkCube d),
      |berlinKacTorusGap d L (bkCell L x) - bkCubeGap x| ≤
        (d:ℝ) * (2 * Real.pi / (L+1:ℝ)) := by
  filter_upwards [ae_restrict_mem (bk_cube_measurable d)] with x hx
  have ht := (bk_tile_index (bkCell L x) x hx).mpr rfl
  let left := fun j => ((bkCell L x j).val : ℝ) / (L + 1)
  have hcoord (j : Fin d) : |x j - left j| ≤ (1 : ℝ) / (L + 1) := by
    have hj := ht j (mem_univ j)
    rw [abs_of_nonneg (sub_nonneg.mpr hj.1), sub_le_iff_le_add]
    apply le_of_lt
    simpa only [left, add_div, add_comm] using hj.2
  let angle := 2 * Real.pi
  have hcos (j : Fin d) :
      |Real.cos (angle * x j) - Real.cos (angle * left j)| ≤ angle / (L + 1) := by
    calc
      _ ≤ |angle * x j - angle * left j| := Real.abs_cos_sub_cos_le _ _
      _ = angle * |x j - left j| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by dsimp [angle]; positivity)]
      _ ≤ angle * (1 / (L + 1)) :=
        mul_le_mul_of_nonneg_left (hcoord j) (by dsimp [angle]; positivity)
      _ = _ := by rw [mul_one_div]
  unfold berlinKacTorusGap bkCubeGap
  simp only [← Finset.sum_sub_distrib, sub_sub_sub_cancel_left, mul_div_assoc]
  calc
    _ ≤ ∑ j, |Real.cos (angle * x j) - Real.cos (angle * left j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, angle / (L + 1) := Finset.sum_le_sum fun j _ => hcos j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, angle, mul_div_assoc]

/-- Actual torus saddles. The positivity and integrability hypotheses
concern only the continuum cosine symbol, not the discrete sums. -/
theorem berlinKac_torus_condensed_limit (d : ℕ) (β : ℝ) (hb : 0 < β)
    (hg : ∀ᵐ x ∂volume.restrict (bkCube d), 0 < bkCubeGap x)
    (hl : IntegrableOn (fun x => Real.log (bkCubeGap x)) (bkCube d))
    (hi : IntegrableOn (fun x => (bkCubeGap x)⁻¹) (bkCube d))
    (hc : (∫ x in bkCube d, (bkCubeGap x)⁻¹) ≤ β) :
    ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap d L) (m L) =
        (Fintype.card (Fin d → Fin (L+1)) : ℝ) * β) ∧
      Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L+1)) : ℝ)) atTop
        (𝓝 (-(∫ x in bkCube d, Real.log (bkCubeGap x)))) := by
  let m := fun L => Classical.choose (berlinKac_torus_saddle_existsUnique d L β hb).exists
  have hm (L) := Classical.choose_spec (berlinKac_torus_saddle_existsUnique d L β hb).exists
  let ε := fun L : ℕ => (d : ℝ) * (2 * Real.pi / (L + 1 : ℝ))
  have hdiv : Tendsto (fun L : ℕ => 2 * Real.pi / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_succ, mul_zero, Function.comp_def] using
      (hdiv.comp (tendsto_add_atTop_nat 1)).const_mul (d : ℝ)
  have hgap (L) (k : Fin d → Fin (L + 1)) : 0 ≤ berlinKacTorusGap d L k :=
    Finset.sum_nonneg fun j _ => sub_nonneg.mpr (Real.cos_le_one _)
  refine ⟨m, fun L => ⟨(hm L).1, (hm L).2.1⟩, ?_⟩
  exact berlinKac_condensed_action_limit bkCubeGap (berlinKacTorusGap d)
    (fun L => bkCell (d := d) L) β m ε (bk_uniform_cells d) hg hl hi hc
    (fun L => (hm L).1) (fun L => by dsimp [ε]; positivity) ht hgap
    (fun L => (hm L).2.1) (bk_cube_mesh_error d)

end Coelestis.CriticalPhenomena
