import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# CP-19 · Berlin–Kac infrared criterion

Unit lattice spacing and nearest-neighbour gap 2 ∑ (1 − cos kᵢ).
On the Brillouin cube the gap is comparable to the squared Euclidean norm.
This gap is twice the CP-44 symbol in its reduced units.
Polar integration therefore reduces the massless resolvent to r^(d−3) near zero.
The value assigned at the origin by total inversion is immaterial in positive dimension.
This does not derive the thermodynamic free energy or the saddle equation.
Neither the thermodynamic limit nor a phase transition is proved.
-/

open MeasureTheory Metric Set Real
set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

variable {d : ℕ}

def berlinKacZone (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {k | ∀ i, |k i| ≤ π}

noncomputable def berlinKacGap (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, 2 * (1 - Real.cos (k i))

private lemma bk_radial [NeZero d] {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun k : EuclideanSpace ℝ (Fin d) => (‖k‖ ^ 2)⁻¹)
      (ball 0 r) ↔ 2 < d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin])
  rw [integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (f := fun y : ℝ => (y ^ 2)⁻¹)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  have he : EqOn (fun y : ℝ => y ^ (d - 1) * (y ^ 2)⁻¹)
      (fun y : ℝ => y ^ ((d : ℝ) - 1 - 2)) (Ioo 0 r) := by
    intro y hy
    change y ^ (d - 1) * (y ^ 2)⁻¹ = y ^ ((d : ℝ) - 1 - 2)
    rw [Real.rpow_sub hy.1, div_eq_mul_inv, ← Nat.cast_one (R := ℝ),
      ← Nat.cast_sub hd, Real.rpow_natCast, Real.rpow_two]
  rw [integrableOn_congr_fun he measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  rw [show (-1 : ℝ) < (d : ℝ) - 1 - 2 ↔ (2 : ℝ) < d by constructor <;> intro h <;> linarith]
  norm_cast

private lemma bk_compare {k : EuclideanSpace ℝ (Fin d)} (hk : k ∈ berlinKacZone d) :
    (‖k‖ ^ 2)⁻¹ ≤ (berlinKacGap k)⁻¹ ∧
      (berlinKacGap k)⁻¹ ≤ (4 / π ^ 2)⁻¹ * (‖k‖ ^ 2)⁻¹ := by
  by_cases hz : k = 0
  · simp [hz, berlinKacGap]
  have hl : 4 / π ^ 2 * ‖k‖ ^ 2 ≤ berlinKacGap k := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum, berlinKacGap]
    exact Finset.sum_le_sum fun i _ => by
      have hc := Real.cos_le_one_sub_mul_cos_sq (hk i)
      rw [show (4 : ℝ) / π ^ 2 = 2 * (2 / π ^ 2) by ring]
      linarith
  have hu : berlinKacGap k ≤ ‖k‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, berlinKacGap]
    exact Finset.sum_le_sum fun i _ => by
      linarith [Real.one_sub_sq_div_two_le_cos (x := k i)]
  have hp : 0 < 4 / π ^ 2 * ‖k‖ ^ 2 := by positivity
  rw [← mul_inv]
  exact ⟨(inv_le_inv₀ (hp.trans_le (hl.trans hu)) (hp.trans_le hl)).mpr hu,
    (inv_le_inv₀ (hp.trans_le hl) hp).mpr hl⟩

/-- The massless lattice Green function is integrable precisely above dimension two. -/
theorem berlinKac_infrared_iff [NeZero d] :
    IntegrableOn (fun k : EuclideanSpace ℝ (Fin d) => (berlinKacGap k)⁻¹)
      (berlinKacZone d) ↔ 2 < d := by
  constructor
  · intro h
    have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) π ⊆ berlinKacZone d := by
      intro k hk i
      exact (show |k i| ≤ ‖k‖ by simpa using PiLp.norm_apply_le k i).trans
        (mem_ball_zero_iff.mp hk).le
    apply (bk_radial (d := d) Real.pi_pos).mp
    have hmeas : Measurable (fun k : EuclideanSpace ℝ (Fin d) => ‖k‖ ^ 2) := by fun_prop
    refine Integrable.mono' (h.mono_set hsub) hmeas.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (‖k‖ ^ 2)⁻¹)]
    exact (bk_compare (hsub hk)).1
  · intro hd
    have hm : MeasurableSet (berlinKacZone d) := by
      unfold berlinKacZone
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
    have hsub : berlinKacZone d ⊆ ball 0 ((d : ℝ) * π ^ 2 + 1) := by
      intro k hk
      have hsq : ‖k‖ ^ 2 ≤ (d : ℝ) * π ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          _ ≤ ∑ _i : Fin d, π ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
          _ = _ := by simp
      rw [mem_ball_zero_iff]
      have hnonneg : 0 ≤ (d : ℝ) * π ^ 2 := by positivity
      nlinarith [sq_nonneg (‖k‖ - 1)]
    have hi := ((bk_radial (d := d) (r := (d : ℝ) * π ^ 2 + 1)
      (by positivity)).mpr hd).mono_set hsub
    have hc : Continuous (fun k : EuclideanSpace ℝ (Fin d) => berlinKacGap k) := by
      unfold berlinKacGap
      fun_prop
    refine Integrable.mono' (hi.const_mul ((4 / π ^ 2)⁻¹))
      hc.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with k hk
    obtain ⟨hl, hu⟩ := bk_compare hk
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hl)]
    exact hu

end Coelestis.CriticalPhenomena
