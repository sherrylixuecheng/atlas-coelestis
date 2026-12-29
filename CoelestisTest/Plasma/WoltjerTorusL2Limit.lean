import Coelestis.Plasma.WoltjerTorusL2Limit

/-!
# A nonzero sharp witness for the strong L² torus bound

The first negative-helicity mode supplies a stationary sequence of
potential–field pairs, with helicity −1 and squared-field integral 2π.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))

private theorem firstMode_memLp (k : Unit → Point) (p : Unit → Point × Point) :
    MemLp (fun x => asVector (woltjerSynthesis k p x)) 2 cellMeasure := by
  let F : Point → EuclideanSpace ℝ (Fin 3) := fun x => asVector (woltjerSynthesis k p x)
  have hComponents : Continuous (woltjerSynthesis k p) := by
    apply continuous_pi
    intro i
    unfold woltjerSynthesis
    apply continuous_finsetSum
    intro j _
    have hPhase : Continuous (fun x : Point => k j ⬝ᵥ x) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
    exact (continuous_const.mul (Real.continuous_cos.comp hPhase)).add
      (continuous_const.mul (Real.continuous_sin.comp hPhase))
  have hF : Continuous F := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp
    hComponents
  have hCell : IsCompact (Icc (0 : Point) 1) := isCompact_Icc
  letI : IsFiniteMeasure cellMeasure := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hCell.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hCell.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable C (ae_restrict_of_forall_mem measurableSet_Icc hC)

example :
    ∃ A B : Point → Point,
      torusIntegral (fun x => A x ⬝ᵥ B x) = -1 ∧
      torusIntegral (fun x => B x ⬝ᵥ B x) = 2 * Real.pi ∧
      (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
        torusIntegral (fun x => B x ⬝ᵥ B x) := by
  let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
  let k := fun j => woltjerWaveVector (m j)
  obtain ⟨coeff, hTrans, hHelicity, hEnergy, _⟩ :=
    woltjer_torus_first_mode_prescribed_helicity (-1)
  let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (coeff j))
  let B := woltjerSynthesis k coeff
  have hA : MemLp (fun x => asVector (A x)) 2 cellMeasure := firstMode_memLp _ _
  have hB : MemLp (fun x => asVector (B x)) 2 cellMeasure := firstMode_memLp _ _
  have hOpp (j l : Unit) : m j ≠ -m l := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [m] at h0
  have hBound := woltjer_torus_l2_limit_helicity_bound (ι := fun _ => Unit)
    (fun _ => m) (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ => hOpp)
    (fun _ => coeff) (fun _ j => (hTrans j).1) (fun _ j => (hTrans j).2)
    A B (fun _ => A) (fun _ => B) (fun _ => rfl) (fun _ => rfl)
    hA hB (fun _ => hA) (fun _ => hB) tendsto_const_nhds tendsto_const_nhds
  refine ⟨A, B, hHelicity, ?_, hBound⟩
  simpa only [abs_neg, abs_one, mul_one] using hEnergy

end Coelestis.Plasma
