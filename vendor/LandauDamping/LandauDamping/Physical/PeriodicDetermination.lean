import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Modulation
import LandauDamping.Physical.BoxTranslation

/-!
# A continuous `2π`-periodic function is determined a.e. on the box

Two continuous `2π`-periodic functions on `ℝ^d` that agree **almost everywhere on the box**
`Q_d = (0, 2π]^d` agree **everywhere on `ℝ^d`**.  Nothing about Landau damping enters; this is the
elementary fact that turns an almost-everywhere position statement into a pointwise one, which is
what `Limit.ae_profileReconstruction_physCoeff_of_memPhysHkEll` needs at the point of use.

## The three steps

1. The disagreement set is open, and its intersection with the box is null, so its intersection
   with the box's **interior** `(0, 2π)^d` is an open null set, hence empty — Lebesgue measure on
   `ℝ^d` is open-positive.
2. The agreement set is closed, so it contains the closure `[0, 2π]^d` of that interior.
3. The box tiles: every `z ∈ ℝ^d` has a lattice shift into `(0, 2π]^d ⊆ [0, 2π]^d`, by
   `1 - ⌈z_i/(2π)⌉` in each coordinate.  Periodicity finishes.

## Regime

Every `d`; every pair of continuous `2π`-periodic complex-valued functions.  No integrability, no
summability, no decay.

## Fidelity

Helper; no source label.  **This module is general-purpose and belongs in
`AnalysisBase.Geometry.PeriodicBox`, not in the paper layer** — the register entry
`MATH-R10-periodic-determination-placement` records the move and its trigger.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The box tiles `ℝ^d` -/

/-- **Every point has a lattice shift into the box.**  `Q_d = (0, 2π]^d` is half-open in the
direction that makes it a fundamental domain, so the shift is `1 - ⌈z_i/(2π)⌉` coordinatewise and
the two inequalities are `Int.le_ceil` and `Int.ceil_lt_add_one`.

Regime: every `d`, every `z`. -/
theorem exists_twoPiShift_mem_sourceBox (z : X d) :
    ∃ m : LatticeVec d, z + twoPiShift m ∈ CylinderFourier.Internal.TorusBox.sourceBox d := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun i => 1 - ⌈z i / (2 * Real.pi)⌉, ?_⟩
  rw [CylinderFourier.Internal.TorusBox.sourceBox]
  refine Set.mem_univ_pi.mpr fun i => ?_
  have hc1 : z i / (2 * Real.pi) ≤ ((⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hc2 : ((⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ) < z i / (2 * Real.pi) + 1 :=
    Int.ceil_lt_add_one _
  have hval : (z + twoPiShift (fun i => 1 - ⌈z i / (2 * Real.pi)⌉ : LatticeVec d)) i
      = z i + 2 * Real.pi * (1 - ((⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ)) := by
    show z i + (2 * Real.pi) * (((1 - ⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ))
      = z i + 2 * Real.pi * (1 - ((⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ))
    push_cast
    ring
  rw [hval]
  have ha : z i ≤ ((⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ) * (2 * Real.pi) :=
    (div_le_iff₀ hpi).mp hc1
  have hb : (((⌈z i / (2 * Real.pi)⌉ : ℤ) : ℝ) - 1) * (2 * Real.pi) < z i :=
    (lt_div_iff₀ hpi).mp (by linarith)
  constructor
  · nlinarith [hb]
  · nlinarith [ha]

/-! ## The determination -/

/-- **A continuous `2π`-periodic function is determined by its values almost everywhere on the
box.**

Regime: every `d`, every pair of continuous `2π`-periodic functions, every `z`. -/
theorem eq_of_ae_boxMeasure_of_continuous_of_periodic {w w' : X d → ℂ}
    (hcont : Continuous w) (hcont' : Continuous w')
    (hper : PeriodicX2pi w) (hper' : PeriodicX2pi w')
    (hae : ∀ᵐ z ∂(CylinderFourier.Internal.TorusBox.boxMeasure d), w z = w' z)
    (z : X d) : w z = w' z := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- (1) the disagreement set is open and null on the box
  have hopen : IsOpen {y : X d | w y ≠ w' y} := isOpen_ne_fun hcont hcont'
  have hnull : (volume : Measure (X d))
      ({y : X d | w y ≠ w' y} ∩ CylinderFourier.Internal.TorusBox.sourceBox d) = 0 := by
    have hrestr : ((volume : Measure (X d)).restrict
        (CylinderFourier.Internal.TorusBox.sourceBox d)) {y : X d | w y ≠ w' y} = 0 := hae
    rwa [Measure.restrict_apply hopen.measurableSet] at hrestr
  -- (2) it is empty on the box's interior
  have hint : Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) (2 * Real.pi))
      ⊆ {y : X d | w y = w' y} := by
    intro y hy
    by_contra hne
    have hsub : {y : X d | w y ≠ w' y}
        ∩ Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) (2 * Real.pi))
        ⊆ {y : X d | w y ≠ w' y} ∩ CylinderFourier.Internal.TorusBox.sourceBox d := by
      intro q hq
      refine ⟨hq.1, ?_⟩
      rw [CylinderFourier.Internal.TorusBox.sourceBox]
      exact Set.mem_univ_pi.mpr fun i =>
        Set.Ioo_subset_Ioc_self (Set.mem_univ_pi.mp hq.2 i)
    have hopen2 : IsOpen ({y : X d | w y ≠ w' y}
        ∩ Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      hopen.inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    have hne2 : ({y : X d | w y ≠ w' y}
        ∩ Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) (2 * Real.pi))).Nonempty :=
      ⟨y, hne, hy⟩
    have hpos := hopen2.measure_pos (volume : Measure (X d)) hne2
    have hz : (volume : Measure (X d)) ({y : X d | w y ≠ w' y}
        ∩ Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) (2 * Real.pi))) = 0 :=
      measure_mono_null hsub hnull
    rw [hz] at hpos
    exact lt_irrefl 0 hpos
  -- (3) hence on the closed box, by continuity
  have hclosed : IsClosed {y : X d | w y = w' y} := isClosed_eq hcont hcont'
  have hbox : CylinderFourier.Internal.TorusBox.sourceBox d ⊆ {y : X d | w y = w' y} := by
    have hcl : closure (Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) (2 * Real.pi)))
        ⊆ {y : X d | w y = w' y} := hclosed.closure_subset_iff.mpr hint
    intro q hq
    refine hcl ?_
    rw [closure_pi_set]
    refine Set.mem_univ_pi.mpr fun i => ?_
    rw [closure_Ioo (ne_of_lt hpi)]
    rw [CylinderFourier.Internal.TorusBox.sourceBox] at hq
    exact Set.Ioc_subset_Icc_self (Set.mem_univ_pi.mp hq i)
  -- (4) and everywhere, by periodicity
  obtain ⟨m, hm⟩ := exists_twoPiShift_mem_sourceBox z
  have hval : w (z + twoPiShift m) = w' (z + twoPiShift m) := hbox hm
  rwa [hper m z, hper' m z] at hval

/-! ## The reconstruction is periodic -/

/-- **`Limit.profileReconstruction` is `2π`-periodic in the profile position**, unconditionally:
it is a lattice series in `PeriodicSynthesis.fourierMode`, and every mode is periodic, so the
summand is periodic term by term and the `tsum` follows — at a non-summable field too, both sides
being the junk value.

Regime: every `d`, every coefficient field, every velocity. -/
theorem periodicX2pi_profileReconstruction (b : MixedCoeffField d d)
    (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi fun z : X d => profileReconstruction b z v := by
  intro m z
  have hlat : latticeProfile b (z + twoPiShift m) = latticeProfile b z := by
    funext eta
    rw [latticeProfile_def, latticeProfile_def]
    refine tsum_congr fun k => ?_
    rw [fourierMode_eq_latticeChar, fourierMode_eq_latticeChar, periodicX2pi_latticeChar k m z]
  show profileReconstruction b (z + twoPiShift m) v = profileReconstruction b z v
  rw [profileReconstruction_def, profileReconstruction_def, hlat]

end

end Limit

end LandauDamping
