import LandauDamping.Base.MultiIndex
import LandauDamping.Limit.CauchyRepair.UniqClass
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FtEquiv
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TorusBox

/-!
# The physical moment-Sobolev class `H^k_ℓ(𝕋^d × ℝ^d)`

`cleanLD.tex`'s uniqueness statement is posed in a **physical-side** regularity class: a
`2π`-periodic-in-`x` function `u : 𝕋^d × ℝ^d → ℂ` lies in `H^k_ℓ` when every velocity moment
`v^α u` with `|α| ≤ ℓ` has `k` derivatives in `L²_{x,v}`.  Everything downstream of this file
(the analysis map, the competitor class, the competitor's equation) is stated against that
class, so this module fixes it once and supplies the four facts the later layers spend:

* `physProdMeasure` — the reference measure `L²_{x,v}(Q_d × ℝ^d)`, i.e. the box measure of the
  position cube `(0, 2π]^d` (total mass `(2π)^d`) tensored with velocity Lebesgue measure.
  It is *definitionally* `AnalysisBase`'s `boxCylinderMeasure d d`; the abbreviation exists only
  so the physical layer names its own reference measure once.
* `MemPhysHkEll K L u` — the class itself, at free integer orders `K, L` (GATE U1-c).
* `physHkEllNorm K L u` — the source's displayed finite quantity, together with the
  single-summand bound `eLpNorm_le_physHkEllNorm` that every later estimate actually consumes.
* `memPhysHkEll_mono` — monotonicity in both orders.  This is what makes the *free* binders
  `K, L` usable: a downstream class field is proved once at the floors `physClassFloorK`,
  `physClassFloorL` and transported up to the caller's `K, L` through it.

The floors themselves are named `def`s (`AGENTS.md`: every constant is a named `def`), tied to
the ε-limit layer's own order bookkeeping by `physClassFloorK_eq_pmid`.  Downstream hypotheses
always read `physClassFloorK d ≤ K`, never `K = 5 * d + 6`.

## Regime

Every statement here is for **every** dimension `d` and **every** pair of orders `K, L : ℕ`
(no admissibility floor is imposed at this layer — the floors are only *named* here), on the
box `Q_d = (0, 2π]^d` times the full velocity space `ℝ^d`.  Nothing in this module mentions
the Vlasov equation, a field, or Landau damping.

## Fidelity

`MemPhysHkEll` carries a continuity conjunct the source's `H^k_ℓ` does not; see its docstring
and the `alignment:` row on the module page.  Register entries: `PROM-R10-phys-hkell`
(this whole module is a promotion candidate to `AnalysisBase`) and
`MATH-R10-physical-class-order`.
-/

open CylinderFourier Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

namespace LandauDamping.Limit

/-! ## The reference measure on `Q_d × ℝ^d` -/

/-- **The source's `L²_{x,v}(Q_d × ℝ^d)` reference measure**: the box measure of the position
cube `Q_d = (0, 2π]^d` — restricted Lebesgue measure, of total mass `(2π)^d` — tensored with
Lebesgue measure in velocity.

This is `AnalysisBase`'s `CylinderFourier.Internal.TorusBox.boxCylinderMeasure d d` at equal
position and velocity dimensions; the abbreviation is reuse, not a second encoding, and
`physProdMeasure_def` unfolds it to the product. -/
noncomputable def physProdMeasure (d : ℕ) : Measure (X d × EuclideanSpace ℝ (Fin d)) :=
  CylinderFourier.Internal.TorusBox.boxCylinderMeasure d d

@[simp]
theorem physProdMeasure_def (d : ℕ) :
    physProdMeasure d
      = (CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- The reuse certificate: the physical reference measure *is* `AnalysisBase`'s
source-coordinate cylinder measure at `n = d`. -/
theorem physProdMeasure_eq_boxCylinderMeasure (d : ℕ) :
    physProdMeasure d = CylinderFourier.Internal.TorusBox.boxCylinderMeasure d d := rfl

instance instSigmaFinitePhysProdMeasure (d : ℕ) : SigmaFinite (physProdMeasure d) := by
  rw [physProdMeasure]; infer_instance

/-! ## Periodicity: boundedness of a continuous periodic function on the cover -/

/-- A continuous `2π`-periodic function on the Euclidean cover `X d` is bounded: periodicity
moves every point into the compact box `[0, 2π]^d`, where continuity gives the bound.  The
constant is bound **before** the point (`AGENTS.md`: constants uniform-by-type).

The periodicity notion is the repo's standing `PeriodicBox.PeriodicX2pi` — the one that factors
through `CylinderFourier.Internal.TorusBox.boxToTorus` — not a second copy. -/
theorem exists_norm_bound_of_continuous_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : X d → F} (hc : Continuous f) (hp : PeriodicX2pi f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X d, ‖f x‖ ≤ C := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the closed fundamental cube, compact by Tychonoff on a finite index set
  set S : Set (X d) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) (2 * Real.pi)) with hS
  have hSc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  -- the lattice translation that lands `x` in the cube
  set m : LatticeVec d := fun i => -⌊x i / (2 * Real.pi)⌋ with hm
  have hcoord : ∀ i : Fin d,
      (x + twoPiShift m) i = 2 * Real.pi * Int.fract (x i / (2 * Real.pi)) := by
    intro i
    have hcancel : 2 * Real.pi * (x i / (2 * Real.pi)) = x i := by
      field_simp
    have hx : (x + twoPiShift m) i
        = x i - 2 * Real.pi * ((⌊x i / (2 * Real.pi)⌋ : ℤ) : ℝ) := by
      have hpt : (x + twoPiShift m) i = x i + 2 * Real.pi * ((m i : ℤ) : ℝ) := rfl
      rw [hpt, hm]
      push_cast
      ring
    rw [hx, Int.fract, mul_sub, hcancel]
  have hmem : x + twoPiShift m ∈ S := by
    rw [hS]
    intro i _
    rw [hcoord i]
    constructor
    · have := Int.fract_nonneg (x i / (2 * Real.pi))
      positivity
    · have hlt : Int.fract (x i / (2 * Real.pi)) < 1 := Int.fract_lt_one _
      nlinarith [h2pi]
  have hval : f (x + twoPiShift m) = f x := hp m x
  calc ‖f x‖ = ‖f (x + twoPiShift m)‖ := by rw [hval]
    _ ≤ C := hC _ hmem
    _ ≤ max C 0 := le_max_left _ _

/-! ## Velocity moments -/

/-- `v^α u` of the source's displayed class, as a function on the product `Q_d × ℝ^d`. -/
noncomputable def physMoment {d : ℕ} (α : Fin d → ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    X d × EuclideanSpace ℝ (Fin d) → ℂ :=
  fun p => CylinderFourier.velMonomial α p.2 * u p.1 p.2

theorem physMoment_apply {d : ℕ} (α : Fin d → ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    physMoment α u p = CylinderFourier.velMonomial α p.2 * u p.1 p.2 := rfl

/-- The zeroth moment is the joint function itself: `v^0 = 1`. -/
theorem physMoment_zero {d : ℕ} (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physMoment (0 : Fin d → ℕ) u = fun p => u p.1 p.2 := by
  funext p
  have hmon : CylinderFourier.velMonomial (0 : Fin d → ℕ) p.2 = 1 := by
    unfold CylinderFourier.velMonomial
    refine Finset.prod_eq_one ?_
    intro j _
    simp
  rw [physMoment_apply, hmon, one_mul]

/-! ## The class -/

/-- **The source's physical regularity class `H^k_ℓ(𝕋^d × ℝ^d)`** at orders `K` (derivatives)
and `L` (velocity moments): the joint function `(x, v) ↦ u x v` is `C^K`, and every velocity
moment `v^α u` with `|α| ≤ L` has all its derivatives of order `≤ K` in `L²` of the reference
measure `physProdMeasure d`.

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`.

**Faithfulness: weaker:** the uniqueness class additionally requires `K` continuous
derivatives, where `cleanLD.tex`'s `H^k_ℓ` asks only for `K` weak ones; the source's own
classical-solution definition already requires `C¹_{t,x,v}`, and the analysis layers integrate
by parts in `v`. -/
def MemPhysHkEll {d : ℕ} (K L : ℕ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
    ∧ ∀ α ∈ multiIndexLeDeg d L, ∀ j ≤ K,
        MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)

theorem MemPhysHkEll.contDiff {d : ℕ} {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : MemPhysHkEll K L u) :
    ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := h.1

theorem MemPhysHkEll.memLp {d : ℕ} {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : MemPhysHkEll K L u) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d L) {j : ℕ}
    (hj : j ≤ K) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d) := h.2 α hα j hj

/-! ## The norm -/

/-- **The source's displayed finite quantity** `∑_{|α| ≤ L} ‖v^α u‖_{H^K_{x,v}}`, realized as
the double sum of the `L²` norms of all derivatives of order `≤ K` of all moments of order
`≤ L`, on `Q_d × ℝ^d`.

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`.

**Faithfulness: exact** (the source's displayed finite quantity; the `toReal` is junk-free only
alongside `MemPhysHkEll`, which is why `eLpNorm_ne_top_of_memPhysHkEll` is stated beside it
rather than relied on silently). -/
noncomputable def physHkEllNorm {d : ℕ} (K L : ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d L, ∑ j ∈ Finset.range (K + 1),
    (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)).toReal

theorem physHkEllNorm_nonneg {d : ℕ} (K L : ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : 0 ≤ physHkEllNorm K L u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Each summand of `physHkEllNorm` is finite for a member of the class — this is the statement
that makes the `toReal` in `physHkEllNorm` junk-free. -/
theorem eLpNorm_ne_top_of_memPhysHkEll {d : ℕ} {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (h : MemPhysHkEll K L u)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d L) {j : ℕ} (hj : j ≤ K) :
    eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d) ≠ ⊤ :=
  (h.memLp hα hj).eLpNorm_ne_top

/-- **The form every later estimate spends**: a single moment/derivative `L²` norm is at most
the whole `H^K_L` norm.  This is why `physHkEllNorm` exists as a single real number.

The class membership is carried as a hypothesis even though the inequality between the
`toReal`s holds without it: without `MemPhysHkEll` the left-hand side may be the junk value
`(⊤ : ℝ≥0∞).toReal = 0`, so the bound would be vacuous rather than informative
(`eLpNorm_ne_top_of_memPhysHkEll` is the statement that rules that out). -/
theorem eLpNorm_le_physHkEllNorm {d : ℕ} {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (_h : MemPhysHkEll K L u)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d L) {j : ℕ} (hj : j ≤ K) :
    (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)).toReal
      ≤ physHkEllNorm K L u := by
  classical
  have hjmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hstep1 :
      (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)).toReal
        ≤ ∑ i ∈ Finset.range (K + 1),
            (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ i (physMoment α u) p) 2 (physProdMeasure d)).toReal :=
    Finset.single_le_sum
      (f := fun i : ℕ =>
        (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ i (physMoment α u) p) 2 (physProdMeasure d)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hjmem
  have hstep2 :
      (∑ i ∈ Finset.range (K + 1),
          (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ i (physMoment α u) p) 2 (physProdMeasure d)).toReal)
        ≤ physHkEllNorm K L u :=
    Finset.single_le_sum
      (f := fun β : Fin d → ℕ => ∑ i ∈ Finset.range (K + 1),
        (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ i (physMoment β u) p) 2 (physProdMeasure d)).toReal)
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hα
  exact hstep1.trans hstep2

/-! ## Monotonicity in the orders -/

/-- **The lemma that makes GATE U1-c's free binders `K, L` usable.**  Every downstream class
field is proved at the floors `physClassFloorK`, `physClassFloorL` and transported up to the
caller's `K, L` through this monotonicity. -/
theorem memPhysHkEll_mono {d : ℕ} {K K' L L' : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : K' ≤ K) (hL : L' ≤ L) (h : MemPhysHkEll K L u) : MemPhysHkEll K' L' u := by
  refine ⟨h.contDiff.of_le ?_, ?_⟩
  · exact_mod_cast Nat.cast_le.mpr hK
  · intro α hα j hj
    have hα' : α ∈ multiIndexLeDeg d L := by
      rw [mem_multiIndexLeDeg] at hα ⊢
      omega
    exact h.memLp hα' (hj.trans hK)

/-! ## The order floors -/

/-- The `K`-floor of the physical uniqueness class: `pmidOf (uniqSigma q₀ d) d` at the public
`q₀ = (d : ℝ) + 1`, i.e. `5d + 6`.  Downstream hypotheses read `physClassFloorK d ≤ K`. -/
def physClassFloorK (d : ℕ) : ℕ := 5 * d + 6

/-- The `L`-floor of the physical uniqueness class: `2d + 4`.  Downstream hypotheses read
`physClassFloorL d ≤ L`. -/
def physClassFloorL (d : ℕ) : ℕ := 2 * d + 4

/-- The `K`-floor is exactly the ε-limit layer's enlarged data order `p_mid` at the uniqueness
threshold `σ_𝒰 = uniqSigma ((d : ℝ) + 1) d`.  This is what ties the named constant to the
mathematics rather than to a numeral. -/
theorem physClassFloorK_eq_pmid (d : ℕ) :
    (physClassFloorK d : ℝ) = pmidOf (uniqSigma ((d : ℝ) + 1) d) d := by
  unfold physClassFloorK pmidOf uniqSigma
  push_cast
  ring

theorem physClassFloorK_pos (d : ℕ) : 0 < physClassFloorK d := by
  unfold physClassFloorK; omega

theorem physClassFloorL_pos (d : ℕ) : 0 < physClassFloorL d := by
  unfold physClassFloorL; omega

theorem lt_physClassFloorK (d : ℕ) : d < physClassFloorK d := by
  unfold physClassFloorK; omega

theorem lt_physClassFloorL (d : ℕ) : d < physClassFloorL d := by
  unfold physClassFloorL; omega

end LandauDamping.Limit
