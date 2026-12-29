import Coelestis.QuantumFieldTheory.WignerMassiveScalarParent

/-!
# QF-02 · Matrix coefficients and Haar transport for irreducible fibers

An irreducible isometric fiber action separates vectors by matrix coefficients
against any one nonzero vector. Left multiplication of a Haar-distributed
group parameter and Fubini allow a fixed observation vector to use this
criterion almost everywhere. The fiber group need not have a countable set
of elements; continuity and positive measure on open sets are used instead.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

/-- A unitary fiber is irreducible when it has only trivial closed invariant
complex linear subspaces. -/
def wignerFiberIrreducible {H V : Type*} [Monoid H] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ρ : H →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∀ P : Submodule ℂ V, IsClosed (P : Set V) →
    (∀ (k : H) (v : V), v ∈ P → ρ k v ∈ P) → P = ⊥ ∨ P = ⊤

/-- Against a fixed nonzero observation vector, the coefficients of the
fiber orbit of a vector cannot all vanish unless that vector is zero. -/
theorem wigner_irreducible_fiber_coefficient_separates {H V : Type*}
    [Monoid H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (hIrred : wignerFiberIrreducible ρ)
    {u v : V} (hu : u ≠ 0) (hCoe : ∀ k : H, ⟪u, ρ k v⟫_ℂ = 0) : v = 0 := by
  let L (k : H) : V →L[ℂ] ℂ := (innerSL ℂ u).comp (ρ k).toContinuousLinearEquiv.toContinuousLinearMap
  let P : Submodule ℂ V := ⨅ k : H, LinearMap.ker (L k : V →ₗ[ℂ] ℂ)
  have hMem (w : V) : w ∈ P ↔ ∀ k : H, ⟪u, ρ k w⟫_ℂ = 0 := by
    simp only [P, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hSet : (P : Set V) = ⋂ k : H, {w | ⟪u, ρ k w⟫_ℂ = 0} := by
    ext w
    simp [hMem]
  have hClosed : IsClosed (P : Set V) := by
    rw [hSet]
    exact isClosed_iInter (fun k => isClosed_eq
      (continuous_const.inner (ρ k).continuous) continuous_const)
  have hPres (k : H) (w : V) (hw : w ∈ P) : ρ k w ∈ P := by
    apply (hMem _).mpr
    intro j
    have hj := (hMem w).mp hw (j * k)
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using hj
  rcases hIrred P hClosed hPres with hP | hP
  · simpa [hP] using (hMem v).mpr hCoe
  · have hU : u ∈ P := by rw [hP]; exact Submodule.mem_top
    have hSelf : ⟪u, u⟫_ℂ = 0 := by simpa using (hMem u).mp hU 1
    exact (hu (inner_self_eq_zero.mp hSelf)).elim

/-- Strong continuity of a family of linear isometric equivalences gives
continuity of evaluation on the product with the fiber. -/
theorem wigner_fiber_evaluation_continuous {H V : Type*}
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : H → V ≃ₗᵢ[ℂ] V) (hContinuous : ∀ v : V, Continuous fun k => ρ k v) :
    Continuous (fun z : H × V => ρ z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hHalf : 0 < ε / 2 := by positivity
  have hClose := (Metric.tendsto_nhds.mp (continuous_snd.tendsto z)) _ hHalf
  have hAct := (Metric.tendsto_nhds.mp (((hContinuous z.2).comp continuous_fst).tendsto z)) _ hHalf
  filter_upwards [hClose, hAct] with q hq hk
  change dist (ρ q.1 z.2) (ρ z.1 z.2) < ε / 2 at hk
  calc
    dist (ρ q.1 q.2) (ρ z.1 z.2) ≤
        dist (ρ q.1 q.2) (ρ q.1 z.2) + dist (ρ q.1 z.2) (ρ z.1 z.2) :=
      dist_triangle _ _ _
    _ = dist q.2 z.2 + dist (ρ q.1 z.2) (ρ z.1 z.2) := by rw [(ρ q.1).isometry.dist_eq]
    _ < ε := by linarith

/-- For a measurable vector on a group parameter, an almost-everywhere zero
coefficient against a fixed nonzero observer forces the vector to vanish
almost everywhere if left translates act through a strongly continuous
irreducible fiber. -/
theorem wigner_ae_vector_zero_of_haar_stabilizer_coefficients {G H V : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Monoid H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    (ν : Measure G) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (η : Measure H) [SigmaFinite η] [η.IsOpenPosMeasure]
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (hContinuous : ∀ v : V, Continuous fun k => ρ k v)
    (hIrred : wignerFiberIrreducible ρ)
    (j : H → G) (hj : Measurable j) (F : G → V) (hF : Measurable F)
    (hTranslate : ∀ (k : H) (g : G), F (j k * g) = ρ k (F g))
    (u : V) (hu : u ≠ 0) (hZero : ∀ᵐ g ∂ν, ⟪u, F g⟫_ℂ = 0) :
    F =ᵐ[ν] 0 := by
  have hEach (k : H) : ∀ᵐ g ∂ν, ⟪u, F (j k * g)⟫_ℂ = 0 :=
    (measurePreserving_mul_left ν (j k)).quasiMeasurePreserving.ae hZero
  have hMeas : Measurable (fun z : H × G => ⟪u, F (j z.1 * z.2)⟫_ℂ) :=
    measurable_const.inner (hF.comp ((hj.comp measurable_fst).mul measurable_snd))
  have hJoint : MeasurableSet {z : H × G | ⟪u, F (j z.1 * z.2)⟫_ℂ = 0} :=
    measurableSet_eq_fun hMeas measurable_const
  have hFub := (Measure.ae_ae_comm (μ := η) (ν := ν) hJoint).mp (Eventually.of_forall hEach)
  filter_upwards [hFub] with g hg
  have hCont : Continuous (fun k : H => ⟪u, ρ k (F g)⟫_ℂ) :=
    continuous_const.inner (hContinuous (F g))
  have hZero' : (fun k : H => ⟪u, ρ k (F g)⟫_ℂ) =ᵐ[η] 0 := by
    change ∀ᵐ k ∂η, ⟪u, ρ k (F g)⟫_ℂ = 0
    simpa only [hTranslate] using hg
  have hAll := Measure.eq_of_ae_eq hZero' hCont continuous_const
  exact wigner_irreducible_fiber_coefficient_separates ρ hIrred hu
    (fun k => congrFun hAll k)

end Coelestis.QuantumFieldTheory
