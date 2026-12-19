import Coelestis.QuantumFieldTheory.RootedTreeGauge

/-!
# QF-27 · Exact finite graph Haar gauge slice

Fix a finite ordered rooted tree and add arbitrary off-tree links with
specified endpoints. The rooted gauge determined by the tree links
transports each extra link by a left and a right multiplication.
These translations preserve the product of normalized two-sided Haar
measures for every tree configuration. Joint measurability of group
multiplication and measurability of inversion make the transport
measurable in both tree and off-tree links. Consequently the
transported extra links retain their original distribution, and the
Bochner integral of a measurable invariant observable agrees with its
integral on the identity-tree slice. This gives the finite graph
measure step of gauge fixing. General transverse slices and ghost
integration are outside its scope.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

variable {G : Type*} [Group G] {k : ℕ} {ι : Type*}

/-- Extend tree links past the finite vertex set by the identity. -/
def finiteTreeLinks (U : Fin k → G) (j : ℕ) : G :=
  if hj : j < k then U ⟨j, hj⟩ else 1

/-- The usual ordered-tree recursion applied to the finite links. -/
def finiteTreeGauge (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j) (U : Fin k → G) :
    ℕ → G :=
  basedTreeGauge parent hParent (finiteTreeLinks U)

/-- Gauge-transform the off-tree link variables using the gauge prescribed
by the tree coordinates. -/
def finiteTreeTransport (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j)
    (head tail : ι → Fin (k + 1)) (U : Fin k → G) (X : ι → G) : ι → G :=
  fun e => finiteTreeGauge parent hParent U (head e) * X e *
    (finiteTreeGauge parent hParent U (tail e))⁻¹

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

private theorem measurable_finite_tree_gauge (parent : ℕ → ℕ)
    (hParent : ∀ j, parent j ≤ j) (v : ℕ) :
    Measurable (fun U : Fin k → G => finiteTreeGauge parent hParent U v) := by
  have hlink (j : ℕ) : Measurable (fun U : Fin k → G => finiteTreeLinks U j) := by
    by_cases hj : j < k
    · simpa [finiteTreeLinks, hj] using
        (measurable_pi_apply (X := fun _ : Fin k => G) ⟨j, hj⟩)
    · simp [finiteTreeLinks, hj]
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    cases v with
    | zero => simp [finiteTreeGauge, basedTreeGauge]
    | succ j =>
      have h := (ih (parent j) (Nat.lt_succ_of_le (hParent j))).mul (hlink j).inv
      simp only [finiteTreeGauge, basedTreeGauge] at h ⊢
      exact h

/-- The transported links and the original tree links have product Haar
law, so the transported links are independent of the tree variables. -/
theorem finite_tree_transport_measure_preserving [Fintype ι] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j) (head tail : ι → Fin (k + 1)) :
    let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
    let μX : Measure (ι → G) := Measure.pi fun _ => ν
    MeasurePreserving (fun p : (Fin k → G) × (ι → G) =>
      (p.1, finiteTreeTransport parent hParent head tail p.1 p.2))
      (μT.prod μX) (μT.prod μX) := by
  dsimp only
  let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
  let μX : Measure (ι → G) := Measure.pi fun _ => ν
  apply (MeasurePreserving.id μT).skew_product (g := finiteTreeTransport parent hParent head tail)
  · apply Measurable.of_eval
    intro e
    exact (((measurable_finite_tree_gauge parent hParent (head e)).comp measurable_fst).mul
      ((measurable_pi_apply (X := fun _ : ι => G) e).comp measurable_snd)).mul
      (((measurable_finite_tree_gauge parent hParent (tail e)).comp measurable_fst).inv)
  · apply Filter.Eventually.of_forall
    intro U
    let a (e : ι) := finiteTreeGauge parent hParent U (head e)
    let b (e : ι) := (finiteTreeGauge parent hParent U (tail e))⁻¹
    have hL : MeasurePreserving (fun X : ι → G => a * X) μX μX :=
      measurePreserving_mul_left μX a
    have hR : MeasurePreserving (fun X : ι → G => X * b) μX μX :=
      measurePreserving_mul_right μX b
    exact (hR.comp hL).map_eq

/-- A gauge-invariant expectation can be integrated on the identity-tree
slice with the original normalized product Haar measure on off-tree links. -/
theorem finite_tree_haar_slice [Fintype ι] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j) (head tail : ι → Fin (k + 1))
    (F : (Fin k → G) × (ι → G) → ℝ) (hF : Measurable F)
    (hInvariant : ∀ (U : Fin k → G) (X : ι → G) (g : ℕ → G), g 0 = 1 →
      F ((fun j : Fin k => g (j.val + 1) * U j * (g (parent j))⁻¹),
        fun e => g (head e) * X e * (g (tail e))⁻¹) = F (U, X)) :
    let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
    let μX : Measure (ι → G) := Measure.pi fun _ => ν
    (∫ p, F p ∂(μT.prod μX)) = ∫ X, F (1, X) ∂μX := by
  dsimp only
  let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
  let μX : Measure (ι → G) := Measure.pi fun _ => ν
  let q (p : (Fin k → G) × (ι → G)) :=
    finiteTreeTransport parent hParent head tail p.1 p.2
  have hq : MeasurePreserving q (μT.prod μX) μX :=
    (measurePreserving_snd : MeasurePreserving Prod.snd (μT.prod μX) μX).comp
      (finite_tree_transport_measure_preserving ν parent hParent head tail)
  have hSlice (p : (Fin k → G) × (ι → G)) : F p = F (1, q p) := by
    let g := finiteTreeGauge parent hParent p.1
    have hf := basedTreeGauge_fixes parent hParent (finiteTreeLinks p.1)
    have he : (fun j : Fin k => g (j.val + 1) * p.1 j * (g (parent j))⁻¹) = 1 := by
      funext j
      simpa [treeGaugeLink, g, finiteTreeGauge, finiteTreeLinks, j.isLt] using hf.2 j.val
    have h := hInvariant p.1 p.2 g hf.1
    rw [he] at h
    exact h.symm
  calc
    (∫ p, F p ∂(μT.prod μX)) = ∫ p, F (1, q p) ∂(μT.prod μX) :=
      integral_congr_ae (Filter.Eventually.of_forall hSlice)
    _ = ∫ X, F (1, X) ∂μX := by
      have hM : Measurable (fun X : ι → G => F (1, X)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have h := integral_map hq.measurable.aemeasurable
        (hM.aestronglyMeasurable (μ := Measure.map q (μT.prod μX)))
      rw [hq.map_eq] at h
      exact h.symm

end Coelestis.QuantumFieldTheory
