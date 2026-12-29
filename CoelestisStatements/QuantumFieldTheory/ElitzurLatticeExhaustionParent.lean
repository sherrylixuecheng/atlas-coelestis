import CoelestisStatements.QuantumFieldTheory.ElitzurLocalLogProbabilityParent

/-!
# QF-29 · General lattice exhaustions with exterior filling and boundary terms

Each coordinate has a finite lattice footprint. Finite volumes contain the
coordinates with footprints inside the volume. Arbitrary exterior values
fill the remaining coordinates. Every fixed finite window is eventually
inside the volume, so its local action is exactly intertwined. Uniform
tightness in each coordinate gives joint tightness. Boundary weights may
depend arbitrarily on coordinates whose footprints avoid the active interior.
QF-29.40–43. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

/-- The configurations in a finite volume use exactly the coordinates
whose lattice footprints lie entirely in that volume. -/
abbrev ExhaustionField {I C : Type*} (X : C → Type*) (foot : C → Finset I) (Λ : Finset I) :=
  (c : {c : C // foot c ⊆ Λ}) → X c.1

/-- Place a finite-volume field in the common product with arbitrary exterior values. -/
noncomputable def exhaustionFill {I C : Type*} {X : C → Type*}
    (foot : C → Finset I) (Λ : Finset I) (exterior : ∀ c, X c)
    (p : ExhaustionField X foot Λ) : ∀ c, X c :=
  fun c => if hc : foot c ⊆ Λ then p ⟨c, hc⟩ else exterior c

/-- The finite action applies the coordinatewise gauge equivalence at an
active interior site and is the identity before that site is interior. -/
noncomputable def exhaustionInteriorGauge {I C G : Type*} {X : C → Type*}
    [∀ c, MeasurableSpace (X c)]
    (foot : C → Finset I) (Λ interior : Finset I)
    (rot : I → G → (c : C) → X c ≃ᵐ X c) (x : I) (b : G) :
    ExhaustionField X foot Λ ≃ᵐ ExhaustionField X foot Λ :=
  if x ∈ interior then MeasurableEquiv.piCongrRight (fun c => rot x b c.1)
  else MeasurableEquiv.refl _

/-- The boundary variables whose footprints avoid the active interior. -/
abbrev ExhaustionBoundary {I C : Type*} (X : C → Type*)
    (foot : C → Finset I) (Λ interior : Finset I) :=
  (c : {c : {c : C // foot c ⊆ Λ} // Disjoint (foot c.1) interior}) → X c.1.1

/-- Read only the boundary variables disjoint from the active interior. -/
def exhaustionBoundaryRestrict {I C : Type*} {X : C → Type*}
    {foot : C → Finset I} {Λ interior : Finset I}
    (p : ExhaustionField X foot Λ) : ExhaustionBoundary X foot Λ interior :=
  fun c => p c.1

/-- Uniform tightness of all coordinate marginals implies tightness of the
joint laws on a countable product and compactness of their weak closure. -/
theorem countable_product_weak_compact_of_marginal_tight {C : Type*} [Countable C]
    {X : C → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, T2Space (X c)]
    [∀ c, SecondCountableTopology (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)]
    (states : ℕ → ProbabilityMeasure (∀ c, X c))
    (hMarginal : ∀ c, IsTightMeasureSet (range fun n =>
      (states n : Measure (∀ c, X c)).map (fun p => p c))) :
    IsTightMeasureSet (range fun n => (states n : Measure (∀ c, X c))) ∧
      IsCompact (closure (range states)) := by
  sorry

/-- When the interiors exhaust the sites, every fixed finite coordinate
window eventually intertwines with the full product gauge action. -/
theorem exhaustion_fill_eventually_intertwines {I C G : Type*} {X : C → Type*}
    [∀ c, MeasurableSpace (X c)] (foot : C → Finset I)
    (Λ interior : ℕ → Finset I) (hSub : ∀ n, interior n ⊆ Λ n)
    (hExhaust : ∀ x : I, ∀ᶠ n in atTop, x ∈ interior n)
    (exterior : ℕ → ∀ c, X c) (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (x : I) (window : Finset C) :
    ∀ᶠ n in atTop, ∀ (b : G) (p : ExhaustionField X foot (Λ n)),
      window.restrict (exhaustionFill foot (Λ n) (exterior n)
        (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b p)) =
      window.restrict (fun c => rot x b c (exhaustionFill foot (Λ n) (exterior n) p c)) := by
  sorry

/-- An arbitrary boundary log-weight on coordinates disjoint from the
interior is invariant under any active interior rotation. -/
theorem exhaustion_boundary_gauge_invariant {I C G : Type*} {X : C → Type*}
    [∀ c, MeasurableSpace (X c)] (foot : C → Finset I) (Λ interior : Finset I)
    (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (hLocal : ∀ x b c, x ∉ foot c → ∀ y : X c, rot x b c y = y)
    (boundary : ExhaustionBoundary X foot Λ interior → ℝ)
    (x : I) (b : G) (p : ExhaustionField X foot Λ) :
    boundary (exhaustionBoundaryRestrict (interior := interior)
      (exhaustionInteriorGauge foot Λ interior rot x b p)) =
    boundary (exhaustionBoundaryRestrict (interior := interior) p) := by
  sorry

/-- The finite log weight includes an arbitrary functional of the
boundary coordinates disjoint from the active interior. -/
def exhaustionLogWeight {I C : Type*} {X : C → Type*} {foot : C → Finset I}
    {Λ interior : Finset I} (bulk source : ExhaustionField X foot Λ → ℝ)
    (boundary : ExhaustionBoundary X foot Λ interior → ℝ)
    (p : ExhaustionField X foot Λ) : ℝ :=
  bulk p + source p + boundary (exhaustionBoundaryRestrict (interior := interior) p)

/-- Under an arbitrary lattice exhaustion with arbitrary exterior values,
coordinate tightness yields weak accumulation laws. Each is invariant at
every fixed local site and satisfies the integrable Haar cancellation rule. -/
theorem elitzur_lattice_exhaustion_weak_limit {I C G : Type*} [Countable C] [MeasurableSpace G]
    {X : C → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace.MetrizableSpace (X c)]
    [∀ c, SecondCountableTopology (X c)] [∀ c, MeasurableSpace (X c)] [∀ c, BorelSpace (X c)]
    (haar : Measure G) [IsProbabilityMeasure haar] (foot : C → Finset I)
    (Λ interior : ℕ → Finset I) (hSub : ∀ n, interior n ⊆ Λ n)
    (hExhaust : ∀ x : I, ∀ᶠ n in atTop, x ∈ interior n)
    (exterior : ℕ → ∀ c, X c) (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (hLocal : ∀ x b c, x ∉ foot c → ∀ y : X c, rot x b c y = y)
    (hCont : ∀ x b c, Continuous (rot x b c))
    (hAction : ∀ x c, Measurable (fun p : G × X c => rot x p.1 c p.2))
    (base : ∀ n, Measure (ExhaustionField X foot (Λ n))) [∀ n, IsProbabilityMeasure (base n)]
    (bulk source : ∀ n, ExhaustionField X foot (Λ n) → ℝ)
    (boundary : ∀ n, ExhaustionBoundary X foot (Λ n) (interior n) → ℝ)
    (hL : ∀ n, Measurable (exhaustionLogWeight (bulk n) (source n) (boundary n)))
    (hWeight : ∀ n, Integrable (fun p => Real.exp (exhaustionLogWeight (bulk n) (source n) (boundary n) p))
      (base n))
    (hReference : ∀ n x b, x ∈ interior n →
      MeasurePreserving (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b) (base n) (base n))
    (hBulk : ∀ n x b p, x ∈ interior n →
      bulk n (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b p) = bulk n p)
    (hSource : ∀ x b (ε : ℝ), 0 < ε →
      Tendsto (fun n => ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).real
        {p | ε ≤ |source n ((exhaustionInteriorGauge foot (Λ n) (interior n) rot x b).symm p) -
          source n p|}) atTop (𝓝 0))
    (hTight : ∀ c, IsTightMeasureSet (range fun n =>
      ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).map
        (fun p => exhaustionFill foot (Λ n) (exterior n) p c))) :
    ∃ states : ℕ → ProbabilityMeasure (∀ c, X c),
      (∀ n, (states n : Measure (∀ c, X c)) =
        ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).map
          (exhaustionFill foot (Λ n) (exterior n))) ∧
      IsTightMeasureSet (range fun n => (states n : Measure (∀ c, X c))) ∧
      (∃ (ω : ProbabilityMeasure (∀ c, X c)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (states ∘ φ) atTop (𝓝 ω)) ∧
      ∀ (ω : ProbabilityMeasure (∀ c, X c)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (states ∘ φ) atTop (𝓝 ω) →
        ∀ x : I,
          (∀ b, MeasurePreserving (fun p : ∀ c, X c => fun c => rot x b c (p c))
            (ω : Measure (∀ c, X c)) (ω : Measure (∀ c, X c))) ∧
          ∀ F : (∀ c, X c) → ℝ, Integrable F (ω : Measure (∀ c, X c)) →
            (∀ᵐ p ∂(ω : Measure (∀ c, X c)), (∫ b, F (fun c => rot x b c (p c)) ∂haar) = 0) →
            (∫ p, F p ∂(ω : Measure (∀ c, X c))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
