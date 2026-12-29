import CoelestisStatements.QuantumFieldTheory.ElitzurLatticeExhaustionParent
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# QF-29 · Compact U(1) Wilson fields on open square-lattice volumes

The links are nearest-neighbor edges of the integer square lattice. The
action sums only plaquettes wholly inside the finite volume. A small source
couples to the real parts of all retained links. Normalized circle Haar
reference measures, local plaquette cancellation, and the four-link
incidence bound give the hypotheses of the nonperiodic exhaustion theorem.
QF-29.44–47. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal Topology BigOperators

namespace Coelestis.QuantumFieldTheory

abbrev OpenU1Site := ℤ × ℤ

/-- Positive horizontal and vertical links, indexed by their tail and direction. -/
abbrev OpenU1Link := OpenU1Site × Bool

def openU1Step (d : Bool) : OpenU1Site := if d then (0, 1) else (1, 0)

def openU1Head (e : OpenU1Link) : OpenU1Site := e.1 + openU1Step e.2

def openU1Foot (e : OpenU1Link) : Finset OpenU1Site := {e.1, openU1Head e}

abbrev OpenU1Field (Λ : Finset OpenU1Site) :=
  ExhaustionField (fun _ : OpenU1Link => Circle) openU1Foot Λ

/-- The four vertices of a unit square with the specified lower-left corner. -/
def openU1FaceFoot (z : OpenU1Site) : Finset OpenU1Site :=
  {z, z + openU1Step false, z + openU1Step true, z + openU1Step false + openU1Step true}

/-- The ordered plaquette holonomy, with the same orientation convention as Wilson plaquettes. -/
noncomputable def openU1Plaquette {Λ : Finset OpenU1Site} (z : OpenU1Site)
    (hz : openU1FaceFoot z ⊆ Λ) (u : OpenU1Field Λ) : Circle :=
  u ⟨(z, false), by
    intro y hy
    apply hz
    simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
    tauto⟩ *
    (u ⟨(z + openU1Step false, true), by
      intro y hy
      apply hz
      simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
      tauto⟩ *
    ((u ⟨(z + openU1Step true, false), by
      intro y hy
      have hh : z + openU1Step true + openU1Step false = z + openU1Step false + openU1Step true := by abel
      apply hz
      simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton, hh] at hy
      simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
      tauto⟩)⁻¹ *
    (u ⟨(z, true), by
      intro y hy
      apply hz
      simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
      tauto⟩)⁻¹))

/-- The gauge phase field supported at a single site. -/
noncomputable def openU1SitePhase (x : OpenU1Site) (b : Circle) (y : OpenU1Site) : Circle :=
  if y = x then b else 1

/-- Multiply the link at the tail and by the inverse phase at the head. -/
noncomputable def openU1Gauge (x : OpenU1Site) (b : Circle) (e : OpenU1Link) :
    Circle ≃ᵐ Circle :=
  (MeasurableEquiv.mulLeft (openU1SitePhase x b e.1)).trans
    (MeasurableEquiv.mulRight (openU1SitePhase x b (openU1Head e))⁻¹)

/-- The open-boundary Wilson action includes only squares wholly in the region. -/
noncomputable def openU1WilsonLog (Λ : Finset OpenU1Site) (β : ℝ) (u : OpenU1Field Λ) : ℝ :=
  -β * ∑ z ∈ Λ, if hz : openU1FaceFoot z ⊆ Λ then 1 - (openU1Plaquette z hz u : ℂ).re else 0

/-- The finite set of links with both endpoints in the region. -/
@[instance_reducible] noncomputable def openU1LinkFintype (Λ : Finset OpenU1Site) :
    Fintype {e : OpenU1Link // openU1Foot e ⊆ Λ} :=
  Fintype.ofInjective (fun e => (⟨e.1.1, e.2 (by simp [openU1Foot])⟩, e.1.2) :
    {e : OpenU1Link // openU1Foot e ⊆ Λ} → (↥Λ × Bool))
    (fun e f h => Subtype.ext (Prod.ext (congrArg (fun p : ↥Λ × Bool => p.1.1) h) (congrArg (fun p : ↥Λ × Bool => p.2) h)))

/-- The unscaled extensive source sums the real link phases. -/
noncomputable def openU1LinkSource (Λ : Finset OpenU1Site) (u : OpenU1Field Λ) : ℝ :=
  let _ := openU1LinkFintype Λ
  ∑ e, (u e : ℂ).re

/-- The Haar probability on the entire compact circle. -/
noncomputable def openU1Haar : Measure Circle :=
  MeasureTheory.Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Circle)

/-- Independent Haar references on the finite retained links. -/
noncomputable def openU1Reference (Λ : Finset OpenU1Site) : Measure (OpenU1Field Λ) :=
  let _ := openU1LinkFintype Λ
  Measure.pi (fun _ : {e : OpenU1Link // openU1Foot e ⊆ Λ} => openU1Haar)

/-- The exact open Wilson law with an extensive source, using linkwise circle Haar. -/
noncomputable def openU1Gibbs (Λ : Finset OpenU1Site) (β h : ℝ) : Measure (OpenU1Field Λ) :=
  (openU1Reference Λ).tilted (fun u => openU1WilsonLog Λ β u + h * openU1LinkSource Λ u)

/-- The open-boundary Wilson log weight is invariant under every local rotation. -/
theorem open_u1_wilson_log_invariant (Λ : Finset OpenU1Site) (β : ℝ)
    (x : OpenU1Site) (b : Circle) (u : OpenU1Field Λ) :
    openU1WilsonLog Λ β (exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b u) =
      openU1WilsonLog Λ β u := by
  sorry

/-- Only the at most four incident links can change the source, by at
most two each. This bound is independent of the volume and boundary. -/
theorem open_u1_link_source_local_variation (Λ : Finset OpenU1Site)
    (x : OpenU1Site) (b : Circle) (u : OpenU1Field Λ) :
    |openU1LinkSource Λ (exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b u) -
      openU1LinkSource Λ u| ≤ 8 := by
  sorry

/-- Exact open-boundary Wilson Gibbs laws on a square-lattice exhaustion
have weak subsequences on bare links. Every weak accumulation preserves
all local U(1) rotations and satisfies the integrable Haar cancellation rule. -/
theorem open_u1_wilson_exhaustion_weak_limit
    (Λ : ℕ → Finset OpenU1Site) (hExhaust : ∀ x, ∀ᶠ n in atTop, x ∈ Λ n)
    (exterior : ℕ → OpenU1Link → Circle) (β h : ℕ → ℝ)
    (hSource : Tendsto h atTop (𝓝 0)) :
    ∃ states : ℕ → ProbabilityMeasure (OpenU1Link → Circle),
      (∀ n, (states n : Measure (OpenU1Link → Circle)) =
        (openU1Gibbs (Λ n) (β n) (h n)).map (exhaustionFill openU1Foot (Λ n) (exterior n))) ∧
      (∃ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (states ∘ φ) atTop (𝓝 ω)) ∧
      ∀ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (states ∘ φ) atTop (𝓝 ω) →
        ∀ x : OpenU1Site,
          (∀ b : Circle, MeasurePreserving
            (fun u : OpenU1Link → Circle => fun e => openU1Gauge x b e (u e))
            (ω : Measure (OpenU1Link → Circle)) (ω : Measure (OpenU1Link → Circle))) ∧
          ∀ F : (OpenU1Link → Circle) → ℝ, Integrable F (ω : Measure (OpenU1Link → Circle)) →
            (∀ᵐ u ∂(ω : Measure (OpenU1Link → Circle)),
              (∫ b, F (fun e => openU1Gauge x b e (u e)) ∂openU1Haar) = 0) →
            (∫ u, F u ∂(ω : Measure (OpenU1Link → Circle))) = 0 := by
  sorry

/-- At a single open link, invariance under all local gauge rotations forces
the Haar marginal and zero expectation of the complex link phase. -/
theorem open_u1_single_link_haar
    (μ : Measure (OpenU1Link → Circle)) [IsProbabilityMeasure μ]
    (hInv : ∀ x b, MeasurePreserving
      (fun u : OpenU1Link → Circle => fun e => openU1Gauge x b e (u e)) μ μ)
    (e : OpenU1Link) :
    μ.map (fun u => u e) = openU1Haar ∧ (∫ u, ((u e : Circle) : ℂ) ∂μ) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
