import CoelestisStatements.QuantumFieldTheory.WeinbergWittenDoublePacketParent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# QF-22 · Time independence of an integrated Ward commutator

A regular state-valued local continuity equation gives a balance on
finite Cartesian cubes. Uniform inverse-cubic decay of the normal flux
bounds the cube balance by a quantity vanishing as the cubes exhaust
space. The resulting conservation transports a separately normalized
Ward commutator to the observation time of a weak-vacuum cutoff.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Set Filter
open scoped BigOperators Topology InnerProductSpace

local notation "R3" => (Fin 3 → ℝ)

/-- A classical Hilbert-space-valued continuity equation with spatially
integrable endpoint densities and uniformly decaying normal flux
conserves the whole-space integral between the two endpoints. -/
theorem weinberg_witten_integral_commutator_time_independent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (d : ℝ → R3 → H) (F : ℝ → R3 → Fin 3 → H)
    (hd : ContDiff ℝ 1 (Function.uncurry d))
    (hF : ∀ τ, Differentiable ℝ (F τ))
    (hLocal : ∀ τ x, fderiv ℝ (fun v => d v x) τ 1 +
      (∑ j, fderiv ℝ (F τ) x (Pi.single j 1) j) = 0)
    (s t : ℝ) (hs : Integrable (d s)) (ht : Integrable (d t))
    (K : ℝ) (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| →
      ‖F τ x j‖ ≤ K / |x j| ^ 3) :
    (∫ x, d t x) = ∫ x, d s x := by
  sorry

/-- The Ward normalization of a regular current commutator can be
specified at one reference time. Local continuity and vanishing spatial
boundary flux transport it to the time used for the cutoff readout. -/
theorem weinberg_witten_cutoff_of_conserved_ward_commutator
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (l : Filter I) [l.IsCountablyGenerated]
    (vacuum : H) (create : H →L[ℂ] H) (J : ℝ → R3 → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (F : ℝ → R3 → Fin 3 → H)
    (hSmooth : ContDiff ℝ 1 (fun y : ℝ × R3 =>
      J y.1 y.2 (create vacuum) - create (J y.1 y.2 vacuum)))
    (hF : ∀ τ, Differentiable ℝ (F τ))
    (hLocal : ∀ τ x, fderiv ℝ (fun v =>
      J v x (create vacuum) - create (J v x vacuum)) τ 1 +
      (∑ j, fderiv ℝ (F τ) x (Pi.single j 1) j) = 0)
    (s t : ℝ)
    (hs : Integrable (fun x => J s x (create vacuum) - create (J s x vacuum)))
    (ht : Integrable (fun x => J t x (create vacuum) - create (J t x vacuum)))
    (hReference : (∫ x, J s x (create vacuum) - create (J s x vacuum)) =
      Gen (create vacuum) - create (Gen vacuum))
    (K : ℝ) (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| →
      ‖F τ x j‖ ≤ K / |x j| ^ 3)
    (w : I → R3 → ℂ)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (w i) volume)
    (hBound : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖w i x‖ ≤ 1)
    (hPoint : ∀ᵐ x ∂volume, Tendsto (fun i => w i x) l (𝓝 1))
    (hIntegrable : ∀ᶠ i in l, Integrable (fun x => w i x • J t x (create vacuum)) ∧
      Integrable (fun x => w i x • J t x vacuum))
    (hWeak : Tendsto (fun i => ⟪create vacuum, create (∫ x, w i x • J t x vacuum)⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J t x (create vacuum)⟫_ℂ) l
      (𝓝 ⟪create vacuum, Gen (create vacuum)⟫_ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory
