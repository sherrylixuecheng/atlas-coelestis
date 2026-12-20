import CoelestisStatements.AdvancedQuantum.LandauTorusFluxMultiplicity
import CoelestisStatements.AdvancedQuantum.LandauTorusUnfoldedBasis
import Mathlib

/-!
# QA-19 · Finite magnetic-torus parent theorem

This follows the human Landau-level proof by separating the flux-residue Fourier
matching from the one-dimensional oscillator decomposition.  The finite torus
model has one coefficient degree of freedom per flux quantum, and the unfolded
oscillator modes give an orthonormal complete basis in every residue copy.
The physical differential-operator domain is represented by the explicit
Plancherel hypothesis used by the unfolded basis theorem.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension
open MeasureTheory
open scoped ENNReal FourierTransform Function InnerProductSpace

/-- Parent-level finite torus statement assembled from flux counting and the
unfolded oscillator basis. -/
theorem landau_torus_finite_parent
    (N : ℕ) [NeZero N] (Q : HarmonicOscillator)
    (plancherel : ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 →
      eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume) :
    Module.finrank ℂ (landauTorusCoefficients N) = N ∧
      Orthonormal ℂ (landauUnfoldedMode N Q) ∧
      (Submodule.span ℂ (Set.range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ := by
  refine ⟨landau_torus_flux_multiplicity N, ?_, ?_⟩
  · exact landau_unfolded_modes_orthonormal N Q
  · exact landau_unfolded_modes_complete N Q plancherel

 /-- Conditional physical spectral bridge. The operator-domain and torus
 Fourier-synthesis content is explicit in the hypotheses. This gives density
 and the spectral synthesis identity on finite mode combinations, without any
 claim of self-adjointness or a complete operator spectrum. -/
 theorem landau_torus_physical_spectral_bridge
     (N : ℕ) [NeZero N] (Q : HarmonicOscillator)
     (plancherel : ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 →
       eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume)
     (T : PiLp 2 (fun _ : Fin N => HilbertSpace) →ₗ[ℂ]
       PiLp 2 (fun _ : Fin N => HilbertSpace))
     (energy : Fin N × ℕ → ℝ)
     (hmode : ∀ i, T (landauUnfoldedMode N Q i) =
       (energy i : ℂ) • landauUnfoldedMode N Q i) :
     (Submodule.span ℂ (Set.range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ ∧
       (∀ (s : Finset (Fin N × ℕ)) (a : Fin N × ℕ → ℂ),
         T (∑ i in s, a i • landauUnfoldedMode N Q i) =
           ∑ i in s, a i • ((energy i : ℂ) • landauUnfoldedMode N Q i)) := by
   refine ⟨landau_unfolded_modes_complete N Q plancherel, ?_⟩
   intro s
   induction s using Finset.induction_on with
   | empty =>
       intro a
       simp
   | @insert i s hi ih =>
       intro a
       simp only [Finset.sum_insert hi, map_add, map_smul, hmode]
       rw [ih]

end Coelestis.AdvancedQuantum
