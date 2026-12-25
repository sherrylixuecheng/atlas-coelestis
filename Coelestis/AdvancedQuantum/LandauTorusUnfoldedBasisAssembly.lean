import Coelestis.AdvancedQuantum.LandauPlanarCompleteness

/-!
# Rectangular magnetic torus: unfolded oscillator basis, assembly (QA-52)

Theory. In the rectangular magnetic-torus Fourier model with integer flux `N`, the horizontal
boundary condition identifies Fourier labels separated by `N` and translates the coordinate by one
circumference. Along a residue chain the cell pieces partition the real line, so the cell-summed
squared norm equals the real-line squared norm. The unfolded Hilbert space has one oscillator copy
per flux residue, and the Hermite modes over all residues and Landau levels form an orthonormal
family with dense span.

This module re-exposes, under one module, the results proved in
`Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis` (QA-52.7–QA-52.11: cell unfolding of norms,
matched residue norms, orthonormality, completeness under an explicit Plancherel hypothesis, the
cyclotron oscillator equation at the Landau energy) and the unconditional completeness theorem of
`Coelestis.AdvancedQuantum.LandauPlanarCompleteness` (QA-52.6), whose Plancherel hypothesis is
discharged by QA-19.1. Each theorem below is a wrapper with the hypotheses of the original intact.

Setting and inputs: period `L > 0`; flux `N`; one Physlib harmonic oscillator `Q` per residue copy;
`m, e, B > 0` for the cyclotron oscillator.

Not covered: the physical torus Fourier synthesis, the self-adjoint magnetic Hamiltonian domain on
the torus and its spectral decomposition.

Catalogue id: QA-52. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal FourierTransform Function InnerProductSpace

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension

/-- QA-52.7. The cell-summed squared norm of a translated profile equals its real-line squared norm.
Wrapper of `landau_torus_residue_unfold_norm` (`LandauTorusUnfoldedBasis`). -/
theorem ltu_landau_torus_residue_unfold_norm (u : ℝ → ℂ) (L c : ℝ) (hL : 0 < L) :
    (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) L, (‖u (x - c + n • L)‖ₑ)^2) =
      ∫⁻ x, (‖u x‖ₑ)^2 :=
  landau_torus_residue_unfold_norm u L c hL

/-- QA-52.8. A matched magnetic Fourier residue chain has the squared norm of its real-line
representative. Wrapper of `landau_torus_matched_residue_norm` (`LandauTorusUnfoldedBasis`). -/
theorem ltu_landau_torus_matched_residue_norm (N : ℤ) (L : ℝ) (hL : 0 < L)
    (f : ℤ → ℝ → ℂ) (hMatch : ∀ j x, f (j + N) (x + L) = f j x) (j : ℤ) :
    (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) L, (‖f (j - n * N) x‖ₑ)^2) =
      ∫⁻ x, (‖f j x‖ₑ)^2 :=
  landau_torus_matched_residue_norm N L hL f hMatch j

/-- QA-52.9. The oscillator modes over flux residues and level indices are orthonormal in the
unfolded Hilbert space. Wrapper of `landau_unfolded_modes_orthonormal` (`LandauTorusUnfoldedBasis`). -/
theorem ltu_landau_unfolded_modes_orthonormal (N : ℕ) (Q : HarmonicOscillator) :
    Orthonormal ℂ (landauUnfoldedMode N Q) :=
  landau_unfolded_modes_orthonormal N Q

/-- QA-52.10. The unfolded oscillator modes have dense span under the stated Plancherel hypothesis.
Wrapper of `landau_unfolded_modes_complete` (`LandauTorusUnfoldedBasis`). -/
theorem ltu_landau_unfolded_modes_complete (N : ℕ) (Q : HarmonicOscillator)
    (plancherel : ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 →
      eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume) :
    (Submodule.span ℂ (range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ :=
  landau_unfolded_modes_complete N Q plancherel

/-- QA-52.11. The real-line cyclotron oscillator profile solves its equation at the corresponding
Landau energy. Wrapper of `landau_unfolded_mode_energy` (`LandauTorusUnfoldedBasis`). -/
theorem ltu_landau_unfolded_mode_energy (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) (x : ℝ) :
    let Q := cyclotronOscillator m e B hMass hCharge hField
    Q.schrodingerOperator (Q.eigenfunction n) x =
      (landauLevel m e B n : ℂ) * Q.eigenfunction n x :=
  landau_unfolded_mode_energy m e B hMass hCharge hField n x

/-- QA-52.6. The unfolded oscillator modes have dense span with no Plancherel hypothesis (QA-52.10
with QA-19.1). Wrapper of `landau_unfolded_modes_complete_unconditional`
(`LandauPlanarCompleteness`). -/
theorem ltu_landau_unfolded_modes_complete_unconditional (N : ℕ) (Q : HarmonicOscillator) :
    (Submodule.span ℂ (range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ :=
  landau_unfolded_modes_complete_unconditional N Q

end Coelestis.AdvancedQuantum
