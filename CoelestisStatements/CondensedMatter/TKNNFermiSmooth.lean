import CoelestisStatements.CondensedMatter.TKNNFermiProjectorAssembly

/-!
# CD-12 · Fermi projector regularity and TKNN quantization

For a finite-dimensional smooth Hermitian Bloch family, a Fermi energy
outside the spectrum at each momentum defines a smooth occupied projector.
The gap is at the Fermi energy, with arbitrary degeneracies in either
sector. The argument uses the positive square root of the square of the
shifted Hamiltonian and the invertible Sylvester derivative of squaring.

On the Brillouin square a finite subdivision of the radial contraction
transports a fixed occupied orthonormal frame through nearby projectors.
The polar factor of the intertwining map gives each unitary transport.
Periodic opposite-edge Hamiltonian values then yield the integer Chern
integral and quantize the interband Kubo conductance.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A smooth Hermitian matrix family with a pointwise Fermi gap has a
smooth spectral projector below the cutoff. -/
theorem tknn_fermiProjector_contDiff
    {n : WithTop ℕ∞} (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ n (fun k => A k i j)) :
    ∀ i j, ContDiff ℝ n (fun k => tknnFermiProjector μ (A k) i j) := by
  sorry

/-- The gapped Fermi projector admits a smooth orthonormal frame on a
neighborhood of the closed Brillouin square. The columns are indexed by
the occupied eigenstates at the origin. The frame on the square has a
global smooth orthonormal extension, with no imposed edge periodicity. -/
theorem tknn_exists_fermiFrame_on_brillouinSquare
    {n : ℕ∞} (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ n (fun k => A k i j)) :
    ∃ U : ℝ × ℝ → Matrix ι (tknnFermiOccupation μ (hHerm 0)) ℂ,
      (∀ i j, ContDiff ℝ n (fun k => U k i j)) ∧
      (∀ k, (U k)ᴴ * U k = 1) ∧
      (∀ k ∈ Set.Icc (-1) (2 * Real.pi + 1) ×ˢ Set.Icc (-1) (2 * Real.pi + 1),
        U k * (U k)ᴴ = tknnFermiProjector μ (A k)) := by
  sorry

/-- The Fermi-cutoff interband Kubo conductance of a twice continuously
differentiable Hermitian Bloch Hamiltonian with a Fermi gap and periodic
opposite-edge values is an integer multiple of `e²/(2πℏ)`. The integer is
the signed Fermi-projector Chern integral. -/
theorem tknn_fermiHallConductance_integer_of_gapped_hamiltonian
    (e hbar μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ 2 (fun k => A k i j))
    (hPeriodicX : ∀ y, A (2 * Real.pi, y) = A (0, y))
    (hPeriodicY : ∀ x, A (x, 2 * Real.pi) = A (x, 0)) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => tknnFermiProjector μ (A q)) = C ∧
      tknnFermiHallConductance e hbar μ A hHerm = e ^ 2 / (2 * Real.pi * hbar) * C := by
  sorry

end Coelestis.CondensedMatter
