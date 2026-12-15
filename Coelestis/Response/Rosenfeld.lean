import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# RS-14 · Rosenfeld's off-resonance sum over states

In a finite Hamiltonian eigenbasis, let `e` denote the real eigenfrequencies, `g` the reference level,
and `μ`, `m` the Cartesian electric and magnetic dipole matrices. Choosing `g` to be the ground
state gives the ground-state optical rotation. The probe frequency must avoid both poles of
every transition. We take the two-sided electric–magnetic dipole spectral response as input
and use the Cartesian trace to describe the isotropic response. The normalized optical rotation
is half the probe frequency times the imaginary part of this trace. Physical units, the bulk
prefactor (including the rotational average), damping and higher multipoles are outside this model.

Hermiticity conjugates the reversed transition product, so taking the imaginary part gives a
difference of real reciprocal denominators. Combining them gives the Rosenfeld weight
`ω² / ((e n − e g)² − ω²)` on each rotatory strength. See Atkins and Friedman, *Molecular Quantum
Mechanics*, 5th ed., §12.12, eqs. (12.94)–(12.96).

Catalogue id RS-14.
-/

namespace Coelestis.Response

open scoped BigOperators ComplexConjugate

variable {ι : Type*}

/-- Rotatory strength of the `g → n` transition, with the Cartesian bilinear contraction
`Im Σ_a ⟨g|μₐ|n⟩⟨n|mₐ|g⟩`. -/
noncomputable def rotatoryStrength (μ m : Fin 3 → Matrix ι ι ℂ) (g n : ι) : ℝ :=
  (∑ a, μ a g n * m a n g).im

/-- Trace of the two-sided, undamped mixed dipole spectral response in the energy eigenbasis. -/
noncomputable def mixedDipoleResponseTrace [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ) : ℂ :=
  ∑ n ∈ Finset.univ.erase g,
    ((∑ a, μ a g n * m a n g) / ((e n - e g - ω : ℝ) : ℂ) +
    (∑ a, μ a n g * m a g n) / ((e n - e g + ω : ℝ) : ℂ))

/-- **RS-14.1 · Rosenfeld sum over states.** For Hermitian electric and magnetic dipole matrices,
the normalized off-resonance optical rotation is the weighted sum of rotatory strengths. -/
theorem rosenfeld_rotation_eq_sum [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian)
    (hoff : ∀ n ≠ g, (e n - e g) ^ 2 ≠ ω ^ 2) :
    (ω / 2) * (mixedDipoleResponseTrace e μ m g ω).im =
      ∑ n ∈ Finset.univ.erase g, ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2) := by
  rw [mixedDipoleResponseTrace, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hreverse : (∑ a, μ a n g * m a g n) = conj (∑ a, μ a g n * m a n g) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    have hμa := congrFun (congrFun (hμ a).eq n) g
    have hma := congrFun (congrFun (hm a).eq g) n
    rw [Matrix.conjTranspose_apply, Complex.star_def] at hμa hma
    rw [hμa, hma]
  have hgap := hoff n (Finset.ne_of_mem_erase hn)
  have hminus : e n - e g - ω ≠ 0 := by
    intro h
    apply hgap
    have he : e n - e g = ω := by linarith
    rw [he]
  have hplus : e n - e g + ω ≠ 0 := by
    intro h
    apply hgap
    have he : e n - e g = -ω := by linarith
    rw [he, neg_sq]
  rw [hreverse, Complex.add_im, Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.conj_im,
    rotatoryStrength]
  field_simp [hminus, hplus, sub_ne_zero.mpr hgap]
  ring

end Coelestis.Response
