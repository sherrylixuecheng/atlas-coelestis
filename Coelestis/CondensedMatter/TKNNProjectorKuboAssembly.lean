import Coelestis.CondensedMatter.TKNNKuboChern
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# CD-12 · Interband Kubo integrand and the occupied projector trace

At a single momentum, express the Hamiltonian and the occupied projector in a
common orthonormal energy basis. The Hamiltonian is diagonal with real energies;
the projector is diagonal with entries one on occupied states and zero elsewhere.
The two supplied projector tangents satisfy the linearizations of `P² = P` and
`HP = PH` in this basis, with the given Hamiltonian derivative matrix elements.

Linearized idempotence kills the same-occupation blocks of each tangent.
Linearized commutation determines the cross-occupation blocks by dividing the
Hamiltonian matrix elements by the corresponding occupied-minus-empty energy
difference. Thus only the occupied–empty gap is needed, and internal degeneracies
are allowed. Taking the trace gives the Kubo convention `i Tr(P[D₀,D₁])`, whose
real part is minus the imaginary part of the trace. The construction of a
differentiable spectral projector and the global Chern integral are separate.
-/

set_option autoImplicit false

open BerryGeometry
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Occupied projector in the energy basis at the point of evaluation. -/
def tknnOccupationProjector (occ : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if i ∈ occ then 1 else 0

/-- Interband Hall integrand for two Hamiltonian tangents in the energy basis,
with the same orientation as `kuboHallIntegrand`. -/
noncomputable def tknnInterbandHallIntegrand (energy : ι → ℝ) (occ : Finset ι)
    (F : Fin 2 → Matrix ι ι ℂ) : ℂ :=
  Complex.I * ∑ n ∈ occ, ∑ m ∈ occᶜ,
    (F 0 n m * F 1 m n - F 1 n m * F 0 m n) / (((energy n - energy m : ℝ) : ℂ) ^ 2)

/-- The linearized occupied-projector constraints identify the interband Hall
integrand with `i Tr(P[D₀,D₁])`, allowing degeneracies within either block. -/
theorem tknnInterbandHallIntegrand_eq_occupationProjectorTrace
    (energy : ι → ℝ) (occ : Finset ι) (F D : Fin 2 → Matrix ι ι ℂ)
    (hGap : ∀ n ∈ occ, ∀ m ∉ occ, energy n ≠ energy m)
    (hIdem : ∀ μ, tknnOccupationProjector occ * D μ + D μ * tknnOccupationProjector occ = D μ)
    (hComm : ∀ μ,
      let E := Matrix.diagonal fun i => (energy i : ℂ)
      E * D μ - D μ * E = tknnOccupationProjector occ * F μ - F μ * tknnOccupationProjector occ) :
    tknnInterbandHallIntegrand energy occ F = Complex.I * Matrix.trace
      (tknnOccupationProjector occ * (D 0 * D 1 - D 1 * D 0)) := by
  have hOccZero (μ : Fin 2) (n m : ι) (hn : n ∈ occ) (hm : m ∈ occ) : D μ n m = 0 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => A n m) (hIdem μ)
    simp only [Matrix.add_apply, tknnOccupationProjector, Matrix.diagonal_mul,
      Matrix.mul_diagonal, ite_eq_left hn, ite_eq_left hm, one_mul, mul_one] at h
    linear_combination h
  have hCommEntry (μ : Fin 2) (n m : ι) :
      (energy n - energy m : ℂ) * D μ n m =
        (if n ∈ occ then 1 else 0) * F μ n m - F μ n m * (if m ∈ occ then 1 else 0) := by
    have h := congrArg (fun A : Matrix ι ι ℂ => A n m) (hComm μ)
    simp only [Matrix.sub_apply, tknnOccupationProjector, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at h
    linear_combination h
  have hForward (μ : Fin 2) (n m : ι) (hn : n ∈ occ) (hm : m ∉ occ) :
      D μ n m = F μ n m / (energy n - energy m : ℂ) := by
    have hne : (energy n - energy m : ℂ) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr (hGap n hn m hm))
    apply (eq_div_iff hne).2
    simpa [ite_eq_left hn, ite_eq_right hm, mul_comm] using hCommEntry μ n m
  have hReverse (μ : Fin 2) (n m : ι) (hn : n ∈ occ) (hm : m ∉ occ) :
      D μ m n = F μ m n / (energy n - energy m : ℂ) := by
    have hne : (energy n - energy m : ℂ) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr (hGap n hn m hm))
    apply (eq_div_iff hne).2
    have h := hCommEntry μ m n
    simp only [ite_eq_left hn, ite_eq_right hm, zero_mul, mul_one, zero_sub] at h
    linear_combination -h
  have hTrace (A : Matrix ι ι ℂ) :
      Matrix.trace (tknnOccupationProjector occ * A) = ∑ n ∈ occ, A n n := by
    simp only [Matrix.trace, Matrix.diag_apply, tknnOccupationProjector, Matrix.diagonal_mul]
    have hEntry (i : ι) : (if i ∈ occ then 1 else 0) * A i i =
        if i ∈ occ then A i i else 0 := by
      split_ifs <;> simp
    simp only [hEntry, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hTrace]
  unfold tknnInterbandHallIntegrand
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_sum_compl occ]
  have hWithin : (∑ m ∈ occ, (D 0 n m * D 1 m n - D 1 n m * D 0 m n)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp [hOccZero 0 n m hn hm, hOccZero 1 n m hn hm]
  rw [hWithin, zero_add]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_compl.mp hm
  change (F 0 n m * F 1 m n - F 1 n m * F 0 m n) / _ = _
  rw [hForward 0 n m hn hm', hForward 1 n m hn hm',
    hReverse 0 n m hn hm', hReverse 1 n m hn hm', div_mul_div_comm, div_mul_div_comm,
    ← sub_div, Complex.ofReal_sub, pow_two]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Specialization of the matrix-level projector identity to the existing
pointwise `kuboHallIntegrand` definition. -/
theorem kuboHallIntegrand_eq_occupationProjectorTrace
    (data : PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι)
    (D : Fin 2 → Matrix ι ι ℂ)
    (hGap : ∀ n ∈ occ, ∀ m ∉ occ, data.energy n ≠ data.energy m)
    (hIdem : ∀ μ, tknnOccupationProjector occ * D μ + D μ * tknnOccupationProjector occ = D μ)
    (hComm : ∀ μ,
      let F := Matrix.of (data.hamiltonianDerivativeMatrixElement μ)
      let E := Matrix.diagonal fun i => (data.energy i : ℂ)
      E * D μ - D μ * E = tknnOccupationProjector occ * F - F * tknnOccupationProjector occ) :
    kuboHallIntegrand data occ = Complex.I * Matrix.trace
      (tknnOccupationProjector occ * (D 0 * D 1 - D 1 * D 0)) := by
  exact tknnInterbandHallIntegrand_eq_occupationProjectorTrace data.energy occ
    (fun μ => Matrix.of (data.hamiltonianDerivativeMatrixElement μ)) D hGap hIdem hComm

end Coelestis.CondensedMatter
