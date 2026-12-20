import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Coelestis.ParticlePhysics.JarlskogRealRephasing

/-!
# PP-05 extension · Three-flavour (PMNS) neutrino oscillation probability (proof)

**Theory.** Three neutrino flavours `α ∈ {e, μ, τ}` (indices `0, 1, 2`) mix with three mass
eigenstates `i = 0, 1, 2` of energies `E_i` through a `3 × 3` unitary matrix `U` (rows: flavours,
columns: mass states). The flavour state is `|ν_α⟩ = Σ_i conj(U_{αi}) |ν_i⟩` and the Hamiltonian
is `diag(E_i)` in the mass basis, i.e. `H = U diag(E_i) Uᴴ` in the flavour basis. The amplitude
and probability for `ν_α → ν_β` after time `t` are

`A(α → β; t) = Σ_i U_{βi} conj(U_{αi}) e^{-iE_i t}`, `P(α → β; t) = |A(α → β; t)|²`.

**Conventions fixed here.** `Δ_ij = E_i − E_j` and the mixing quartet is
`W^{ij}_{αβ} = U_{βi} conj(U_{αi}) conj(U_{βj}) U_{αj}`. With these,

`P(α → β; t) = δ_{αβ} − 4 Σ_{i<j} Re W^{ij}_{αβ} sin²(Δ_ij t / 2)
              + 2 Σ_{i<j} Im W^{ij}_{αβ} sin(Δ_ij t)`.

`Σ_{i<j}` is written `∑ i, ∑ j, if i < j then … else 0`. Units with `ħ = 1`.

**Setting and assumptions.** `U : Matrix (Fin 3) (Fin 3) ℂ` with the explicit hypothesis
`hUnitary : U ∈ Matrix.unitaryGroup (Fin 3) ℂ` where unitarity is used; `E : Fin 3 → ℝ`, `t : ℝ`
arbitrary. The reciprocity theorem assumes `U` real up to rephasing, in the form
`U = rephase φ ψ O` of PP-49 (`U_{αi} = e^{i(φ_α − ψ_i)} O_{αi}` with `O` real); unitarity is not
needed there. The column phases `ψ` include Majorana phases.

**Results.**
1. `pmnsAmplitude_eq_evolution`, `pmnsEvolution_eq_exp`: the amplitude is the `(β, α)` entry of
   `U diag(e^{-iE_i t}) Uᴴ`, which equals `exp(−i t H)` for unitary `U`.
2. `pmnsProb_eq`: the oscillation formula above.
3. `pmnsProb_sum_eq_one`: probability conservation `Σ_β P(α → β; t) = 1`.
4. `pmnsProb_symm_of_rephase`, `pmnsProb_symm_of_real`: for `U` real up to rephasing (or real),
   `P(α → β; t) = P(β → α; t)` (no T or CP violation in vacuum).

**Proof sketch.** Write `a_i = U_{βi} conj(U_{αi})`; then `W^{ij} = a_i conj(a_j)` and
`|Σ a_i e^{-iE_i t}|² = Σ|a_i|² + 2 Σ_{i<j} Re(W^{ij} e^{-iΔ_ij t})`. Row orthonormality of `U`
gives `Σ a_i = δ_{αβ}`, hence `Σ|a_i|² = δ_{αβ} − 2 Σ_{i<j} Re W^{ij}`; finally
`1 − cos x = 2 sin²(x/2)`. Conservation is unitarity of the evolution matrix. Under rephasing the
amplitude gains the phase `e^{i(φ_β − φ_α)}` and the real amplitude is symmetric in `α, β`.

**Not covered.** The ultrarelativistic and baseline forms (`E_i − E_j ≈ Δm²_ij / 2E`,
`t ≈ L`), the standard three-angle one-phase parameterization of `U`, the converse of reciprocity
(CP violation when `Im W ≠ 0`), the relation of `Im W` to the Jarlskog invariant, matter effects
(MSW) and wave-packet decoherence. Sources to be checked.

Catalogue id: PP-51 (extension of PP-05). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix Complex ComplexConjugate

/-- The mixing quartet `W^{ij}_{αβ} = U_{βi} conj(U_{αi}) conj(U_{βj}) U_{αj}`. -/
noncomputable def pmnsQuartet (U : Matrix (Fin 3) (Fin 3) ℂ) (α β i j : Fin 3) : ℂ :=
  U β i * conj (U α i) * conj (U β j) * U α j

/-- The flavour-basis Hamiltonian `H = U diag(E_i) Uᴴ`. -/
noncomputable def pmnsHamiltonian (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  U * diagonal (fun i => (E i : ℂ)) * Uᴴ

/-- The flavour-basis evolution matrix `U diag(e^{-iE_i t}) Uᴴ`. -/
noncomputable def pmnsEvolution (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  U * diagonal (fun i => cexp (-((E i * t : ℝ) : ℂ) * I)) * Uᴴ

/-- The oscillation amplitude `A(α → β; t) = Σ_i U_{βi} conj(U_{αi}) e^{-iE_i t}`. -/
noncomputable def pmnsAmplitude (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) : ℂ :=
  ∑ i, U β i * conj (U α i) * cexp (-((E i * t : ℝ) : ℂ) * I)

/-- The oscillation probability `P(α → β; t) = |A(α → β; t)|²`. -/
noncomputable def pmnsProb (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) : ℝ :=
  Complex.normSq (pmnsAmplitude U E t α β)

private lemma pmns_phase_re (x : ℝ) : (cexp (-(x : ℂ) * I)).re = Real.cos x := by
  rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re,
    Real.cos_neg]

private lemma pmns_phase_im (x : ℝ) : (cexp (-(x : ℂ) * I)).im = -Real.sin x := by
  rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
    Real.sin_neg]

private lemma pmns_phase_mul_star (x : ℝ) :
    cexp (-(x : ℂ) * I) * star (cexp (-(x : ℂ) * I)) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma pmns_sin_sq_half (x : ℝ) : Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
  have hx : 2 * (x / 2) = x := by ring
  rw [Real.sin_sq, Real.cos_sq, hx]
  ring

/-- Row orthonormality of a unitary matrix: `Σ_i U_{βi} conj(U_{αi}) = δ_{αβ}`. -/
private lemma pmns_row_orthonormal (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (α β : Fin 3) :
    ∑ i, U β i * conj (U α i) = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hUnitary) β) α
  rw [Matrix.mul_apply, Matrix.one_apply, star_eq_conjTranspose] at h
  simp only [conjTranspose_apply, RCLike.star_def] at h
  rw [h]
  by_cases hab : α = β
  · rw [if_pos hab.symm, if_pos hab]
  · rw [if_neg (Ne.symm hab), if_neg hab]

/-- `|Σ_i a_i e^{-iθ_i}|²` for three terms whose coefficients sum to `δ ∈ {0, 1}`. -/
private lemma pmns_normSq_sum_three (a : Fin 3 → ℂ) (θ : Fin 3 → ℝ) (δ : ℝ)
    (hδ : δ = 0 ∨ δ = 1) (hSum : ∑ i, a i = (δ : ℂ)) :
    Complex.normSq (∑ i, a i * cexp (-(θ i : ℂ) * I)) =
      δ - 4 * ∑ i, ∑ j, (if i < j then
          (a i * conj (a j)).re * Real.sin ((θ i - θ j) / 2) ^ 2 else 0)
        + 2 * ∑ i, ∑ j, (if i < j then
          (a i * conj (a j)).im * Real.sin (θ i - θ j) else 0) := by
  have hx : (a 0).re + (a 1).re + (a 2).re = δ := by
    have h := congrArg Complex.re hSum
    simpa only [Complex.re_sum, Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re] using h
  have hy : (a 0).im + (a 1).im + (a 2).im = 0 := by
    have h := congrArg Complex.im hSum
    simpa only [Complex.im_sum, Fin.sum_univ_three, Complex.add_im, Complex.ofReal_im] using h
  have hδsq : δ ^ 2 = δ := by
    rcases hδ with rfl | rfl <;> norm_num
  have hc : ∀ i, Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 1 := fun i =>
    Real.cos_sq_add_sin_sq _
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceLT, ↓reduceIte,
    add_zero, zero_add, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, pmns_phase_re, pmns_phase_im,
    pmns_sin_sq_half, Real.cos_sub, Real.sin_sub]
  linear_combination ((a 0).re ^ 2 + (a 0).im ^ 2) * hc 0
    + ((a 1).re ^ 2 + (a 1).im ^ 2) * hc 1 + ((a 2).re ^ 2 + (a 2).im ^ 2) * hc 2
    + ((a 0).re + (a 1).re + (a 2).re + δ) * hx + ((a 0).im + (a 1).im + (a 2).im) * hy
    + hδsq

/-- The amplitude is the `(β, α)` entry of the flavour-basis evolution matrix. -/
theorem pmnsAmplitude_eq_evolution (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) : pmnsAmplitude U E t α β = pmnsEvolution U E t β α := by
  rw [pmnsAmplitude, pmnsEvolution, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, RCLike.star_def]
  ring

/-- For unitary `U` the evolution matrix is `exp(−i t H)` with `H = U diag(E_i) Uᴴ`. -/
theorem pmnsEvolution_eq_exp (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    pmnsEvolution U E t = NormedSpace.exp ((-(t : ℂ) * I) • pmnsHamiltonian U E) := by
  have hRight : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hUnitary
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hRight
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse hRight)
  have hsmul : (-(t : ℂ) * I) • (U * diagonal (fun i => (E i : ℂ)) * U⁻¹) =
      U * ((-(t : ℂ) * I) • diagonal (fun i => (E i : ℂ))) * U⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hd : (fun i => cexp (-((E i * t : ℝ) : ℂ) * I)) =
      NormedSpace.exp ((-(t : ℂ) * I) • fun i => (E i : ℂ)) := by
    ext i
    simp [← Complex.exp_eq_exp_ℂ]
    ring_nf
  rw [pmnsHamiltonian, ← hinv, hsmul, Matrix.exp_conj _ _ hunit, ← diagonal_smul,
    Matrix.exp_diagonal, pmnsEvolution, hinv, hd]

/-- The evolution matrix of a unitary mixing matrix is unitary. -/
theorem pmnsEvolution_mem_unitaryGroup (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    pmnsEvolution U E t ∈ unitaryGroup (Fin 3) ℂ := by
  have hD : diagonal (fun i => cexp (-((E i * t : ℝ) : ℂ) * I)) ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff]
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      Pi.star_apply, pmns_phase_mul_star, diagonal_one]
  have hStar : Uᴴ ∈ unitaryGroup (Fin 3) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hUnitary
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUnitary hD) hStar

/-- **Three-flavour oscillation formula.** For unitary `U`, with `Δ_ij = E_i − E_j` and
`W^{ij}_{αβ} = U_{βi} conj(U_{αi}) conj(U_{βj}) U_{αj}`,
`P(α → β; t) = δ_{αβ} − 4 Σ_{i<j} Re W^{ij}_{αβ} sin²(Δ_ij t/2)
  + 2 Σ_{i<j} Im W^{ij}_{αβ} sin(Δ_ij t)`. -/
theorem pmnsProb_eq (U : Matrix (Fin 3) (Fin 3) ℂ) (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    pmnsProb U E t α β =
      (if α = β then 1 else 0)
        - 4 * ∑ i, ∑ j, (if i < j then
            (pmnsQuartet U α β i j).re * Real.sin ((E i - E j) * t / 2) ^ 2 else 0)
        + 2 * ∑ i, ∑ j, (if i < j then
            (pmnsQuartet U α β i j).im * Real.sin ((E i - E j) * t) else 0) := by
  have hSum : ∑ i, U β i * conj (U α i) = (((if α = β then 1 else 0 : ℝ)) : ℂ) := by
    rw [pmns_row_orthonormal U hUnitary α β]
    split_ifs <;> simp
  have hδ : (if α = β then (1 : ℝ) else 0) = 0 ∨ (if α = β then (1 : ℝ) else 0) = 1 := by
    split_ifs <;> simp
  have hW : ∀ i j, pmnsQuartet U α β i j =
      U β i * conj (U α i) * conj (U β j * conj (U α j)) := by
    intro i j
    simp only [pmnsQuartet, map_mul, Complex.conj_conj]
    ring
  have hΔ : ∀ i j : Fin 3, (E i - E j) * t = E i * t - E j * t := fun i j => sub_mul _ _ _
  simp only [hW, hΔ, pmnsProb, pmnsAmplitude]
  exact pmns_normSq_sum_three (fun i => U β i * conj (U α i)) (fun i => E i * t) _ hδ hSum

/-- **Probability conservation.** For unitary `U`, `Σ_β P(α → β; t) = 1`. -/
theorem pmnsProb_sum_eq_one (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    ∑ β, pmnsProb U E t α β = 1 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').mp
    (pmnsEvolution_mem_unitaryGroup U hUnitary E t)) α) α
  rw [Matrix.mul_apply, Matrix.one_apply_eq, star_eq_conjTranspose] at h
  simp only [conjTranspose_apply, RCLike.star_def] at h
  have hc : ((∑ β, pmnsProb U E t α β : ℝ) : ℂ) = 1 := by
    rw [← h, ofReal_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pmnsProb, pmnsAmplitude_eq_evolution, normSq_eq_conj_mul_self]
  exact_mod_cast hc

/-- Rephasing `U_{αi} ↦ e^{i(φ_α − ψ_i)} U_{αi}` multiplies the amplitude by `e^{i(φ_β − φ_α)}`. -/
private lemma pmnsAmplitude_rephase (φ ψ : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    pmnsAmplitude (rephase φ ψ V) E t α β =
      cexp (I * ((φ β - φ α : ℝ) : ℂ)) * pmnsAmplitude V E t α β := by
  simp only [pmnsAmplitude, rephase, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconj : conj (cexp (I * ((φ α - ψ i : ℝ) : ℂ))) = cexp (-I * ((φ α - ψ i : ℝ) : ℂ)) := by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal]
  have hexp : cexp (I * ((φ β - ψ i : ℝ) : ℂ)) * cexp (-I * ((φ α - ψ i : ℝ) : ℂ)) =
      cexp (I * ((φ β - φ α : ℝ) : ℂ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [map_mul, hconj]
  linear_combination (V β i * conj (V α i) * cexp (-((E i * t : ℝ) : ℂ) * I)) * hexp

/-- For a real mixing matrix the amplitude is symmetric in `α, β`. -/
private lemma pmnsAmplitude_real_symm (O : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) :
    pmnsAmplitude (O.map ((↑) : ℝ → ℂ)) E t α β = pmnsAmplitude (O.map ((↑) : ℝ → ℂ)) E t β α := by
  simp only [pmnsAmplitude, Matrix.map_apply, conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Reciprocity for a real mixing matrix.** `P(α → β; t) = P(β → α; t)`. -/
theorem pmnsProb_symm_of_real (O : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) :
    pmnsProb (O.map ((↑) : ℝ → ℂ)) E t α β = pmnsProb (O.map ((↑) : ℝ → ℂ)) E t β α := by
  rw [pmnsProb, pmnsProb, pmnsAmplitude_real_symm]

/-- **Reciprocity for a mixing matrix real up to rephasing.** If
`U_{αi} = e^{i(φ_α − ψ_i)} O_{αi}` with `O` real (PP-49's `rephase`), then
`P(α → β; t) = P(β → α; t)`. -/
theorem pmnsProb_symm_of_rephase (φ ψ : Fin 3 → ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    pmnsProb (rephase φ ψ (O.map ((↑) : ℝ → ℂ))) E t α β =
      pmnsProb (rephase φ ψ (O.map ((↑) : ℝ → ℂ))) E t β α := by
  have hphase : ∀ r : ℝ, Complex.normSq (cexp (I * (r : ℂ))) = 1 := fun r => by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [pmnsProb, pmnsProb, pmnsAmplitude_rephase, pmnsAmplitude_rephase, Complex.normSq_mul,
    Complex.normSq_mul, hphase, hphase, pmnsAmplitude_real_symm]

end Coelestis.ParticlePhysics
