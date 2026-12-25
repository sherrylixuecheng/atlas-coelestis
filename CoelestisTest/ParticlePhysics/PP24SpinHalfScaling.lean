import Coelestis.ParticlePhysics.PP24SpinHalfScaling

/-!
# Tests for PP-50 · spin-half parton trace and shell scaling

**Witness.** Nonzero Dirac momenta `p = k = e_z`, `p' = j = e_t` (Minkowski products
`⟪e_t, e_t⟫ = 1`, `⟪e_z, e_z⟫ = −1`, mixed `0`); null parent beam `P = (1, 0, 0, 1)`,
spacelike transfer `q = (0, 0, 0, −1)` with `P·q = 1`, `q² = −1`; Bjorken fraction `x = 1/2`,
so `xP + q = (1/2, 0, 0, −1/2)` is null; unit density `ρ ≡ 1`; transverse component
`μ = ν = x`. The reduced numerator there is `N_xx = −η_xx (k·k') = 1/2`, so the matching
shell test function is the constant `g ≡ (ρ/x) N_xx = 1`.

**Known answers.** The Dirac trace is `4(⟪p',j⟫⟪p,k⟫ − ⟪p',p⟫⟪j,k⟫ + ⟪p',k⟫⟪j,p⟫) = −4`, and the
shell convolution tends to `−2π T_xx i = −π i`, since `T_xx = F₁ = ρ/2 = 1/2`.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction Lorentz.Vector minkowskiMatrix
namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics
open Coelestis.QuantumFieldTheory

private noncomputable def eT : Lorentz.Vector := Lorentz.Vector.basis (Sum.inl 0)
private noncomputable def eZ : Lorentz.Vector := Lorentz.Vector.basis (Sum.inr 2)

private lemma mp_vals : ⟪eT, eT⟫ₘ = 1 ∧ ⟪eZ, eZ⟫ₘ = -1 ∧ ⟪eT, eZ⟫ₘ = 0 ∧ ⟪eZ, eT⟫ₘ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eT, eZ, Lorentz.Vector.basis_apply]

private def beam (t z : ℝ) : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => t) ![0, 0, z]

private lemma Pq : disDot (beam 1 1) (beam 0 (-1)) = 1 := by
  norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
    Fin.sum_univ_succ, Matrix.diagonal_apply]

private lemma numerator_xx :
    spinHalfPartonNumerator (fun i => (1 / 2) * beam 1 1 i)
      (fun i => (1 / 2) * beam 1 1 i + beam 0 (-1) i) (Sum.inr 0) (Sum.inr 0) = 1 / 2 := by
  norm_num [spinHalfPartonNumerator, disDot, beam, minkowskiMatrix.as_diagonal,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.diagonal_apply]

private lemma tensor_xx :
    transverseDISTensor (beam 1 1) (beam 0 (-1)) ((fun _ : ℝ => (1 : ℝ)) (1 / 2) / 2)
      ((1 / 2) * (fun _ : ℝ => (1 : ℝ)) (1 / 2)) (Sum.inr 0) (Sum.inr 0) = 1 / 2 := by
  norm_num [transverseDISTensor, disDot, beam, minkowskiMatrix.as_diagonal,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.diagonal_apply]

/-- **Witness and known answers.** All hypotheses hold with nonzero momenta and density; the
trace is `−4` and the transverse shell convolution tends to `−π i`. -/
example :
    Matrix.trace (partonSlash eT * partonSlash eZ * partonSlash eZ * partonSlash eT) = -4 ∧
    Tendsto (fun ε : ℝ => ∫ ξ,
      scalarPropagatorJump (2 * (ξ - 1 / 2)) ε * ((BoundedContinuousFunction.const ℝ (1 : ℝ)) ξ : ℂ))
      (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
  have h := pp24_spin_half_trace_convolution_scaling
    eZ eT eZ eT (beam 1 1) (beam 0 (-1)) (1 / 2)
    (fun _ => 1) (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin 3)
    (BoundedContinuousFunction.const ℝ (1 : ℝ))
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by rw [Pq]; norm_num)
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by rw [numerator_xx]; norm_num)
  obtain ⟨hT, hT', hE, hE'⟩ := mp_vals
  refine ⟨?_, ?_⟩
  · rw [h.1, hT, hT', hE, hE']; norm_num
  · have h2 := h.2.1
    rw [Pq, tensor_xx] at h2
    convert h2 using 2
    · ring_nf
    · push_cast; ring

end CoelestisTest.ParticlePhysics
