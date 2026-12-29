import Coelestis.QuantumFieldTheory.WeinbergWittenOperatorForward

/-!
# QF-22 · Weinberg–Witten bound from a unitary representation and covariant operator

Theory: the Weinberg–Witten theorem (Weinberg–Witten 1980, doi:10.1016/0370-2693(80)90212-9;
checked secondary reconstruction of the brick-wall argument: Porrati, *Universal limits on
massless high-spin particles*, arXiv:0804.4672, eqs. (10)–(14)). This module removes two inputs
of QF-79/QF-98 and
of `weinberg_witten_operator_forward_generator`: the helicity phase of the oppositely moving
state and the frame transport.

Setting. A group `G` acts on the one-particle space `H` by a unitary representation `U` and on
four-vectors (coordinates `t, z, x, y`) by a matrix representation `Λ`. `R θ ∈ G` are the axial
rotations, `Λ (R θ) = axialPhysicalRotation θ`, and `F ∈ G` is a flip with
`F · R θ = R (−θ) · F` (rotation by `π` about the `x` axis; `axialFlip` realizes it and sends
`(1, 1, 0, 0)` to `(1, −1, 0, 0)`). The rank-`r` operator `O` (a current for `r = 1`, a stress
tensor for `r = 2`) is covariant: `O v (U g x) = U g (O (Λ g v) x)`.

Results.
* `axial_flip_conj` and `axial_flip_momentum`: the concrete flip matrix reverses the axial
  rotation and the null axial momentum.
* `weinberg_witten_flip_phase` (QF-22.1): if `p` is a helicity eigenstate along `+z`,
  `U (R θ) p = e^{i m θ/2} p` with `m = 2h`, then `U F p` (the same helicity moving along `−z`)
  has phase `e^{−i m θ/2}`. This derives the `hq` hypothesis.
* `weinberg_witten_representation_bound` (QF-22.2): with back-to-back states `p n`, `U F (p n)`
  carried to the laboratory frame by arbitrary `g n ∈ G`, if a linear contraction of the
  laboratory matrix elements `⟨U(g n) U(F) p n, O(ε_a) U(g n) p n⟩` tends to a nonzero
  generator expectation, then `|m| ≤ r`, i.e. `|h| ≤ 1/2` for currents and `|h| ≤ 1` for
  stress tensors. The frame transport is derived from covariance and multilinearity.

Not covered: the existence of the representation (Wigner's construction, QF-68 and the
massless little-group modules), the forward limit of the charge matrix element (the identity
`lim ⟨p'|J⁰|p⟩ = q p⁰/E` from `Q = ∫ J⁰` and translation covariance), and distributional matrix
elements on improper momentum states.
-/

set_option autoImplicit false
open Complex Matrix Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Coelestis.QuantumFieldTheory

/-- Rotation by `π` about the `x` axis in `t, z, x, y` coordinates. -/
def axialFlip : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- Coordinates of a four-vector in the circular basis `axialCircularVector`. -/
noncomputable def axialCircularCoeff (w : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![w 0, w 1, (w 2 + I * w 3) / 2, (w 2 - I * w 3) / 2]

/-- The flip reverses the axial rotation. -/
theorem axial_flip_conj (θ : ℝ) :
    axialFlip * axialPhysicalRotation θ = axialPhysicalRotation (-θ) * axialFlip := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialFlip, axialPhysicalRotation, Matrix.mul_apply, Fin.sum_univ_four]

/-- The flip sends the axial null direction `(1, 1, 0, 0)` to `(1, −1, 0, 0)`. -/
theorem axial_flip_momentum : axialFlip *ᵥ ![1, 1, 0, 0] = ![1, -1, 0, 0] := by
  ext i
  fin_cases i <;> simp [axialFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The circular vectors form a basis: every four-vector is the combination with
coefficients `axialCircularCoeff`. -/
theorem axial_circular_expand (w : Fin 4 → ℂ) :
    ∑ b, axialCircularCoeff w b • axialCircularVector b = w := by
  ext i
  fin_cases i <;>
    simp [axialCircularCoeff, axialCircularVector, Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- **Flip phase (QF-22.1).** A helicity eigenstate along `+z` carried by the flip has the
inverse axial phase. -/
theorem weinberg_witten_flip_phase {H : Type*} [AddCommGroup H] [Module ℂ H] {G : Type*}
    [Group G] (m : ℤ) (U : G →* (H →ₗ[ℂ] H)) (R : ℝ → G) (F : G)
    (hF : ∀ θ, F * R θ = R (-θ) * F) (p : H)
    (hp : ∀ θ, U (R θ) p = axialRotationPhase m (θ / 2) • p) (θ : ℝ) :
    U (R θ) (U F p) = axialRotationPhase m (-θ / 2) • U F p := by
  have h := hF (-θ)
  rw [neg_neg] at h
  have key : U (R θ) (U F p) = U (R θ * F) p := by
    rw [map_mul]
    rfl
  rw [key, ← h, map_mul]
  show U F (U (R (-θ)) p) = _
  rw [hp, map_smul]

/-- **Weinberg–Witten bound from a representation (QF-22.2).** -/
theorem weinberg_witten_representation_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {G : Type*} [Group G] {r : ℕ}
    (m : ℤ) (U : G →* (H →ₗ[ℂ] H)) (hUnitary : ∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ) (F : G) (hF : ∀ θ, F * R θ = R (-θ) * F)
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => Fin 4 → ℂ) (H →ₗ[ℂ] H))
    (hOp : ∀ g (v : Fin r → Fin 4 → ℂ) x, O v (U g x) = U g (O (fun j => Λ g *ᵥ v j) x))
    (p : ℕ → H) (hp : ∀ n θ, U (R θ) (p n) = axialRotationPhase m (θ / 2) • p n)
    (g : ℕ → G) (component : ℕ → (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ℂ))
    (Gen : H →ₗ[ℂ] H) (u : H) (eigenvalue : ℂ)
    (hu : ‖u‖ = 1) (hEigen : Gen u = eigenvalue • u) (hCharge : eigenvalue ≠ 0)
    (hLimit : Tendsto (fun n => component n (fun a =>
      ⟪U (g n) (U F (p n)), O (fun j => axialCircularVector (a j)) (U (g n) (p n))⟫_ℂ))
      atTop (𝓝 ⟪u, Gen u⟫_ℂ)) :
    |m| ≤ (r : ℤ) := by
  -- transport of the back-to-back tensor to the laboratory frame
  let c : ℕ → (Fin r → Fin 4) → (Fin r → Fin 4) → ℂ := fun n a β =>
    ∏ j, axialCircularCoeff (Λ (g n) *ᵥ axialCircularVector (a j)) (β j)
  let L : ℕ → (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ((Fin r → Fin 4) → ℂ)) := fun n =>
    { toFun := fun A a => ∑ β, c n a β * A β
      map_add' := by
        intro A B
        funext a
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z A
        funext a
        simp [Finset.mul_sum, mul_left_comm] }
  have hTransport : ∀ n, (fun a =>
      ⟪U (g n) (U F (p n)), O (fun j => axialCircularVector (a j)) (U (g n) (p n))⟫_ℂ) =
      L n (fun β => ⟪U F (p n), O (fun j => axialCircularVector (β j)) (p n)⟫_ℂ) := by
    intro n
    funext a
    rw [hOp, hUnitary]
    have hExp : (fun j => Λ (g n) *ᵥ axialCircularVector (a j)) = fun j =>
        ∑ b, axialCircularCoeff (Λ (g n) *ᵥ axialCircularVector (a j)) b •
          axialCircularVector b := by
      funext j
      exact (axial_circular_expand _).symm
    rw [hExp, O.map_sum]
    simp only [LinearMap.sum_apply, inner_sum]
    change _ = ∑ β, c n a β * _
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [O.map_smul_univ, LinearMap.smul_apply, inner_smul_right]
    rfl
  refine weinberg_witten_operator_forward_generator m (fun _ => O) (fun _ θ => U (R θ)) p
    (fun n => U F (p n)) (fun _ θ => hUnitary (R θ)) hp
    (fun n θ => weinberg_witten_flip_phase m U R F hF (p n) (hp n) θ)
    (fun _ θ v x => by rw [hOp, hR]) (fun n => (component n).comp (L n)) Gen u eigenvalue
    hu hEigen hCharge ?_
  simpa only [LinearMap.comp_apply, hTransport] using hLimit

end Coelestis.QuantumFieldTheory
