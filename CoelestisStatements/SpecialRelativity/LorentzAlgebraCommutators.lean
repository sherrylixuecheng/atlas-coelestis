import Physlib.Relativity.LorentzAlgebra.Basic

/-!
# Commutation relations of the Lorentz algebra so(1,3) (SR-08 extension)

**Theory.** The Lie algebra of the Lorentz group is spanned by three rotation generators `J_i`
and three boost generators `K_i`, with
`[J_i, J_j] = ε_ijk J_k`, `[J_i, K_j] = ε_ijk K_k` and `[K_i, K_j] = -ε_ijk J_k`
(summation over `k`). The minus sign in the last relation is the signature of the Lorentz
algebra: two boosts in different directions compose to a rotation (Thomas–Wigner rotation at
the infinitesimal level).

**Setting and conventions.**
* The algebra is physlib's `lorentzAlgebra`, Mathlib's `so'(1,3)`: real `4 × 4` matrices indexed
  by `Fin 1 ⊕ Fin 3` with `Aᵀ η = -η A`, where `η = diag(1, -1, -1, -1)` is physlib's
  `minkowskiMatrix` (mostly-minus signature). Index `Sum.inl 0` is time and `Sum.inr i`,
  `i = 0, 1, 2`, are the spatial axes `x, y, z`. Matrices act on contravariant components `x^μ`.
* Generators are real (anti-Hermitian, mathematicians') generators with no factor `i`; the
  bracket is the matrix commutator `⁅A, B⁆ = A B - B A`.
* `ε` is `leviCivita3` with `ε_012 = 1`.
* `J_i` (`rotationGen i`) is zero outside the spatial block, with `(J_i)_{jk} = -ε_ijk`; so
  `exp (θ J_i)` rotates by `θ` about axis `i` in the right-handed sense.
* `K_i` (`boostGen i`) has `(K_i)_{0i} = (K_i)_{i0} = 1` and all other entries zero; so
  `exp (ζ K_i)` is the boost `t' = t cosh ζ + x_i sinh ζ`, `x_i' = x_i cosh ζ + t sinh ζ`.
* Physicists' Hermitian generators `𝒥_i = i J_i`, `𝒦_i = i K_i` satisfy the same relations with
  an extra factor `i` on the right-hand sides.

**Assumptions.** None beyond the definitions: all statements are identities of explicit
matrices.

**Version.** Proper Lorentz algebra in `1 + 3` dimensions, defining (vector) representation.
Membership of the generators is shown through physlib's `lorentzAlgebra.mem_iff`. The file also
shows that the six generators span the algebra.

**Not covered.** Linear independence of the six generators (so the dimension count 6), other
spacetime dimensions, the spinor representations and `sl(2, ℂ)` decomposition `J ± i K`, the
Poincaré algebra with translation generators, and the exponential map to the Lorentz group.

Catalogue id: extension of SR-08.
-/

set_option autoImplicit false

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Coelestis.SpecialRelativity

/-- The three-index Levi-Civita symbol on spatial indices, with `ε_012 = 1`:
`ε_{i,i+1,i+2} = 1`, `ε_{i,i+2,i+1} = -1` (indices mod 3), and `0` when two indices agree. -/
noncomputable def leviCivita3 (i j k : Fin 3) : ℝ :=
  if j = i + 1 ∧ k = i + 2 then 1 else if j = i + 2 ∧ k = i + 1 then -1 else 0

/-- Rotation generator `J_i`: `(J_i)_{jk} = -ε_ijk` on the spatial block, zero elsewhere. -/
noncomputable def rotationGen (i : Fin 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | Sum.inr j, Sum.inr k => -leviCivita3 i j k
    | _, _ => 0

/-- Boost generator `K_i`: `(K_i)_{0i} = (K_i)_{i0} = 1`, all other entries zero. -/
noncomputable def boostGen (i : Fin 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | Sum.inl _, Sum.inr k => if k = i then 1 else 0
    | Sum.inr j, Sum.inl _ => if j = i then 1 else 0
    | _, _ => 0

/-- Each rotation generator lies in the Lorentz algebra. -/
theorem rotationGen_mem (i : Fin 3) : rotationGen i ∈ lorentzAlgebra := by
  sorry

/-- Each boost generator lies in the Lorentz algebra. -/
theorem boostGen_mem (i : Fin 3) : boostGen i ∈ lorentzAlgebra := by
  sorry

/-- The rotation generator `J_i` as an element of `lorentzAlgebra`. -/
noncomputable def rotation (i : Fin 3) : lorentzAlgebra :=
  ⟨rotationGen i, rotationGen_mem i⟩

/-- The boost generator `K_i` as an element of `lorentzAlgebra`. -/
noncomputable def boost (i : Fin 3) : lorentzAlgebra :=
  ⟨boostGen i, boostGen_mem i⟩

/-- **Rotations close among themselves:** `[J_i, J_j] = ε_ijk J_k`. -/
theorem lie_rotation_rotation (i j : Fin 3) :
    ⁅rotation i, rotation j⁆ = ∑ k, leviCivita3 i j k • rotation k := by
  sorry

/-- **Boosts transform as a vector under rotations:** `[J_i, K_j] = ε_ijk K_k`. -/
theorem lie_rotation_boost (i j : Fin 3) :
    ⁅rotation i, boost j⁆ = ∑ k, leviCivita3 i j k • boost k := by
  sorry

/-- **Two boosts commute to a rotation:** `[K_i, K_j] = -ε_ijk J_k`. -/
theorem lie_boost_boost (i j : Fin 3) :
    ⁅boost i, boost j⁆ = -∑ k, leviCivita3 i j k • rotation k := by
  sorry

/-- **The six generators span so(1,3):** every element of the Lorentz algebra is a real linear
combination of `J_0, J_1, J_2, K_0, K_1, K_2`. -/
theorem exists_eq_sum_rotation_boost (A : lorentzAlgebra) :
    ∃ α β : Fin 3 → ℝ, A = ∑ i, α i • rotation i + ∑ i, β i • boost i := by
  sorry

end Coelestis.SpecialRelativity
