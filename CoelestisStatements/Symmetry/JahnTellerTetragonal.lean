import CoelestisStatements.Symmetry.JahnTellerTrigonal

/-!
# SY-10 · The E ⊗ (b₁ + b₂) Jahn–Teller problem of a tetragonal molecule

A nonlinear molecule with point group D₄, C₄ᵥ or D₂d (all three are isomorphic
to the dihedral group of order eight, and D₄ₕ = D₄ × Cᵢ acts on a symmetric square through its
D₄ factor) has one two-dimensional irreducible representation `E`. Its symmetric square is
`[E²] = A₁ ⊕ B₁ ⊕ B₂`: unlike the trigonal case, `E` itself does not occur. A doubly degenerate
electronic level of symmetry `E` therefore admits linear coupling to the one-dimensional modes `b₁`
(transforming like `x² - y²`) and `b₂` (like `xy`), and not at all to an `e` mode.

In the standard axes of C₄ᵥ and D₂d, B₁ transforms as x² − y² and B₂ as xy.
The quarter turn in the xy plane represents C₄ in C₄ᵥ and the planar action of S₄ in D₂d.
Symmetry permits these coefficients to vanish. The instability result requires an active coupling.
Character tables: https://www.acadiau.ca/~bellis/resources/symmetrygrouptheory/ct/C4v.html
and https://www.acadiau.ca/~bellis/resources/symmetrygrouptheory/ct/D2d.html.

Setting.
* The group is `DihedralGroup 4`: `r i` is the rotation by `π i / 2` in the xy plane
  and `sr i` the element `diag(1, -1) · r i` on the `(x, y)` components; `sr 0` and `sr 2`
  fix the `x` and `y` axes (class `C₂'` or `σ_v`), `sr 1` and `sr 3` the diagonals
  (class `C₂''` or `σ_d`).
* `tetragonalE g` is the real orthogonal `E` representation on the electronic doublet.
* `tetragonalB1`, `tetragonalB2` are the characters of `b₁` and `b₂` (`+1` on `C₂'` for `b₁`, as
  in the character table of `Symmetry/DihedralCrystalFieldBranching.lean`), and
  `tetragonalModes g = diag(b₁ g, b₂ g)` the representation on the coordinates `(Q₁, Q₂)` of
  one `b₁` and one `b₂` mode.
* `tetragonalECoupling` gives `σ_z` and `σ_x`, so the linear coupling is `Q₁ σ_z + Q₂ σ_x`.

Results.
* Helpers: `tetragonalE` and `tetragonalModes` are group homomorphisms, `tetragonalE` is
  orthogonal, and the `b₁ ⊕ b₂` multiplet has no nonzero fixed vector (both are
  non-totally-symmetric; the quarter turn acts on it by `-1`).
* SY-10.8: the coupling `Q₁ σ_z + Q₂ σ_x` is symmetric: `[E²]` contains `B₁` and `B₂`.
* SY-10.9: every Hermitian symmetric linear coupling to the `b₁ ⊕ b₂` pair is
  `(F₁ σ_z, F₂ σ_x)` with real `F₁, F₂` (each of `B₁`, `B₂` occurs once in `[E²]`).
* SY-10.10: every linear coupling of the `E` doublet to an `e` mode that is symmetric is zero
  (`E` is not in `[E²]`): the half turn `r 2` acts as `-1` on the electrons, which leaves the
  coupling unchanged, and as `-1` on the mode, which reverses it.
* SY-10.11: for coupling constants `F₁, F₂` and a distortion `Q` with `F α ≠ 0` and `Q α ≠ 0`
  for some `α`, the doublet splits into branches below and above the original energy for all
  small positive displacements along `Q`. The zero symmetry average (via SY-10.3), Hermiticity,
  nonvanishing and degeneracy inputs of SY-10.2 are derived; only the coupling constants are
  inputs.

Not covered: that `F₁` or `F₂` of an actual molecule is nonzero; spin; quadratic coupling;
the cubic `T ⊗ (e + t₂)` problem; the general existence theorem for all point groups.

Catalogue: SY-10 (proposed SY-10.8–SY-10.11).
-/
namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- `cos (π i / 2)` for `i : ZMod 4`. -/
noncomputable def tetragonalCos (i : ZMod 4) : ℝ := if i = 0 then 1 else if i = 2 then -1 else 0

/-- `sin (π i / 2)` for `i : ZMod 4`. -/
noncomputable def tetragonalSin (i : ZMod 4) : ℝ := if i = 1 then 1 else if i = 3 then -1 else 0

/-- `(-1) ^ i = cos (π i)` for `i : ZMod 4`. -/
noncomputable def tetragonalSign (i : ZMod 4) : ℝ := if i = 0 then 1 else if i = 2 then 1 else -1

/-- The two-dimensional real irreducible representation `E` of the tetragonal group
`D₄ ≅ C₄ᵥ ≅ D₂d ≅ DihedralGroup 4`: rotations by `π i / 2` and `diag(1,-1) · rotation`. -/
noncomputable def tetragonalE : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℝ
  | .r i => !![tetragonalCos i, -tetragonalSin i; tetragonalSin i, tetragonalCos i]
  | .sr i => !![tetragonalCos i, -tetragonalSin i; -tetragonalSin i, -tetragonalCos i]

/-- The character of `b₁` (like `x² - y²`): `-1` on quarter turns and on the diagonal
elements `sr 1`, `sr 3`. -/
noncomputable def tetragonalB1 : DihedralGroup 4 → ℝ
  | .r i => tetragonalSign i
  | .sr i => tetragonalSign i

/-- The character of `b₂` (like `xy`): `-1` on quarter turns and on the axial elements
`sr 0`, `sr 2`. -/
noncomputable def tetragonalB2 : DihedralGroup 4 → ℝ
  | .r i => tetragonalSign i
  | .sr i => -tetragonalSign i

/-- The representation `b₁ ⊕ b₂` on the coordinates `(Q₁, Q₂)` of one `b₁` and one `b₂` mode. -/
noncomputable def tetragonalModes (g : DihedralGroup 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![tetragonalB1 g, tetragonalB2 g]

/-- The linear `E ⊗ (b₁ + b₂)` coupling matrices `σ_z` (for `Q₁`) and `σ_x` (for `Q₂`). -/
def tetragonalECoupling : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], !![0, 1; 1, 0]]

/-- **SY-10.8 (proposed).** The linear `E ⊗ (b₁ + b₂)` coupling `Q₁ σ_z + Q₂ σ_x` of a
tetragonal molecule is symmetric: conjugating by the electronic `E` representation equals
transforming the mode coordinates by `b₁ ⊕ b₂`. Equivalently `[E²]` contains `B₁` and `B₂`, so
nonzero linear couplings of an `E` level to a `b₁` and to a `b₂` mode are symmetry-allowed. -/
theorem tetragonalECoupling_invariant (g : DihedralGroup 4) (q : Fin 2 → ℝ) :
    (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • tetragonalECoupling α) *
        ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
      ∑ α, (((tetragonalModes g *ᵥ q) α : ℝ) : ℂ) • tetragonalECoupling α := by
  sorry

/-- **SY-10.9 (proposed).** Every Hermitian linear coupling of the electronic `E` doublet to a
`b₁` and a `b₂` mode that is symmetric under the tetragonal group is `(F₁ σ_z, F₂ σ_x)` with real
`F₁, F₂`: each of `B₁` and `B₂` occurs once in `[E²]`, so the coupling is two real constants. -/
theorem tetragonalECoupling_unique (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ α, (V α).IsHermitian)
    (hInvariant : ∀ (g : DihedralGroup 4) (q : Fin 2 → ℝ),
      (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) *
          ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((tetragonalModes g *ᵥ q) α : ℝ) : ℂ) • V α) :
    ∃ F : Fin 2 → ℝ, ∀ α, V α = (F α : ℂ) • tetragonalECoupling α := by
  sorry

/-- **SY-10.10 (proposed).** In a tetragonal molecule an `E` level has no linear coupling to an
`e` mode: every coupling that is symmetric, with the electronic doublet and the mode both
transforming by `E`, vanishes (`E` is not in `[E²] = A₁ ⊕ B₁ ⊕ B₂`). The half turn `r 2` acts as
`-1` on both, so it fixes the electronic conjugation and reverses the mode coordinates. -/
theorem tetragonal_no_e_coupling (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hInvariant : ∀ (g : DihedralGroup 4) (q : Fin 2 → ℝ),
      (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) *
          ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((tetragonalE g *ᵥ q) α : ℝ) : ℂ) • V α) :
    ∀ α, V α = 0 := by
  sorry

/-- **SY-10.11 (proposed).** Jahn–Teller instability of the tetragonal `E ⊗ (b₁ + b₂)` problem.
For coupling constants `F₁, F₂` and a distortion `Q = (Q₁, Q₂)` with `F α ≠ 0` and `Q α ≠ 0` for
some mode `α`, the doubly degenerate level with the linear coupling `F₁ Q₁ σ_z + F₂ Q₂ σ_x` and
isotropic stiffness `k ≥ 0` splits into branches strictly below and above the original energy
for all sufficiently small positive displacements `t` along `Q`. -/
theorem jahn_teller_tetragonal_e_b (F q : Fin 2 → ℝ) (hActive : ∃ α, F α ≠ 0 ∧ q α ≠ 0)
    (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : Fin 2 → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  sorry

end Coelestis.Symmetry
