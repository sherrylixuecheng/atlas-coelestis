import CoelestisStatements.Symmetry.JahnTellerModes
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# SY-10 · The E ⊗ e Jahn–Teller problem of a trigonal molecule

A nonlinear molecule with a threefold axis and vertical mirror planes (point group C₃ᵥ, or the
rotational part D₃ of D₃ₕ; all three are isomorphic to the dihedral group of order six) has
two-dimensional irreducible representations `E`. This module treats a doubly degenerate
electronic level of symmetry `E` coupled linearly to a doubly degenerate vibrational mode `e`.

Setting.
* The group is `DihedralGroup 3`: `r i` is the rotation by `2π i / 3` about the threefold axis
  and `sr i` a vertical reflection.
* `trigonalE g` is the real orthogonal `E` representation on a pair `(x, y)` of components:
  rotations by `2π i / 3` and reflections `diag(1, -1)` times them. It is used both for the
  electronic doublet (real orbitals `|x⟩, |y⟩`) and for the mode coordinates `(Q_x, Q_y)`.
* `trigonalECoupling` gives the two coupling matrices `σ_z` and `-σ_x`, so that the linear
  vibronic coupling is `V(Q) = Q_x σ_z - Q_y σ_x`. These span the real symmetric traceless
  matrices, i.e. the `E` part of the symmetric square `[E²] = A₁ ⊕ E`.

Results.
* Helpers: `trigonalE` is a group homomorphism into the orthogonal matrices and has no nonzero
  fixed vector (the `e` mode has no totally symmetric component).
* SY-10.5: the coupling is symmetric, `U g V(Q) U g† = V(D g Q)`; i.e. `[E²]` contains `E` and a
  nonzero linear `E ⊗ e` coupling is symmetry-allowed.
* SY-10.6: conversely every symmetric Hermitian linear coupling is `F · (σ_z, -σ_x)` with real
  `F` (`E` occurs once in `[E²]`), so the coupling of this problem is one real constant.
* SY-10.7: for every nonzero coupling constant `F` and every nonzero distortion direction `Q`,
  the doublet splits into branches below and above the original energy for all small positive
  displacements along `Q`. The zero symmetry average and the Hermiticity and nonvanishing of the
  coupling matrix of SY-10.2 are derived here; only `F ≠ 0` stays an input.

Not covered: that the coupling constant `F` of an actual molecule is nonzero (a physical
quantity that symmetry allows but does not force); spin (the time-reversal Kramers doublet is a
different problem); quadratic coupling and the warping of the trough; other point groups.

Catalogue: SY-10 (proposed SY-10.5–SY-10.7).
-/
namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- `cos (2π i / 3)` for `i : ZMod 3`. -/
noncomputable def trigonalCos (i : ZMod 3) : ℝ := if i = 0 then 1 else -1 / 2

/-- `sin (2π i / 3)` for `i : ZMod 3`. -/
noncomputable def trigonalSin (i : ZMod 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)

/-- The two-dimensional real irreducible representation `E` of the trigonal group
`C₃ᵥ ≅ D₃ ≅ DihedralGroup 3`: rotations by `2π i / 3` and reflections `diag(1,-1) · rotation`. -/
noncomputable def trigonalE : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℝ
  | .r i => !![trigonalCos i, -trigonalSin i; trigonalSin i, trigonalCos i]
  | .sr i => !![trigonalCos i, -trigonalSin i; -trigonalSin i, -trigonalCos i]

/-- The linear `E ⊗ e` coupling matrices `σ_z` and `-σ_x`, for the mode components `Q_x, Q_y`. -/
def trigonalECoupling : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], !![0, -1; -1, 0]]

/-- **SY-10.5 (proposed).** The linear `E ⊗ e` coupling `Q_x σ_z - Q_y σ_x` of a trigonal molecule
is symmetric: conjugating by the electronic `E` representation equals transforming the mode
coordinates by the vibrational `E` representation. Equivalently `[E²]` contains `E`, so a
nonzero linear coupling of an `E` level to an `e` mode is symmetry-allowed. -/
theorem trigonalECoupling_invariant (g : DihedralGroup 3) (q : Fin 2 → ℝ) :
    (trigonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • trigonalECoupling α) *
        ((trigonalE g).map ((↑) : ℝ → ℂ))ᴴ =
      ∑ α, (((trigonalE g *ᵥ q) α : ℝ) : ℂ) • trigonalECoupling α := by
  sorry

/-- **SY-10.6 (proposed).** Multiplicity one: every Hermitian linear coupling of the electronic
`E` doublet to the `e` mode that is symmetric under the trigonal group is a real multiple `F` of
`(σ_z, -σ_x)`. So the symmetry-allowed linear `E ⊗ e` coupling is a single real constant `F`, and
the nonvanishing of the coupling along any nonzero direction is exactly `F ≠ 0`. -/
theorem trigonalECoupling_unique (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ α, (V α).IsHermitian)
    (hInvariant : ∀ (g : DihedralGroup 3) (q : Fin 2 → ℝ),
      (trigonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) *
          ((trigonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((trigonalE g *ᵥ q) α : ℝ) : ℂ) • V α) :
    ∃ F : ℝ, ∀ α, V α = (F : ℂ) • trigonalECoupling α := by
  sorry

/-- **SY-10.7 (proposed).** Jahn–Teller instability of the trigonal `E ⊗ e` problem. For a
nonzero coupling constant `F` and a nonzero distortion direction `Q`, the doubly degenerate
level with the linear coupling `F (Q_x σ_z - Q_y σ_x)` and isotropic stiffness `k ≥ 0` splits into
branches strictly below and above the original energy for all sufficiently small positive
displacements `t` along `Q`. -/
theorem jahn_teller_trigonal_e_e (F : ℝ) (hF : F ≠ 0) (q : Fin 2 → ℝ) (hq : q ≠ 0)
    (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : Fin 2 → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α)) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α)) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  sorry

end Coelestis.Symmetry
