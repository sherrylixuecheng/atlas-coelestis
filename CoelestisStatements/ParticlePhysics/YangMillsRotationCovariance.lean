import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CoelestisShared.ParticlePhysics.RotationL2

set_option autoImplicit false

/-!
# PP-13: rotation covariance of the sector operator `-D² - e` on a `C² ∩ L²` core

Eighth step of the PP-13 derivation chain. It addresses the frame-covariance input at the level of
the differential operator: the rotation unitary of `L²(ℝⁿ)` intertwines `-D² - e` for a constant
field `F` with `-D² - e` for its rotation `QᵀFQ` on `C²` vectors. This is an intertwining on a core,
not a unitary equivalence of self-adjoint operators, and it is not linked to the heat trace
`sectorHeatTrace`, whose rotation invariance is proved separately from the field invariants.

* **The operator.** For a constant real field `F` on `ℝⁿ` the Fock–Schwinger gauge
  `A_ν(x) = -½ Σ_μ F_νμ x_μ` (`fockSchwingerPotential`) has field strength
  `∂_μ A_ν - ∂_ν A_μ = F_μν` when `F` is antisymmetric (`fockSchwinger_fieldStrength`). The
  covariant derivative is `D_v ψ = ∂_v ψ + i ⟨A, v⟩ ψ` (`ymCovDeriv`) and the sector operator is
  `-Σ_μ D_μ D_μ - e` (`covLaplacian`), acting on functions `ℝⁿ → ℂ`.
* **First-order covariance.** For orthogonal `Q`, `D^{QᵀFQ}_v (ψ ∘ Q) = (D^F_{Qv} ψ) ∘ Q` for every
  function `ψ` (`covDeriv_rotation`).
* **Second-order covariance.** For `C²` functions `D_v D_w ψ` is bilinear in `(v, w)`, and the sum
  over the rotated orthonormal frame equals the sum over the standard one, so
  `(-D² - e)_{QᵀFQ} (ψ ∘ Q) = ((-D² - e)_F ψ) ∘ Q` (`covLaplacian_rotation`); `ψ ∘ Q` is again
  `C²` (`contDiff_comp_rotation`).
* **The unitary.** An orthogonal rotation preserves Lebesgue measure
  (`rotation_measurePreserving`), so `(Uψ)(x) = ψ(Qx)` is a linear isometry equivalence of
  `L²(ℝⁿ)` with inverse the rotation by `Qᵀ` (`rotationL2`, `rotationL2_coeFn`,
  `rotation_comp_rotation`). `rotationL2` and the two lemmas it embeds live in
  `CoelestisShared.ParticlePhysics.RotationL2`, one copy for both trees. For each `C²` function
  `ψ` with `ψ, (-D² - e)_F ψ ∈ L²`, `U` carries `ψ` and `(-D² - e)_F ψ` to `ψ ∘ Q` and
  `(-D² - e)_{QᵀFQ}(ψ ∘ Q)`, both again in `L²`
  (`covLaplacian_rotation_intertwines_L2`).

Setting: flat Euclidean `ℝⁿ` (`Fin n → ℝ`) with Lebesgue measure, a constant field, Fock–Schwinger
gauge, natural units. Not covered: unitary equivalence of operators (no closures, domains or
self-adjointness are formalized; the intertwining is proved vector by vector on `C² ∩ L²`, and
that `U` maps this set onto the corresponding set for `QᵀFQ` is not stated as a theorem); other
gauges (gauge covariance is a separate statement); the heat semigroup of a closure, and any link
between `covLaplacian` or `rotationL2` and `sectorHeatTrace` or `torusEigenvalue`.
-/

namespace Coelestis.ParticlePhysics

open Matrix MeasureTheory

variable {n : ℕ}

/-- Fock–Schwinger gauge potential of a constant field `F`: `A_ν(x) = -½ Σ_μ F_νμ x_μ`. -/
noncomputable def fockSchwingerPotential (F : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  (-(1 / 2 : ℝ)) • (F *ᵥ x)

/-- Covariant derivative along `v` in the Fock–Schwinger gauge:
  `D_v ψ(x) = ∂_v ψ(x) + i ⟨A(x), v⟩ ψ(x)`. -/
noncomputable def ymCovDeriv (F : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  fun x => fderiv ℝ ψ x v + Complex.I * ((fockSchwingerPotential F x ⬝ᵥ v : ℝ) : ℂ) * ψ x

/-- The sector operator `-D² - e` (covariant Laplacian of the constant field `F`, shifted by the
  constant spin coupling `e`), acting on functions `ℝⁿ → ℂ`. -/
noncomputable def covLaplacian (F : Matrix (Fin n) (Fin n) ℝ) (e : ℝ) (ψ : (Fin n → ℝ) → ℂ) :
    (Fin n → ℝ) → ℂ :=
  fun x => -(∑ μ, ymCovDeriv F (Pi.single μ 1) (ymCovDeriv F (Pi.single μ 1) ψ) x) - (e : ℂ) * ψ x

/-- The rotation `x ↦ Qx` of `ℝⁿ` for an orthogonal matrix `Q`, as a continuous linear
  equivalence with inverse `x ↦ Qᵀx`. -/
noncomputable def rotationCLE (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.ofLinearMap Q.mulVecLin Qᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, mul_eq_one_comm.mp hQ, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hQ, Matrix.mulVecLin_one])).toContinuousLinearEquiv

theorem rotationCLE_apply (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (x : Fin n → ℝ) :
    rotationCLE Q hQ x = Q *ᵥ x := rfl

/-- **Field strength of the gauge.** For antisymmetric `F`, the Fock–Schwinger potential has
  `∂_μ A_ν - ∂_ν A_μ = F_μν`. -/
theorem fockSchwinger_fieldStrength (F : Matrix (Fin n) (Fin n) ℝ) (hAnti : Fᵀ = -F)
    (x : Fin n → ℝ) (μ ν : Fin n) :
    fderiv ℝ (fun y => fockSchwingerPotential F y ν) x (Pi.single μ 1) -
      fderiv ℝ (fun y => fockSchwingerPotential F y μ) x (Pi.single ν 1) = F μ ν := by
  sorry

/-- **First-order covariance** (no regularity needed): the covariant derivative of the rotated
  field acting on the rotated function is the rotated covariant derivative along the rotated
  direction, `D^{QᵀFQ}_v (ψ ∘ Q) = (D^F_{Qv} ψ) ∘ Q`. -/
theorem covDeriv_rotation (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (v : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) :
    ymCovDeriv (Qᵀ * F * Q) v (fun x => ψ (Q *ᵥ x)) = fun x => ymCovDeriv F (Q *ᵥ v) ψ (Q *ᵥ x) := by
  sorry

/-- **Covariance of the sector operator** on `C²` functions: rotating the field by `Q` and the
  function by `Q` intertwines the operators, `(-D² - e)_{QᵀFQ} (ψ ∘ Q) = ((-D² - e)_F ψ) ∘ Q`. -/
theorem covLaplacian_rotation (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (e : ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) :
    covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x)) = fun x => covLaplacian F e ψ (Q *ᵥ x) := by
  sorry

/-- The `C²` core is carried onto itself: `ψ ∘ Q` is `C²` whenever `ψ` is. -/
theorem contDiff_comp_rotation (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (fun x => ψ (Q *ᵥ x)) := by
  sorry

theorem rotationL2_coeFn (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (g : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    rotationL2 Q hQ g =ᵐ[volume] fun x => g (Q *ᵥ x) := by
  sorry

/-- **The rotation unitary intertwines the sector operators on a `C² ∩ L²` vector.** For one
  `C²` function `ψ` with `ψ, (-D² - e)_F ψ ∈ L²`, the functions `ψ ∘ Q` and
  `(-D² - e)_{QᵀFQ}(ψ ∘ Q)` are in `L²`, and the unitary `U` of the rotation carries the `L²`
  classes of `ψ` and `(-D² - e)_F ψ` to theirs: `U (-D² - e)_F ψ = (-D² - e)_{QᵀFQ} U ψ`. This is
  an intertwining on a core, not a unitary equivalence of operators: no closure or
  self-adjointness is involved. -/
theorem covLaplacian_rotation_intertwines_L2 (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (e : ℝ) (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) (hψL2 : MemLp ψ 2 volume)
    (hΔL2 : MemLp (covLaplacian F e ψ) 2 volume) :
    ∃ (hψL2' : MemLp (fun x => ψ (Q *ᵥ x)) 2 volume)
      (hΔL2' : MemLp (covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x))) 2 volume),
      rotationL2 Q hQ (hψL2.toLp ψ) = hψL2'.toLp _ ∧
      rotationL2 Q hQ (hΔL2.toLp _) = hΔL2'.toLp _ := by
  sorry

end Coelestis.ParticlePhysics
