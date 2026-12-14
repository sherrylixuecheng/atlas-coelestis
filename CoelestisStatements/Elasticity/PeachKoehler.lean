import CoelestisStatements.Elasticity.SchmidLaw
import Mathlib.LinearAlgebra.CrossProduct

/-!
# EA-11 · Peach–Koehler force on a dislocation line (statement)

**Theory.** A dislocation segment with Burgers vector `b` and line element `ξ` in a stress field
`σ` feels the Peach–Koehler force `F = (σ b) × ξ` (Peach and Koehler 1950). It is the force
conjugate to the work done by the stress when the segment moves by `δx`: the segment sweeps the
oriented area `ξ × δx`, across which the material is displaced by `b`, so the work is
`δW = b · σ (ξ × δx)`; for a symmetric `σ` the scalar triple product turns this into
`δW = ((σ b) × ξ) · δx = F · δx`. The force is perpendicular to the line; its component along the
glide direction `n × ξ` in the slip plane (normal `n`) is the resolved shear stress times the
Burgers vector magnitude (`τ b`), the component along `n` is the climb force. A pure shear `τ` on
the slip system gives the pure glide force of magnitude `|τ| |b|`; a hydrostatic pressure `p`
gives the pure climb force `−p (b × ξ)`, which vanishes on a screw dislocation.

**Setting.** Finite-dimensional vector algebra at one point of the line: Cartesian vectors
`Fin 3 → ℝ` with Mathlib's dot product `⬝ᵥ` and cross product `⨯₃`, the stress tensor a real
`3 × 3` matrix. Symmetry of the stress (`σᵀ = σ`, balance of angular momentum) is an explicit
hypothesis where it is used; "unit" and "orthogonal" are explicit hypotheses `v ⬝ᵥ v = 1`,
`u ⬝ᵥ v = 0`. Sign convention of Hirth and Lothe (line sense `ξ`, Burgers vector by the FS/RH
rule), which fixes the swept-area vector as `ξ × δx`. For a unit `ξ`, `F` is the force per unit
length. The resolved shear stress `b · (σ n)` reuses `resolvedShearStress` from EA-07.

**Not covered here.** The stress field of a dislocation itself and the self-force/line tension;
the derivation of the work expression from the elastic energy of the cut-and-weld (Volterra)
construction; curved lines and the force integrated along a loop; image forces near surfaces;
lattice friction (Peierls stress, EA-10) and the dynamics or mobility law that turns the force
into a velocity; the Burgers-vector properties themselves (EA-08).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/PeachKoehler.lean` under the same names.
-/

namespace Coelestis.Elasticity

open Matrix

/-- **Peach–Koehler force** `F = (σ b) × ξ` exerted by the stress tensor `σ` on a dislocation
segment with Burgers vector `b` and line element `ξ` (for a unit tangent `ξ`, the force per unit
length). Sign convention of Hirth and Lothe: `ξ` is the line sense and `b` the Burgers vector
fixed by the FS/RH rule. -/
def peachKoehlerForce (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (σ *ᵥ b) ⨯₃ ξ

/-- Work `δW = b · (σ (ξ × δx))` done by the stress `σ` when the segment with line element `ξ`
and Burgers vector `b` is displaced by `δx`: the segment sweeps the oriented area `ξ × δx`, the
two faces of the swept area are displaced relative to each other by `b`, and `σ (ξ × δx)` is the
traction on that area. -/
def dislocationWork (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ δx : Fin 3 → ℝ) : ℝ :=
  b ⬝ᵥ (σ *ᵥ (ξ ⨯₃ δx))

/-- Pure shear stress of magnitude `τ` on the slip system with slip direction `s` and slip-plane
normal `n`: the symmetric tensor `τ (s nᵀ + n sᵀ)` (the only nonzero stress components in the
frame `s`, `n` are `σ_sn = σ_ns = τ`). -/
def pureShear (τ : ℝ) (s n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  τ • (vecMulVec s n + vecMulVec n s)

/-- **Peach–Koehler work identity.** For a symmetric stress tensor `σ`, the work done when the
segment is displaced by `δx` equals `F · δx` with the Peach–Koehler force `F = (σ b) × ξ`. -/
theorem dislocationWork_eq (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ δx : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) : dislocationWork σ b ξ δx = peachKoehlerForce σ b ξ ⬝ᵥ δx := by
  sorry

/-- **The Peach–Koehler force is the unique work-conjugate force.** For a symmetric stress, a
vector `F` satisfies `δW = F · δx` for every displacement `δx` exactly when `F = (σ b) × ξ`. -/
theorem peachKoehlerForce_unique (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ F : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) :
    (∀ δx : Fin 3 → ℝ, dislocationWork σ b ξ δx = F ⬝ᵥ δx) ↔ F = peachKoehlerForce σ b ξ := by
  sorry

/-- **No force along the line.** The Peach–Koehler force is perpendicular to the line element:
`F · ξ = 0`. -/
theorem peachKoehlerForce_dot_line (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ : Fin 3 → ℝ) :
    peachKoehlerForce σ b ξ ⬝ᵥ ξ = 0 := by
  sorry

/-- **Glide component.** For a symmetric stress, a unit line direction `ξ` and a slip-plane normal
`n` perpendicular to the line, the component of the force along the in-plane direction `n × ξ`
normal to the line is the resolved shear stress `b · (σ n)` (for `b = |b| s` this is `τ |b|`,
with `τ = s · (σ n)` as in EA-07). -/
theorem peachKoehlerForce_glide (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ n : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) (hξ : ξ ⬝ᵥ ξ = 1) (hnξ : n ⬝ᵥ ξ = 0) :
    peachKoehlerForce σ b ξ ⬝ᵥ (n ⨯₃ ξ) = resolvedShearStress σ b n := by
  sorry

/-- **Glide/climb decomposition.** For a symmetric stress and orthonormal `ξ` (line direction) and
`n` (slip-plane normal), the Peach–Koehler force is the glide force `b · (σ n)` along the in-plane
direction `n × ξ` plus the climb force `F · n` along the plane normal; it has no component along
the line. -/
theorem peachKoehlerForce_eq_glide_add_climb (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ n : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) (hξ : ξ ⬝ᵥ ξ = 1) (hn : n ⬝ᵥ n = 1) (hnξ : n ⬝ᵥ ξ = 0) :
    peachKoehlerForce σ b ξ =
      resolvedShearStress σ b n • (n ⨯₃ ξ) + (peachKoehlerForce σ b ξ ⬝ᵥ n) • n := by
  sorry

/-- **Pure shear gives a pure glide force `τ b`.** Under a pure shear `τ` on the slip system with
unit slip direction `s` and plane normal `n` (`s · n = 0`), a dislocation with Burgers vector
`β s` feels `F = τ β (n × ξ)`, for every line direction `ξ` (edge, screw or mixed). -/
theorem peachKoehlerForce_pureShear (τ β : ℝ) (s n ξ : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1)
    (hsn : s ⬝ᵥ n = 0) :
    peachKoehlerForce (pureShear τ s n) (β • s) ξ = (τ * β) • (n ⨯₃ ξ) := by
  sorry

/-- **Magnitude `|F| = |τ| |β|`.** If moreover `n` is a unit normal and the unit line direction
`ξ` lies in the slip plane (`n · ξ = 0`), then `F · F = (τ β)²`. -/
theorem peachKoehlerForce_pureShear_sq (τ β : ℝ) (s n ξ : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1)
    (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) (hξ : ξ ⬝ᵥ ξ = 1) (hnξ : n ⬝ᵥ ξ = 0) :
    peachKoehlerForce (pureShear τ s n) (β • s) ξ ⬝ᵥ
        peachKoehlerForce (pureShear τ s n) (β • s) ξ = (τ * β) ^ 2 := by
  sorry

/-- **Hydrostatic stress.** A hydrostatic pressure `p` (stress `−p 1`) exerts the pure climb force
`F = −p (b × ξ)`. -/
theorem peachKoehlerForce_hydrostatic (p : ℝ) (b ξ : Fin 3 → ℝ) :
    peachKoehlerForce ((-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) b ξ = (-p) • (b ⨯₃ ξ) := by
  sorry

/-- **No hydrostatic force on a screw dislocation.** If the Burgers vector is parallel to the line
(`b = β ξ`), a hydrostatic pressure exerts no force. -/
theorem peachKoehlerForce_hydrostatic_screw (p β : ℝ) (ξ : Fin 3 → ℝ) :
    peachKoehlerForce ((-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (β • ξ) ξ = 0 := by
  sorry

end Coelestis.Elasticity
