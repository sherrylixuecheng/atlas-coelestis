import Coelestis.Elasticity.SchmidLaw
import Mathlib.LinearAlgebra.CrossProduct

/-!
# EA-11 · Peach–Koehler force on a dislocation line (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/PeachKoehler.lean`, under the same
names. Catalogue id EA-11.

**Proof sketch.** For a symmetric stress `σ`, `b · (σ A) = (σ b) · A`; with the swept-area vector
`A = ξ × δx` the scalar triple product gives `(σ b) · (ξ × δx) = ((σ b) × ξ) · δx`, which is the
work identity. Testing against the basis vectors gives uniqueness of the force. The glide
component follows from the quadruple-product identity
`(a × ξ) · (n × ξ) = (a · n)(ξ · ξ) − (a · ξ)(ξ · n)`. The glide/climb decomposition uses the
vector triple product on the orthonormal frame `ξ`, `n`, `m = n × ξ`:
`m × (v × m) = v − (v · m) m = (v · ξ) ξ + (v · n) n`. A pure shear on the slip system sends
`β s` to `τ β n`, and a hydrostatic stress `−p 1` sends `b` to `−p b`.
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

/-- For a symmetric matrix, `b · (σ v) = (σ b) · v`. -/
private theorem dot_mulVec_symm (σ : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : σᵀ = σ)
    (b v : Fin 3 → ℝ) : b ⬝ᵥ (σ *ᵥ v) = (σ *ᵥ b) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hSymm]

/-- **Peach–Koehler work identity.** For a symmetric stress tensor `σ`, the work done when the
segment is displaced by `δx` equals `F · δx` with the Peach–Koehler force `F = (σ b) × ξ`. -/
theorem dislocationWork_eq (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ δx : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) : dislocationWork σ b ξ δx = peachKoehlerForce σ b ξ ⬝ᵥ δx := by
  rw [dislocationWork, dot_mulVec_symm σ hSymm, triple_product_permutation,
    triple_product_permutation, dotProduct_comm, peachKoehlerForce]

/-- **The Peach–Koehler force is the unique work-conjugate force.** For a symmetric stress, a
vector `F` satisfies `δW = F · δx` for every displacement `δx` exactly when `F = (σ b) × ξ`. -/
theorem peachKoehlerForce_unique (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ F : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) :
    (∀ δx : Fin 3 → ℝ, dislocationWork σ b ξ δx = F ⬝ᵥ δx) ↔ F = peachKoehlerForce σ b ξ := by
  constructor
  · intro hWork
    ext i
    have hi := hWork (Pi.single i 1)
    rw [dislocationWork_eq σ b ξ _ hSymm] at hi
    simpa [dotProduct_single] using hi.symm
  · rintro rfl δx
    exact dislocationWork_eq σ b ξ δx hSymm

/-- **No force along the line.** The Peach–Koehler force is perpendicular to the line element:
`F · ξ = 0`. -/
theorem peachKoehlerForce_dot_line (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ : Fin 3 → ℝ) :
    peachKoehlerForce σ b ξ ⬝ᵥ ξ = 0 := by
  rw [peachKoehlerForce, dotProduct_comm, dot_cross_self]

/-- **Glide component.** For a symmetric stress, a unit line direction `ξ` and a slip-plane normal
`n` perpendicular to the line, the component of the force along the in-plane direction `n × ξ`
normal to the line is the resolved shear stress `b · (σ n)` (for `b = |b| s` this is `τ |b|`,
with `τ = s · (σ n)` as in EA-07). -/
theorem peachKoehlerForce_glide (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ n : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) (hξ : ξ ⬝ᵥ ξ = 1) (hnξ : n ⬝ᵥ ξ = 0) :
    peachKoehlerForce σ b ξ ⬝ᵥ (n ⨯₃ ξ) = resolvedShearStress σ b n := by
  rw [peachKoehlerForce, cross_dot_cross, hξ, dotProduct_comm ξ n, hnξ, resolvedShearStress,
    dot_mulVec_symm σ hSymm]
  ring

/-- Orthonormal-frame expansion: for orthonormal `ξ`, `n` and `m = n × ξ`,
`v = (v · ξ) ξ + (v · n) n + (v · m) m`. -/
private theorem frame_expand (v ξ n : Fin 3 → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hn : n ⬝ᵥ n = 1)
    (hnξ : n ⬝ᵥ ξ = 0) :
    v = (v ⬝ᵥ ξ) • ξ + (v ⬝ᵥ n) • n + (v ⬝ᵥ (n ⨯₃ ξ)) • (n ⨯₃ ξ) := by
  have hξn : ξ ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hnξ
  have hmm : (n ⨯₃ ξ) ⬝ᵥ (n ⨯₃ ξ) = 1 := by
    rw [cross_dot_cross, hn, hξ, hnξ, hξn]; ring
  have hmn : (n ⨯₃ ξ) ⨯₃ n = ξ := by
    rw [cross_cross_eq_smul_sub_smul, hn, hξn]; simp
  have hmξ : (n ⨯₃ ξ) ⨯₃ ξ = -n := by
    rw [cross_cross_eq_smul_sub_smul, hnξ, hξ]; simp
  -- `m × (v × m)` computed two ways.
  have h1 := cross_cross_eq_smul_sub_smul' (n ⨯₃ ξ) v (n ⨯₃ ξ)
  have h2 : v ⨯₃ (n ⨯₃ ξ) = (v ⬝ᵥ ξ) • n - (n ⬝ᵥ v) • ξ :=
    cross_cross_eq_smul_sub_smul' v n ξ
  rw [h2, map_sub, map_smul, map_smul, hmn, hmξ, hmm, one_smul, dotProduct_comm v (n ⨯₃ ξ)]
    at h1
  rw [dotProduct_comm v n, dotProduct_comm v (n ⨯₃ ξ)]
  have h3 : v = (v ⬝ᵥ ξ) • ξ + (n ⬝ᵥ v) • n + ((n ⨯₃ ξ) ⬝ᵥ v) • (n ⨯₃ ξ) := by
    rw [smul_neg, sub_neg_eq_add] at h1
    rw [h1]; abel
  exact h3

/-- **Glide/climb decomposition.** For a symmetric stress and orthonormal `ξ` (line direction) and
`n` (slip-plane normal), the Peach–Koehler force is the glide force `b · (σ n)` along the in-plane
direction `n × ξ` plus the climb force `F · n` along the plane normal; it has no component along
the line. -/
theorem peachKoehlerForce_eq_glide_add_climb (σ : Matrix (Fin 3) (Fin 3) ℝ) (b ξ n : Fin 3 → ℝ)
    (hSymm : σᵀ = σ) (hξ : ξ ⬝ᵥ ξ = 1) (hn : n ⬝ᵥ n = 1) (hnξ : n ⬝ᵥ ξ = 0) :
    peachKoehlerForce σ b ξ =
      resolvedShearStress σ b n • (n ⨯₃ ξ) + (peachKoehlerForce σ b ξ ⬝ᵥ n) • n := by
  conv_lhs => rw [frame_expand (peachKoehlerForce σ b ξ) ξ n hξ hn hnξ]
  rw [peachKoehlerForce_dot_line, peachKoehlerForce_glide σ b ξ n hSymm hξ hnξ, zero_smul,
    zero_add, add_comm]

/-- A pure shear on the slip system maps the slip direction to the plane normal:
`τ (s nᵀ + n sᵀ)(β s) = τ β n` for a unit `s` with `n · s = 0`. -/
private theorem pureShear_mulVec (τ β : ℝ) (s n : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1)
    (hsn : s ⬝ᵥ n = 0) : pureShear τ s n *ᵥ (β • s) = (τ * β) • n := by
  have hns : n ⬝ᵥ s = 0 := by rw [dotProduct_comm]; exact hsn
  have hexp : (vecMulVec s n + vecMulVec n s) *ᵥ s = (n ⬝ᵥ s) • s + (s ⬝ᵥ s) • n := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec, Matrix.add_apply, of_apply, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [pureShear, mulVec_smul, smul_mulVec, hexp, hns, hs, zero_smul, zero_add, one_smul,
    smul_smul, mul_comm β τ]

/-- **Pure shear gives a pure glide force `τ b`.** Under a pure shear `τ` on the slip system with
unit slip direction `s` and plane normal `n` (`s · n = 0`), a dislocation with Burgers vector
`β s` feels `F = τ β (n × ξ)`, for every line direction `ξ` (edge, screw or mixed). -/
theorem peachKoehlerForce_pureShear (τ β : ℝ) (s n ξ : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1)
    (hsn : s ⬝ᵥ n = 0) :
    peachKoehlerForce (pureShear τ s n) (β • s) ξ = (τ * β) • (n ⨯₃ ξ) := by
  rw [peachKoehlerForce, pureShear_mulVec τ β s n hs hsn, map_smul, LinearMap.smul_apply]

/-- **Magnitude `|F| = |τ| |β|`.** If moreover `n` is a unit normal and the unit line direction
`ξ` lies in the slip plane (`n · ξ = 0`), then `F · F = (τ β)²`. -/
theorem peachKoehlerForce_pureShear_sq (τ β : ℝ) (s n ξ : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1)
    (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) (hξ : ξ ⬝ᵥ ξ = 1) (hnξ : n ⬝ᵥ ξ = 0) :
    peachKoehlerForce (pureShear τ s n) (β • s) ξ ⬝ᵥ
        peachKoehlerForce (pureShear τ s n) (β • s) ξ = (τ * β) ^ 2 := by
  rw [peachKoehlerForce_pureShear τ β s n ξ hs hsn, dotProduct_smul, smul_dotProduct,
    cross_dot_cross, hn, hξ, hnξ, dotProduct_comm ξ n, hnξ, smul_eq_mul, smul_eq_mul]
  ring

/-- **Hydrostatic stress.** A hydrostatic pressure `p` (stress `−p 1`) exerts the pure climb force
`F = −p (b × ξ)`. -/
theorem peachKoehlerForce_hydrostatic (p : ℝ) (b ξ : Fin 3 → ℝ) :
    peachKoehlerForce ((-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) b ξ = (-p) • (b ⨯₃ ξ) := by
  rw [peachKoehlerForce, smul_mulVec, one_mulVec, map_smul, LinearMap.smul_apply]

/-- **No hydrostatic force on a screw dislocation.** If the Burgers vector is parallel to the line
(`b = β ξ`), a hydrostatic pressure exerts no force. -/
theorem peachKoehlerForce_hydrostatic_screw (p β : ℝ) (ξ : Fin 3 → ℝ) :
    peachKoehlerForce ((-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (β • ξ) ξ = 0 := by
  rw [peachKoehlerForce_hydrostatic, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
    smul_zero]

end Coelestis.Elasticity
