import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fields, couplings and quartic potential

The cyclic Gram entries follow Lavoura and Milagre, arXiv:2611.05475v1. The predicate `C` implements their Eqs. (43)–(47), including the strict activation tests.
-/

namespace A4Proof

/-- A complex Higgs doublet `χ ∈ ℂ²`, represented in real coordinates as `(a + i b, c + i d)`. -/
structure Doublet where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Real part of the Hermitian inner product `χ₁† χ₂`. -/
def re (u v : Doublet) : ℝ :=
  u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d

/-- Imaginary part of the Hermitian inner product `χ₁† χ₂`. -/
def im (u v : Doublet) : ℝ :=
  u.a * v.b - u.b * v.a + u.c * v.d - u.d * v.c

/-- Five real quartic couplings `(Λ₀, Λ₁, Λ₂, Λ₃, Λ₄) ∈ ℝ⁵`. -/
structure Couplings where
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  l3 : ℝ
  l4 : ℝ

/-- Auxiliary quantity `R = √((Λ₁ - Λ₂)² + Λ₄²)`. -/
noncomputable def radius (l : Couplings) : ℝ :=
  Real.sqrt ((l.l1 - l.l2) ^ 2 + l.l4 ^ 2)

/-- Discriminant `Δ = 4 Λ₁ Λ₂ - Λ₄²`. -/
def discriminant (l : Couplings) : ℝ :=
  4 * l.l1 * l.l2 - l.l4 ^ 2

/-- Auxiliary quantity `T₊ = 3 Λ₁ + Λ₂ + √3 Λ₄`. -/
noncomputable def Tplus (l : Couplings) : ℝ :=
  3 * l.l1 + l.l2 + Real.sqrt 3 * l.l4

/-- Auxiliary quantity `T₋ = 3 Λ₁ + Λ₂ - √3 Λ₄`. -/
noncomputable def Tminus (l : Couplings) : ℝ :=
  3 * l.l1 + l.l2 - Real.sqrt 3 * l.l4

/-- Smaller eigenvalue `s = λ_min(M) = (Λ₁ + Λ₂ - R) / 2` of the off-diagonal block `M`. -/
noncomputable def low (l : Couplings) : ℝ :=
  (l.l1 + l.l2 - radius l) / 2

/-- Larger eigenvalue `λ_max(M) = (Λ₁ + Λ₂ + R) / 2` of the off-diagonal block `M`. -/
noncomputable def high (l : Couplings) : ℝ :=
  (l.l1 + l.l2 + radius l) / 2

/-- Single off-diagonal pair contribution `Λ₁ r² + Λ₂ i² + Λ₄ r i` for `G_ij = r + i·s`. -/
def edge (l : Couplings) (r i : ℝ) : ℝ :=
  l.l1 * r ^ 2 + l.l2 * i ^ 2 + l.l4 * r * i

/-- Unnormalized quartic potential `V₄(Λ; χ₁, χ₂, χ₃)` (Eq. (3)),
with cyclic pair order `(1, 2), (2, 3), (3, 1)`. -/
noncomputable def potential (l : Couplings) (u v w : Doublet) : ℝ :=
  let n1 := re u u
  let n2 := re v v
  let n3 := re w w
  (l.l0 + l.l3) / 3 * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2)
  + (2 * l.l0 - l.l3) / 3 * (n1 * n2 + n2 * n3 + n3 * n1)
  + edge l (re u v) (im u v)
  + edge l (re v w) (im v w)
  + edge l (re w u) (im w u)

/-- Eq. (43a): `Λ₀ + Λ₃ ≥ 0`. -/
def cond43a (l : Couplings) : Prop :=
  0 ≤ l.l0 + l.l3

/-- Eq. (43b): `Λ₀ + Λ₁ ≥ 0`. -/
def cond43b (l : Couplings) : Prop :=
  0 ≤ l.l0 + l.l1

/-- Eq. (43c): `Λ₀ + (Λ₁ + 3 Λ₂ - √3 |Λ₄|) / 4 ≥ 0`. -/
noncomputable def cond43c (l : Couplings) : Prop :=
  0 ≤ l.l0 + (l.l1 + 3 * l.l2 - Real.sqrt 3 * |l.l4|) / 4

/-- Eq. (43d): `Λ₀ + Λ₃ / 4 + 3 (Λ₁ + Λ₂ - R) / 8 ≥ 0`. -/
noncomputable def cond43d (l : Couplings) : Prop :=
  0 ≤ l.l0 + l.l3 / 4 + 3 * (l.l1 + l.l2 - radius l) / 8

/-- Eq. (43e): `Λ₀ + Λ₃ / 4 ≥ 0`. -/
def cond43e (l : Couplings) : Prop :=
  0 ≤ l.l0 + l.l3 / 4

/-- Eq. (44): if `|Λ₄| < 2 √3 Λ₂`, then `Λ₀ + Δ / (16 Λ₂) ≥ 0`. -/
noncomputable def cond44 (l : Couplings) : Prop :=
  |l.l4| < 2 * Real.sqrt 3 * l.l2 → 0 ≤ l.l0 + discriminant l / (16 * l.l2)

/-- Eq. (45): if `|3 (Λ₂ - Λ₁) - √3 Λ₄| < 3 T₋`, then `Λ₀ + Δ / (4 T₋) ≥ 0`. -/
noncomputable def cond45 (l : Couplings) : Prop :=
  |3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4| < 3 * Tminus l →
    0 ≤ l.l0 + discriminant l / (4 * Tminus l)

/-- Eq. (46): if `|3 (Λ₂ - Λ₁) + √3 Λ₄| < 3 T₊`, then `Λ₀ + Δ / (4 T₊) ≥ 0`. -/
noncomputable def cond46 (l : Couplings) : Prop :=
  |3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4| < 3 * Tplus l →
    0 ≤ l.l0 + discriminant l / (4 * Tplus l)

/-- Eq. (47): if `Λ₃ > max(0, 2 Λ₀)`, then
`max(-Λ₁ - Λ₂ - 2 Λ₃, Λ₁ + Λ₂ + 6 Λ₀ Λ₃ / (Λ₀ + Λ₃)) ≥ R`. -/
noncomputable def cond47 (l : Couplings) : Prop :=
  max 0 (2 * l.l0) < l.l3 →
    radius l ≤ max (-l.l1 - l.l2 - 2 * l.l3)
      (l.l1 + l.l2 + 6 * l.l0 * l.l3 / (l.l0 + l.l3))

/-- Full Lavoura–Milagre coupling criterion `C(Λ)` combining Eqs. (43a)–(43e) and (44)–(47). -/
structure C (l : Couplings) : Prop where
  h43a : cond43a l
  h43b : cond43b l
  h43c : cond43c l
  h43d : cond43d l
  h43e : cond43e l
  h44 : cond44 l
  h45 : cond45 l
  h46 : cond46 l
  h47 : cond47 l

/-- The main BFB sufficiency conjecture (Lavoura & Milagre, arXiv:2611.05475v1, Section 4):
every coupling vector satisfying `C(Λ)` yields a nonnegative quartic potential on all of `(ℂ²)³`. -/
def MainConjecture : Prop :=
  ∀ (l : Couplings), C l → ∀ (u v w : Doublet), 0 ≤ potential l u v w

end A4Proof
