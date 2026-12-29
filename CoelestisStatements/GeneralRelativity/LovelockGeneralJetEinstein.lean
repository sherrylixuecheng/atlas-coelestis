import CoelestisStatements.GeneralRelativity.LovelockFourDimEinstein
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# GR-15 · Lovelock's theorem at every positive-definite jet in four dimensions

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6): in four dimensions a second-order natural, symmetric,
divergence-free `(0,2)`-tensor is `α G + Λ g`. Round 7 (`LovelockFourDimEinstein`,
GR-15.26) proved this on the normal slice of jets `(δ, 0, Q)`. This module extends it to
every second-order jet `J = (g, ∂g, ∂²g)` with `g` positive definite (and `∂g`
symmetric in `ab`, `∂²g` symmetric in `ab` and in `ef`), by the two coordinate
normalisations at a point that the paper uses implicitly ("normal coordinates"):

1. **Linear changes** `x = L y`, `L` invertible: the jet transforms with
   `lovelockLinearJet` (every index with `L`), and `A` transforms as a `(0,2)`-tensor
   (`hNatGL`, the round-7 jet-level law extended from `O(4)` to `GL(4)`, on positive
   jets). A positive-definite `g` is brought to `δ` (`Lᵀ g L = 1`, spectral theorem).
2. **Quadratic changes** `x = y + ½ Γ(y, y)` (`Γ^c_{ef}` symmetric in `ef`): the jet of
   the pulled-back metric is computed (`lovelockQuadJet`, a Fréchet-derivative
   computation in the style of round 5's cubic changes) and naturality is stated
   geometrically (`hNatQuad`, the same form as round 5's `hNatural`). The choice
   `Γ = −Γ_{·,··}(∂g)` (Christoffel symbols at `g = δ`) removes `∂g`.

**Einstein tensor of a jet** (contract definitions; conventions of rounds 5–7):
`Γ_{m,ki} = ½ (g_{mi,k} + g_{mk,i} − g_{ki,m})` (`lovelockJetChristoffel`, the bracket of
round 5's `lovelockChristoffel`); `R_abcd = lovelockRiemannJet(∂²g)_abcd +
g^{pq} (Γ_{p,bc} Γ_{q,ad} − Γ_{p,bd} Γ_{q,ac})` (`lovelockJetRiemann`); `Ric_bd = g^{ac}
R_abcd`, `Scal = g^{bd} Ric_bd`, `G = Ric − ½ Scal g` (`g^{··}` the matrix inverse). At
`g = δ`, `∂g = 0` these are round 7's `lovelockRicci`, `lovelockScalar`,
`lovelockEinstein` of `lovelockRiemannJet` (sign: the probe metric `g_00 = 1 + ½ x_1²`
has `Scal = −1`; the jet of `dx² + e^{2x} dy²` has `R_0101 = −1`, `Scal = −2`, see the
tests).

**Results.**
* `lovelock_exists_orthonormalizing`: `g` positive definite ⇒ `∃ L` invertible,
  `Lᵀ g L = δ`.
* `lovelockMetricJet_quadPullback`: the second-order jet at the origin of the
  pull-back of the quadratic metric with jet `J` by `x = y + ½ Γ(y, y)` is
  `lovelockQuadJet Γ J`.
* `lovelock_quadJet_invariant_of_natural`: under `hNatQuad`,
  `A(lovelockQuadJet Γ J) = A(J)` (the Jacobian is `1` at the origin).
* `lovelockJetRiemann_quadJet_unit`: at `g = δ` the Riemann tensor of the jet is
  invariant under quadratic changes.
* GR-15.27 `lovelock_normalize_firstJet` (step 2): at a jet `(δ, P, Q)`,
  `A(δ, P, Q) = A(δ, 0, Q')` and `R(δ, P, Q) = R(Q')` for some `Q'` with the symmetries of
  a second jet.
* `lovelockJetRiemann_linearJet`: the Riemann tensor of a jet is a `(0,4)`-tensor
  under `GL`; `lovelockJetEinstein_linearJet`: the Einstein tensor is a
  `(0,2)`-tensor under `GL`.
* GR-15.28 `lovelock_four_dim_einstein_general`: in four dimensions
  `A(J) = Λ g + α G(J)` at every positive-definite jet with the metric-jet symmetries.

**Smoothness only on positive jets.** Round 7 assumes `A` smooth on the whole jet
space. Together with naturality under `GL` at degenerate jets that would force `α = 0`
(`G` blows up as `g` degenerates), so GR-15.28 assumes `A` smooth, symmetric and
`GL`-natural only on `LovelockPositiveJet` (positive quadratic forms `g`). The proof
applies round 7 to `A ∘ cut`, where `cut` replaces `g` by `δ + χ(|g − δ|²)(g − δ)` with a
smooth bump `χ`; this is `O(4)`-equivariant, the identity near `δ`, and lands in a ball
of positive jets, so `A ∘ cut` satisfies round 7's global hypotheses (the divergence
condition only sees the germ at the origin).

**Assumptions and what is not covered.** `n = 4` (round 7's invariant theory); `hNatGL`
is the jet-level transformation law (as round 7's `hNatLin`), not derived from a
geometric pull-back; `hNatQuad` is stated for jets with positive-definite symmetric `g`
and symmetric `∂g`, `∂²g`; the divergence condition is round 7's (along cubic metrics
through normal jets). Jets with indefinite (Lorentzian) `g` are not covered. A
non-degenerate witness (the Einstein tensor itself satisfying every hypothesis) is not
formalized; the tests give the metric `½(g + gᵀ)` as a witness and known answers for
the curvature of a jet. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Contract definitions (round 8) -/

/-- The quadratic metric field `g_ab + g_{ab,e} x^e + ½ g_{ab,ef} x^e x^f` with prescribed
second-order jet `J = (g, ∂g, ∂²g)` at the origin. -/
noncomputable def lovelockQuadMetric (J : LovelockJet ι) (x : ι → ℝ) (a b : ι) : ℝ :=
  J.1 a b + ∑ e, J.2.1 a b e * x e + 1 / 2 * ∑ e, ∑ f, J.2.2 a b e f * x e * x f

/-- The quadratic coordinate change `x^a = y^a + ½ Γ^a_{ef} y^e y^f`. -/
noncomputable def lovelockQuadChange (Γ : ι → ι → ι → ℝ) (y : ι → ℝ) (a : ι) : ℝ :=
  y a + 1 / 2 * ∑ e, ∑ f, Γ a e f * y e * y f

/-- The second-order jet at the origin of the pull-back of the quadratic metric with jet
`J = (g, P, Q)` by the quadratic change with coefficients `Γ` (`Γ^c_{ef}` symmetric in
`ef`): `g` is unchanged, `P_abe ↦ P_abe + Γ^c_{ae} g_cb + Γ^d_{be} g_ad`, and the second
derivatives acquire the terms quadratic in `Γ`, bilinear in `Γ, P`, and `P_abk Γ^k_{ef}`. -/
noncomputable def lovelockQuadJet (Γ : ι → ι → ι → ℝ) (J : LovelockJet ι) : LovelockJet ι :=
  (J.1, fun a b e => J.2.1 a b e + ∑ c, Γ c a e * J.1 c b + ∑ d, Γ d b e * J.1 a d,
    fun a b e f => 1 / 2 * (J.2.2 a b e f + J.2.2 a b f e) +
      ∑ c, ∑ d, (Γ c a e * Γ d b f + Γ c a f * Γ d b e) * J.1 c d +
      ∑ c, (Γ c a e * J.2.1 c b f + Γ c a f * J.2.1 c b e) +
      ∑ d, (Γ d b e * J.2.1 a d f + Γ d b f * J.2.1 a d e) + ∑ k, J.2.1 a b k * Γ k e f)

/-- Christoffel symbols of the first kind of a jet,
`Γ_{m,ki} = ½ (g_{mi,k} + g_{mk,i} − g_{ki,m})`, the bracket of `lovelockChristoffel`. -/
noncomputable def lovelockJetChristoffel (J : LovelockJet ι) (m k i : ι) : ℝ :=
  1 / 2 * (J.2.1 m i k + J.2.1 m k i - J.2.1 k i m)

/-- Riemann tensor of a jet, all indices down:
`R_abcd = ½ (g_{ad,bc} + g_{bc,ad} − g_{ac,bd} − g_{bd,ac}) + g^{pq} (Γ_{p,bc} Γ_{q,ad} − Γ_{p,bd} Γ_{q,ac})`
(`lovelockRiemannJet` plus the Christoffel-squared term; `g^{pq}` the matrix inverse). -/
noncomputable def lovelockJetRiemann (J : LovelockJet ι) (a b c d : ι) : ℝ :=
  lovelockRiemannJet J.2.2 a b c d + ∑ p, ∑ q, (Matrix.of J.1)⁻¹ p q *
    (lovelockJetChristoffel J p b c * lovelockJetChristoffel J q a d -
      lovelockJetChristoffel J p b d * lovelockJetChristoffel J q a c)

/-- Ricci tensor of a jet, `Ric_bd = g^{ac} R_abcd`. -/
noncomputable def lovelockJetRicci (J : LovelockJet ι) (b d : ι) : ℝ :=
  ∑ a, ∑ c, (Matrix.of J.1)⁻¹ a c * lovelockJetRiemann J a b c d

/-- Scalar curvature of a jet, `g^{bd} Ric_bd`. -/
noncomputable def lovelockJetScalar (J : LovelockJet ι) : ℝ :=
  ∑ b, ∑ d, (Matrix.of J.1)⁻¹ b d * lovelockJetRicci J b d

/-- Einstein tensor of a jet, `G_ij = Ric_ij − ½ Scal g_ij`. -/
noncomputable def lovelockJetEinstein (J : LovelockJet ι) (i j : ι) : ℝ :=
  lovelockJetRicci J i j - 1 / 2 * lovelockJetScalar J * J.1 i j

/-- Jets whose metric part is a positive quadratic form, `∑ v_a g_ab v_b > 0` for `v ≠ 0`
(the domain of positive metrics; `g` need not be symmetric). -/
def LovelockPositiveJet (J : LovelockJet ι) : Prop :=
  ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ a, ∑ b, v a * J.1 a b * v b


/-- `lovelock_exists_orthonormalizing` (step 1): a positive-definite `g` is brought to `δ` by an invertible linear
change of coordinates, `Lᵀ g L = 1`. -/
theorem lovelock_exists_orthonormalizing (g : ι → ι → ℝ) (hg : (Matrix.of g).PosDef) :
    ∃ L : Matrix ι ι ℝ, IsUnit L.det ∧
      lovelockPull2 L g = fun i j => if i = j then 1 else 0 := by
  sorry

/-- The second-order jet at the origin of the pull-back of the quadratic metric
with jet `J` by the quadratic change `x = y + ½ Γ(y, y)` (`Γ^c_{ef}` symmetric in `ef`) is
`lovelockQuadJet Γ J`. -/
theorem lovelockMetricJet_quadPullback (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (J : LovelockJet ι) :
    lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ)) =
      lovelockQuadJet Γ J := by
  sorry

/-- Naturality under quadratic changes (stated geometrically, as the cubic
`hNatural`) makes the tensor invariant under the jet action `lovelockQuadJet`, since the
Jacobian is `1` at the origin. -/
theorem lovelock_quadJet_invariant_of_natural (A : ι → ι → LovelockJet ι → ℝ)
    (hNatQuad : ∀ (J : LovelockJet ι) (Γ : ι → ι → ι → ℝ), (Matrix.of J.1).PosDef →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → (∀ c e f, Γ c e f = Γ c f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockQuadMetric J)))
    (J : LovelockJet ι) (hpos : (Matrix.of J.1).PosDef) (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e)
    (hQab : ∀ a b e f, J.2.2 a b e f = J.2.2 b a e f)
    (hQef : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e)
    (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e) (i j : ι) :
    A i j (lovelockQuadJet Γ J) = A i j J := by
  sorry

/-- Correction to the second derivatives under a quadratic change at the unit metric. -/
noncomputable def lovelockQuadShift (Γ : ι → ι → ι → ℝ) (P : ι → ι → ι → ℝ) (a b e f : ι) : ℝ :=
  ∑ c, (Γ c a e * Γ c b f + Γ c a f * Γ c b e) + ∑ c, (Γ c a e * P c b f + Γ c a f * P c b e) +
    ∑ d, (Γ d b e * P a d f + Γ d b f * P a d e) + ∑ k, P a b k * Γ k e f

/-- At the unit metric, a quadratic change of coordinates (identity Jacobian at
the origin) leaves the curvature of the jet unchanged. -/
theorem lovelockJetRiemann_quadJet_unit (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (P : ι → ι → ι → ℝ) (hP : ∀ a b e, P a b e = P b a e)
    (Q : ι → ι → ι → ι → ℝ) (hQ : ∀ a b e f, Q a b e f = Q a b f e) :
    lovelockJetRiemann (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q)) =
      lovelockJetRiemann ((fun a b => if a = b then 1 else 0), P, Q) := by
  sorry

/-- GR-15.27 (step 2, normal coordinates to first order): at a jet `(δ, P, Q)` with the
usual symmetries the tensor takes the value it has at a normal jet `(δ, 0, Q')`, where
`Q'` has the symmetries of a second jet and `R(δ, P, Q) = R(Q')`. -/
theorem lovelock_normalize_firstJet (A : ι → ι → LovelockJet ι → ℝ)
    (hNatQuad : ∀ (J : LovelockJet ι) (Γ : ι → ι → ι → ℝ), (Matrix.of J.1).PosDef →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → (∀ c e f, Γ c e f = Γ c f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockQuadMetric J)))
    (J : LovelockJet ι) (h1 : J.1 = fun a b => if a = b then 1 else 0)
    (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (hQab : ∀ a b e f, J.2.2 a b e f = J.2.2 b a e f)
    (hQef : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) :
    ∃ Q : ι → ι → ι → ι → ℝ, (∀ a b e f, Q a b e f = Q b a e f) ∧
      (∀ a b e f, Q a b e f = Q a b f e) ∧ lovelockJetRiemann J = lovelockRiemannJet Q ∧
      ∀ i j, A i j J = A i j (lovelockPolyJet Q 0 0) := by
  sorry

/-- The Riemann tensor of a jet transforms as a `(0,4)`-tensor under every
invertible linear change of coordinates. -/
theorem lovelockJetRiemann_linearJet (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (J : LovelockJet ι) :
    lovelockJetRiemann (lovelockLinearJet M J) = lovelockPull4 M (lovelockJetRiemann J) := by
  sorry

/-- The Einstein tensor of a jet transforms as a `(0,2)`-tensor under every
invertible linear change of coordinates. -/
theorem lovelockJetEinstein_linearJet (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (J : LovelockJet ι) :
    lovelockJetEinstein (lovelockLinearJet M J) = lovelockPull2 M (lovelockJetEinstein J) := by
  sorry

/-- Squared Frobenius distance of `g` from `δ`. -/
noncomputable def lovelockDist (g : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, (g a b - if a = b then 1 else 0) ^ 2

/-- A smooth bump on `ℝ`, `1` on `[-1/200, 1/200]`, `0` outside `(-1/100, 1/100)`. -/
noncomputable def lovelockBump : ContDiffBump (0 : ℝ) := ⟨1 / 200, 1 / 100, by norm_num, by norm_num⟩

/-- The metric cut off towards `δ`: `δ + χ(|g − δ|²) (g − δ)`. -/
noncomputable def lovelockCutMetric (g : ι → ι → ℝ) (a b : ι) : ℝ :=
  (if a = b then 1 else 0) + lovelockBump (lovelockDist g) * (g a b - if a = b then 1 else 0)

/-- The jet with its metric part cut off towards `δ`. -/
noncomputable def lovelockCut (J : LovelockJet ι) : LovelockJet ι :=
  (lovelockCutMetric J.1, J.2.1, J.2.2)

/-- GR-15.28: Lovelock's theorem in four dimensions at every positive-definite jet: a
symmetric tensor of the second jet, smooth on the positive jets, natural under cubic,
quadratic and invertible linear coordinate changes and covariantly divergence-free along
cubic metrics, satisfies `A_ij(g, ∂g, ∂²g) = Λ g_ij + α G_ij(g, ∂g, ∂²g)`, `G` the Einstein
tensor of the jet. -/
theorem lovelock_four_dim_einstein_general
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) {J | LovelockPositiveJet J})
    (hSym : ∀ i j J, LovelockPositiveJet J → A i j J = A j i J)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (hNatGL : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, IsUnit L.det → ∀ J : LovelockJet (Fin 4),
      LovelockPositiveJet J → ∀ i j,
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J)
    (hNatQuad : ∀ (J : LovelockJet (Fin 4)) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ), (Matrix.of J.1).PosDef →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → (∀ c e f, Γ c e f = Γ c f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockQuadMetric J))) :
    ∃ Λ α : ℝ, ∀ J : LovelockJet (Fin 4), (Matrix.of J.1).PosDef →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
      A i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j := by
  sorry

end Coelestis.GeneralRelativity
