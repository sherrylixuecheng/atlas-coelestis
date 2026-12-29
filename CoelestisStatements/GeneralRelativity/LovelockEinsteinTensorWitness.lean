import CoelestisStatements.GeneralRelativity.LovelockGeneralJetEinstein

/-!
# GR-15 · The Einstein tensor satisfies every hypothesis of Lovelock's theorem (n = 4)

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6) says that in four dimensions a second-order natural,
symmetric, divergence-free `(0,2)`-tensor is `Λ g + α G`. Round 8
(`LovelockGeneralJetEinstein`, GR-15.28) proved this at every jet with positive-definite
metric. Its only formal witness so far was the metric `½(g + gᵀ)`, which has `α = 0`.
This module shows that the `α ≠ 0` branch is not vacuous: the Einstein tensor of the jet
itself satisfies every hypothesis of GR-15.28, and GR-15.28 then returns `Λ = 0`, `α = 1`.

**The witness.** `lovelockJetEinsteinSym i j J = ½ (G_ij(J) + G_ji(J))`, `G` the Einstein
tensor of the jet as round 8 defines it (Christoffel-squared term and inverse metric
included). The symmetrisation is needed because GR-15.28's `hSym` asks for symmetry at
every positive jet, including jets whose `∂g`, `∂²g` lack the metric symmetries; on metric
jets it changes nothing.

**Results.**
* `lovelockJetRiemann_quadJet`: the Riemann tensor of a jet is invariant under
  every quadratic change `x = y + ½ C(y, y)` at every jet with symmetric invertible `g`
  (round 8's `lovelockJetRiemann_quadJet_unit` was `g = δ`). Proof: `Γ'_{m,ki} = Γ_{m,ki} + g_{md} C^d_{ki}`; the
  inverse metric is contracted away (`g⁻¹ g = 1`); the remaining identity splits into a
  part bilinear in `C, ∂g` (pointwise) and a part quadratic in `C` (a double sum that is
  antisymmetric under exchange of the summation indices).
* `lovelockJetEinsteinSym_contDiffOn`: smooth on the positive jets (`g` a positive
  quadratic form, hence `det g ≠ 0`; the inverse is `det⁻¹ · adjugate`).
* `lovelockJetEinsteinSym_natGL`: the `(0,2)` law under every invertible linear
  change (from `lovelockJetEinstein_linearJet`).
* `lovelockJetEinsteinSym_natQuad`: naturality under quadratic changes in the
  geometric form of `hNatQuad` (from `lovelockMetricJet_quadPullback` and `lovelockJetRiemann_quadJet`).
* `lovelockJetEinsteinSym_natural`: naturality under cubic changes in the form of
  `hNatural` (at normal jets the Christoffel terms vanish; `lovelockRiemannJet_coordChange`).
* GR-15.29 `lovelockJetEinsteinSym_covDiv`: covariantly divergence-free at the origin along
  every cubic metric (the contracted Bianchi identity at these jets; the derivative of the
  Christoffel-squared term vanishes at `∂g = 0`).
* The test module applies GR-15.28 to the Einstein tensor: its coefficients are `Λ = 0`,
  `α = 1` (read off at the flat jet and at the probe jet `g_{00,11} = 1`, where `G_22 = ½`).

**Assumptions and what is not covered.** `n = 4` for the application of GR-15.28 (four-dimensional);
GR-15.29 hold for every finite index type. Riemannian signature only (positive
jets); the Lorentzian case is not formalized. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Contract definition (round 9) -/

/-- The symmetrised Einstein tensor of a jet, `½ (G_ij + G_ji)`. On metric jets (`g`, `∂g`
and `∂²g` with their symmetries) it is the Einstein tensor itself; the symmetrisation
makes it symmetric on every jet, as the hypothesis `hSym` of GR-15.28 requires. -/
noncomputable def lovelockJetEinsteinSym (i j : ι) (J : LovelockJet ι) : ℝ :=
  (lovelockJetEinstein J i j + lovelockJetEinstein J j i) / 2


/-- Part of the second-derivative correction under a quadratic change that is quadratic
in the coefficients `C` (contracted with the metric). -/
noncomputable def lovelockQuadShiftG (C : ι → ι → ι → ℝ) (g : ι → ι → ℝ) (a b e f : ι) : ℝ :=
  ∑ c, ∑ d, (C c a e * C d b f + C c a f * C d b e) * g c d

/-- Part of the second-derivative correction under a quadratic change that is bilinear in
`C` and the first derivatives `P`. -/
noncomputable def lovelockQuadShiftP (C : ι → ι → ι → ℝ) (P : ι → ι → ι → ℝ) (a b e f : ι) : ℝ :=
  ∑ c, (C c a e * P c b f + C c a f * P c b e) + ∑ d, (C d b e * P a d f + C d b f * P a d e) +
    ∑ k, P a b k * C k e f

/-- The Christoffel-squared part of the Riemann tensor of a jet at the unit metric. -/
noncomputable def lovelockChrSq (J : LovelockJet ι) (a b c d : ι) : ℝ :=
  ∑ p, (lovelockJetChristoffel J p b c * lovelockJetChristoffel J p a d -
    lovelockJetChristoffel J p b d * lovelockJetChristoffel J p a c)

/-- The Riemann tensor of a jet with the inverse metric replaced by an arbitrary array `H`. -/
noncomputable def lovelockRiemannH (J : LovelockJet ι) (H : ι → ι → ℝ) (a b c d : ι) : ℝ :=
  lovelockRiemannJet J.2.2 a b c d + ∑ p, ∑ q, H p q *
    (lovelockJetChristoffel J p b c * lovelockJetChristoffel J q a d -
      lovelockJetChristoffel J p b d * lovelockJetChristoffel J q a c)

/-- The Einstein tensor of a jet with the inverse metric replaced by `H` (a polynomial in
`J` and `H`). -/
noncomputable def lovelockEinsteinH (J : LovelockJet ι) (H : ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ a, ∑ c, H a c * lovelockRiemannH J H a i c j -
    1 / 2 * (∑ b, ∑ d, H b d * ∑ a, ∑ c, H a c * lovelockRiemannH J H a b c d) * J.1 i j

/-- The Riemann tensor of a jet is invariant under every quadratic change of
coordinates `x = y + ½ C(y, y)` at every jet with symmetric invertible `g`, `∂g` symmetric
in `ab` and `∂²g` symmetric in `ef` (`lovelockJetRiemann_quadJet_unit` was the case `g = δ`). -/
theorem lovelockJetRiemann_quadJet (C : ι → ι → ι → ℝ) (hC : ∀ c e f, C c e f = C c f e)
    (J : LovelockJet ι) (hg : ∀ a b, J.1 a b = J.1 b a) (hdet : IsUnit (Matrix.of J.1).det)
    (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (hQ : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) :
    lovelockJetRiemann (lovelockQuadJet C J) = lovelockJetRiemann J := by
  sorry

/-- The (symmetrised) Einstein tensor of a jet is smooth on the positive jets. -/
theorem lovelockJetEinsteinSym_contDiffOn (i j : ι) :
    ContDiffOn ℝ ∞ (lovelockJetEinsteinSym i j) {J | LovelockPositiveJet J} := by
  sorry

/-- The (symmetrised) Einstein tensor of a jet satisfies the `(0,2)`
transformation law under every invertible linear change of coordinates. -/
theorem lovelockJetEinsteinSym_natGL (L : Matrix ι ι ℝ) (hL : IsUnit L.det) (J : LovelockJet ι)
    (i j : ι) :
    lovelockJetEinsteinSym i j (lovelockLinearJet L J) =
      ∑ k, ∑ l, L k i * L l j * lovelockJetEinsteinSym k l J := by
  sorry

/-- The (symmetrised) Einstein tensor of a jet is natural under the quadratic
changes of coordinates in the geometric form of `hNatQuad`. -/
theorem lovelockJetEinsteinSym_natQuad (J : LovelockJet ι) (Γ : ι → ι → ι → ℝ)
    (hpos : (Matrix.of J.1).PosDef) (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e)
    (hQef : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) (hΓ : ∀ c e f, Γ c e f = Γ c f e) (i j : ι) :
    lovelockJetEinsteinSym i j
        (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
        lovelockJetEinsteinSym k l (lovelockMetricJet (lovelockQuadMetric J)) := by
  sorry

/-- The (symmetrised) Einstein tensor of a jet is natural under the cubic
coordinate changes in the geometric form of `hNatural`. -/
theorem lovelockJetEinsteinSym_natural (q c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : ι) :
    lovelockJetEinsteinSym i j
        (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        lovelockJetEinsteinSym k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
  sorry

/-- GR-15.29: the (symmetrised) Einstein tensor of a jet is covariantly divergence-free at
the origin along every cubic metric `δ + ½ q x x + ⅙ t x x x` with `t` symmetric in `ab`
(the contracted Bianchi identity at those jets). -/
theorem lovelockJetEinsteinSym_covDiv (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j) (i : ι) :
    lovelockCovDiv (lovelockPolyMetric q t)
      (fun y a b => lovelockJetEinsteinSym a b (lovelockPolyJet q t y)) 0 i = 0 := by
  sorry

end Coelestis.GeneralRelativity
