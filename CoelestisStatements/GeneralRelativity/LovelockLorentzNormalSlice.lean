import CoelestisStatements.GeneralRelativity.LovelockLorentzInvariants

/-!
# GR-15 · Lovelock's theorem on the flat Lorentzian slice in four dimensions

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6, stated there for metrics of any signature): a second-order
natural, symmetric, divergence-free `(0,2)`-tensor in four dimensions is `α G + Λ g`.
Rounds 3–7 (GR-15.7–GR-15.26) proved this on the Riemannian slice of jets `(δ, 0, Q)`;
round 10 (`LovelockLorentzInvariants`, GR-15.30–GR-15.33) gave the `O(1,3)` invariant
theory, Sylvester's normal form and the constant and linear parts at the flat Lorentzian
jet `(η, 0, 0)`. This module is the Lorentzian analogue of rounds 3–7: on the slice of jets
`(η, 0, Q)`, `η = diag(−1, 1, 1, 1)`, such a tensor is `Λ η + α G(R(Q))`.

**Setting.** `lovelockBasePolyMetric g0 q t` is round 3's cubic metric with `δ` replaced
by a constant matrix `g0`: `g_ab(x) = g0_ab + ½ q_{abcd} x^c x^d + ⅙ t_{abcdj} x^c x^d x^j`;
its jet `lovelockBasePolyJet g0 q t x` has round 3's derivative parts. For `g0 = η`
(`lovelockEta τ`, time index `τ`) these are the cubic metrics through `η`.

**Hypotheses on `A` (all explicit, as in round 7 with `δ` replaced by `η`).**
* `hA`: each `A i j` is `C^∞` on the jet space; `hSym`: `A i j = A j i`.
* `hNatural`: the `(0,2)` transformation law under the cubic coordinate changes
  `x = y + ⅙ c(y, y, y)` at the quadratic metrics `η + ½ q x x`.
* `hDivCov`: the covariant divergence of `y ↦ A(j²g(y))` vanishes at the origin along every
  cubic metric `η + ½ q x x + ⅙ t x x x` (`t` symmetric in `ab`).
* `hNatLor` (four dimensions): the `(0,2)` law under every Lorentz transformation
  `Lᵀ η L = η`, on the slice `(η, 0, Q)` only (round 10's GR-15.33 hypothesis).

**Method.** No proof of rounds 3–6 is copied. The shifted tensor `A(J + (η − δ, 0, 0))`
is read on round 3's jets. (i) Cubic changes: at a constant symmetric base `g0` the jet of the
pulled-back metric is shifted by `(g0 c)_{abef} + (g0 c)_{baef}` (`lovelockMetricJet_cubicPullback_base`); since `η² = 1`,
`c ↦ η c` is a bijection of the arrays symmetric in their last three indices, so the shifted
tensor satisfies round 4's `hNat`. (ii) Divergence: at the origin `g = η`, `∂g = 0`, so the
covariant divergence is `∑_j η^{jj} ∂_j A_ij` (`lovelockCovDiv_basePoly_eta`). Raising both indices,
`A^{ij} = η^{ii} η^{jj} A_ij(J + (η − δ, 0, 0))` is symmetric, smooth, satisfies `hNat`, and its
coordinate divergence `∑_j ∂_j A^{ij} = η^{ii} ∇^j A_ij` vanishes, so round 5's GR-15.14 applies
to it; its derivative arrays are those of `A` times `η^{ii} η^{jj} ≠ 0` (GR-15.34, every `n`).
(iii) Rounds 6's Taylor and normal-gauge reductions apply to the shifted tensor (GR-15.35;
GR-15.36 in four dimensions). (iv) Round 10's GR-15.33 gives `Λ η` and `α Ric + β Scal η`
(GR-15.37). (v) The third-jet divergence identity of round 3 for the raised tensor along the
cubic metric `η + ⅙ x_1³ e₀₀`, with `Ric^η_11 = ½`, `Scal^η = 1` for that jet, gives
`α/2 + β = 0` (GR-15.38).

**Results.**
* `lovelockMetricJet_cubicPullback_base` (any finite index type, any constant
  symmetric `g0`; `lovelockMetricJet_cubicPullback` is `g0 = δ`).
* `lovelockCovDiv_basePoly_eta` (covariant = `η`-weighted coordinate divergence).
* GR-15.34 `lovelock_lorentz_dimension_cutoff` (every dimension and time index: the
  `(m+1)`-th derivative arrays at `(η, 0, q)` vanish when `n < 2m + 3`).
* GR-15.35 `lovelock_lorentz_slice_riemann_polynomial` (`A(η, 0, Q)` is the degree-`m` Taylor
  polynomial at `(η, 0, 0)` evaluated at `N(R(Q))`).
* GR-15.36 `lovelock_lorentz_four_dim_affine` (four dimensions: affine in the curvature).
* GR-15.37 `lovelock_lorentz_four_dim_ricci_scalar` (`Λ η + α Ric + β Scal η`).
* GR-15.38 `lovelock_lorentz_four_dim_einstein` (`Λ η + α G`, `G = Ric − ½ Scal η`).

**Assumptions and what is not covered.** Everything is on the slice `g = η`, `∂g = 0`. As in
round 7, `A` is assumed `C^∞` on the whole jet space (round 8 showed that together with the
general linear law this forces `α = 0`; here only Lorentz transformations of the slice are
used, and the witness, the `η`-linearised Einstein tensor, is globally smooth). Not covered:
quadratic changes at `η` (removing `∂g`), the general linear law and a Lorentz-invariant
cut-off (reaching a general Lorentzian jet), general dimension beyond the cutoff (N–N Lemma 2.2
for `O(1, n−1)`), and naturality under all diffeomorphisms. Curvature sign convention as in
round 6 (`lovelockRiemannJet`); indices raised and lowered with `η`. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff Nat

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Contract definitions -/

/-- Cubic polynomial metric with constant part `g0`:
`g_ab(x) = g0_ab + ½ q_{abcd} x^c x^d + ⅙ t_{abcdj} x^c x^d x^j` (round 3's metric with `δ`
replaced by `g0`). -/
noncomputable def lovelockBasePolyMetric (g0 : Matrix ι ι ℝ) (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ) (a b : ι) : ℝ :=
  g0 a b + 1 / 2 * ∑ c, ∑ d, q a b c d * x c * x d +
    1 / 6 * ∑ c, ∑ d, ∑ j, t a b c d j * x c * x d * x j

/-- The second-order jet at `x` of `lovelockBasePolyMetric g0 q t`; its derivative parts are
round 3's `lovelockPolyFirst` and `lovelockPolySecond`. -/
noncomputable def lovelockBasePolyJet (g0 : Matrix ι ι ℝ) (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ) : LovelockJet ι :=
  (lovelockBasePolyMetric g0 q t x, lovelockPolyFirst q t x, lovelockPolySecond q t x)

/-- The Einstein tensor `Ric − ½ Scal η` of a 4-index array with indices raised and lowered by
the Minkowski metric `η` (its own inverse). -/
noncomputable def lovelockMinkowskiEinstein (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    ℝ :=
  lovelockRicciWith lovelockMinkowski R i j -
    1 / 2 * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j


/-- The constant shift `(g0 − δ, 0, 0)` taking round 3's jets to jets with base `g0`. -/
noncomputable def lovelockBaseShift (g0 : Matrix ι ι ℝ) : LovelockJet ι :=
  (fun a b => g0 a b - if a = b then 1 else 0, 0, 0)

/-- The tensor `A` read on jets shifted to the base `η`. -/
noncomputable def lovelockEtaShifted (τ : ι) (A : ι → ι → LovelockJet ι → ℝ) (i j : ι)
    (J : LovelockJet ι) : ℝ :=
  A i j (J + lovelockBaseShift (lovelockEta τ))

/-- The same tensor with both indices raised by `η` (`A^{ij} = η^{ii} η^{jj} A_ij`). -/
noncomputable def lovelockEtaRaised (τ : ι) (A : ι → ι → LovelockJet ι → ℝ) (i j : ι)
    (J : LovelockJet ι) : ℝ :=
  (lovelockEta τ i i * lovelockEta τ j j) • A i j (J + lovelockBaseShift (lovelockEta τ))

/-- For a constant symmetric `g0`, the second-order jet at the origin of the pull-back
of `g0 + ½ q x x` by the cubic change `x = y + ⅙ c(y, y, y)` (`c` symmetric in its last three
indices) is `(g0, 0, ½(q + qᵀ))` shifted in the second derivatives by `(g0 c)_{abef} + (g0 c)_{baef}`,
where `(g0 c)_{abef} = ∑_k g0_{ak} c_{kbef}`. Round 5's `lovelockMetricJet_cubicPullback` is the case `g0 = δ`. -/
theorem lovelockMetricJet_cubicPullback_base (g0 : Matrix ι ι ℝ) (hg0 : ∀ a b, g0 a b = g0 b a)
    (q c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) :
    lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric g0 q 0) (lovelockCubicChange c)) =
      lovelockBasePolyJet g0 q 0 0 +
        lovelockCoordChangeJet (fun a b e f => ∑ k, g0 a k * c k b e f) := by
  sorry

/-- Along the cubic metric `η + ½ q x x + ⅙ t x x x` the covariant divergence at the
origin is the coordinate divergence with the summed index raised by `η`:
`∇^j T_ij(0) = ∑_j η^{jj} ∂_j T_ij(0)` (at the origin `g = η` and `∂g = 0`, so the Christoffel
symbols vanish). Round 5's `lovelockCovDiv_eq_of_flat`/`lovelockPolyDivergence_eq_covDiv` is the Riemannian case. -/
theorem lovelockCovDiv_basePoly_eta (τ : ι) (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (T : (ι → ℝ) → ι → ι → ℝ) (i : ι) :
    lovelockCovDiv (lovelockBasePolyMetric (lovelockEta τ) q t) T 0 i =
      ∑ j, lovelockEta τ j j * lovelockPartial (fun y => T y i j) 0 j := by
  sorry

/-- GR-15.34: the Lorentzian copy of GR-15.15 in every dimension `n` and for every choice of
the time index `τ`. For a `C^∞` symmetric tensor `A` natural under the cubic coordinate changes
at the metrics `η + ½ q x x` and covariantly divergence-free at the origin along every cubic
metric `η + ½ q x x + ⅙ t x x x`, the `(m+1)`-th derivative arrays at every jet `(η, 0, ½(q + qᵀ))`
vanish when `n < 2(m+1)+1`. Proof: the raised tensor `A^{ij}(J + (η − δ, 0, 0))` satisfies every
hypothesis of round 5's GR-15.14 (the `η^{jj}` of the divergence is absorbed by raising `j`; the
cubic-change jets at `η` are those at `δ` after lowering an index with `η`). -/
theorem lovelock_lorentz_dimension_cutoff {m n : ℕ} (hDim : n < (m + 1) * 2 + 1) (τ : Fin n)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric (lovelockEta τ) q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric (lovelockEta τ) q 0)))
    (hDivCov : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ)
      (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockBasePolyMetric (lovelockEta τ) q t)
        (fun y a b => A a b (lovelockBasePolyJet (lovelockEta τ) q t y)) 0 i = 0)
    (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n) :
    lovelockJetDerivPair A (m + 1) (lovelockBasePolyJet (lovelockEta τ) q 0 0) x = 0 := by
  sorry

/-- GR-15.35: the Lorentzian copy of GR-15.19. Under the hypotheses of GR-15.34, in
`n < 2m + 3` coordinates the value of `A` at a jet `(η, 0, Q)` (`Q` symmetric in `ab` and in
`ef`) is the Taylor polynomial of degree `m` of `A` at the flat Lorentzian jet `(η, 0, 0)`,
evaluated at the normal-coordinate jet `N(R(Q))` of the curvature of `Q`. -/
theorem lovelock_lorentz_slice_riemann_polynomial {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
    (τ : Fin n) (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric (lovelockEta τ) q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric (lovelockEta τ) q 0)))
    (hDivCov : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ)
      (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockBasePolyMetric (lovelockEta τ) q t)
        (fun y a b => A a b (lovelockBasePolyJet (lovelockEta τ) q t y)) 0 i = 0)
    (Q : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : Fin n) :
    A i j ((lovelockEta τ, 0, Q) : LovelockJet (Fin n)) =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (A i j) ((lovelockEta τ, 0, 0) : LovelockJet (Fin n))
          (fun _ => ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) :
            LovelockJet (Fin n))) := by
  sorry

/-- GR-15.36: the Lorentzian copy of GR-15.20. In four dimensions, under the hypotheses of
GR-15.34 at `η = diag(−1, 1, 1, 1)`, the tensor is affine in the curvature on the slice:
`A_ij(η, 0, Q) = A_ij(η, 0, 0) + DA_ij(η, 0, 0)·(0, 0, N(R(Q)))`. -/
theorem lovelock_lorentz_four_dim_affine
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockBasePolyMetric lovelockMinkowski q t)
        (fun y a b => A a b (lovelockBasePolyJet lovelockMinkowski q t y)) 0 i = 0)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : Fin 4) :
    A i j ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) =
      A i j ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) +
        fderiv ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))
          ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) : LovelockJet (Fin 4)) := by
  sorry

/-- GR-15.37: the Lorentzian copy of GR-15.25. A smooth symmetric tensor of the second jet,
natural under the cubic coordinate changes at `η + ½ q x x` and under the Lorentz
transformations on the slice `(η, 0, Q)`, and covariantly divergence-free along the cubic
metrics through `η`, satisfies on that slice
`A_ij(η, 0, Q) = Λ η_ij + α Ric_ij(R(Q)) + β Scal(R(Q)) η_ij` (indices raised with `η`). -/
theorem lovelock_lorentz_four_dim_ricci_scalar
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockBasePolyMetric lovelockMinkowski q t)
        (fun y a b => A a b (lovelockBasePolyJet lovelockMinkowski q t y)) 0 i = 0)
    (hNatLor : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4),
        A i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
          ∑ k, ∑ l, L k i * L l j * A k l (lovelockMinkowski, 0, Q)) :
    ∃ Λ α β : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
      (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      A i j ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) = Λ * lovelockMinkowski i j +
        α * lovelockRicciWith lovelockMinkowski (lovelockRiemannJet Q) i j +
          β * lovelockScalarWith lovelockMinkowski (lovelockRiemannJet Q) * lovelockMinkowski i j := by
  sorry

/-- GR-15.38: Lovelock's theorem on the flat-coordinate Lorentzian slice in four dimensions
(the Lorentzian copy of GR-15.26). Under the hypotheses of GR-15.37,
`A_ij(η, 0, Q) = Λ η_ij + α G_ij(R(Q))` with `G = Ric − ½ Scal η` the Einstein tensor of the
curvature of `Q` (indices raised and lowered with `η`). The divergence condition along the
cubic metric `η + ⅙ x_1³ e₀₀` fixes `β = −α/2`. -/
theorem lovelock_lorentz_four_dim_einstein
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockBasePolyMetric lovelockMinkowski q t)
        (fun y a b => A a b (lovelockBasePolyJet lovelockMinkowski q t y)) 0 i = 0)
    (hNatLor : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4),
        A i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
          ∑ k, ∑ l, L k i * L l j * A k l (lovelockMinkowski, 0, Q)) :
    ∃ Λ α : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
      (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      A i j ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) = Λ * lovelockMinkowski i j +
        α * lovelockMinkowskiEinstein (lovelockRiemannJet Q) i j := by
  sorry

end Coelestis.GeneralRelativity
