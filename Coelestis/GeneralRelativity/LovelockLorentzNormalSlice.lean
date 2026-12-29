import Coelestis.GeneralRelativity.LovelockLorentzInvariants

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

/-! ### Proof-only definitions -/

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

omit [Fintype ι] in
theorem lovelockEtaShifted_def (τ : ι) (A : ι → ι → LovelockJet ι → ℝ) (i j : ι) :
    lovelockEtaShifted τ A i j = fun J => A i j (J + lovelockBaseShift (lovelockEta τ)) := rfl

omit [Fintype ι] in
theorem lovelockEtaRaised_def (τ : ι) (A : ι → ι → LovelockJet ι → ℝ) (i j : ι) :
    lovelockEtaRaised τ A i j = fun J => (lovelockEta τ i i * lovelockEta τ j j) •
      A i j (J + lovelockBaseShift (lovelockEta τ)) := rfl

/-! ### Jets with a constant base -/

theorem lovelockBasePolyJet_eq (g0 : Matrix ι ι ℝ) (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ) :
    lovelockBasePolyJet g0 q t x = lovelockPolyJet q t x + lovelockBaseShift g0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    simp only [lovelockBasePolyJet, lovelockPolyJet, lovelockBaseShift, Prod.fst_add, Pi.add_apply,
      lovelockBasePolyMetric, lovelockPolyMetric]
    ring
  · funext a b e
    simp [lovelockBasePolyJet, lovelockPolyJet, lovelockBaseShift]
  · funext a b e f
    simp [lovelockBasePolyJet, lovelockPolyJet, lovelockBaseShift]

omit [DecidableEq ι] in
/-- On the slice `x = 0`, `t = 0` with second jet symmetric in `ef` the jet is `(g0, 0, Q)`. -/
theorem lovelockBasePolyJet_slice (g0 : Matrix ι ι ℝ) (Q : ι → ι → ι → ι → ℝ)
    (hef : ∀ a b e f, Q a b e f = Q a b f e) :
    lovelockBasePolyJet g0 Q 0 0 = ((g0, 0, Q) : LovelockJet ι) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    simp [lovelockBasePolyJet, lovelockBasePolyMetric]
  · funext a b e
    simp [lovelockBasePolyJet, lovelockPolyFirst]
  · funext a b e f
    have h := hef a b e f
    simp [lovelockBasePolyJet, lovelockPolySecond]
    linarith

theorem lovelockBasePolyMetric_eq (g0 : Matrix ι ι ℝ) (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) :
    lovelockBasePolyMetric g0 q t =
      fun y a b => (g0 a b - if a = b then 1 else 0) + lovelockPolyMetric q t y a b := by
  funext y a b
  simp only [lovelockBasePolyMetric, lovelockPolyMetric]
  ring

/-- The Fréchet jet of the base polynomial metric at the origin is `lovelockBasePolyJet g0 q t 0`. -/
theorem lovelockMetricJet_basePolyMetric (g0 : Matrix ι ι ℝ) (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) :
    lovelockMetricJet (lovelockBasePolyMetric g0 q t) = lovelockBasePolyJet g0 q t 0 := by
  have hP := lovelockMetricJet_polyMetric q t
  rw [lovelockBasePolyJet_eq, ← hP, lovelockBasePolyMetric_eq]
  have h1 : ∀ (a b : ι) (y : ι → ℝ), fderiv ℝ (fun z => (g0 a b - if a = b then 1 else 0) +
      lovelockPolyMetric q t z a b) y = fderiv ℝ (fun z => lovelockPolyMetric q t z a b) y :=
    fun a b y => fderiv_const_add _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    simp only [lovelockMetricJet, lovelockBaseShift, Prod.fst_add, Pi.add_apply]
    ring
  · funext a b e
    simp only [lovelockMetricJet, lovelockBaseShift, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      Pi.zero_apply, add_zero, h1]
  · funext a b e f
    simp only [lovelockMetricJet, lovelockBaseShift, Prod.snd_add, Pi.add_apply,
      Pi.zero_apply, add_zero, h1]

/-! ### Cubic coordinate changes at a constant base metric -/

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
  have hfun : ∀ a b, (fun y => lovelockPullback (lovelockBasePolyMetric g0 q 0)
      (lovelockCubicChange c) y a b) =
      fun y => ∑ c', ∑ d', ((if c' = a then 1 else 0) +
          1 / 6 * ∑ e', ∑ f', (c c' a e' f' + c c' e' a f' + c c' e' f' a) * y e' * y f') *
        ((if d' = b then 1 else 0) +
          1 / 6 * ∑ e', ∑ f', (c d' b e' f' + c d' e' b f' + c d' e' f' b) * y e' * y f') *
        ((g0 c' d' - if c' = d' then 1 else 0) +
          lovelockPolyMetric q 0 (fun e => lovelockCubicChange c y e) c' d') := by
    intro a b
    funext y
    simp only [lovelockPullback, lovelock_cubicChange_fderiv, lovelockBasePolyMetric_eq]
  have hJac : ∀ c' a, LovelockJet2 (fun y => (if c' = a then 1 else 0) +
      1 / 6 * ∑ e', ∑ f', (c c' a e' f' + c c' e' a f' + c c' e' f' a) * y e' * y f') 0
      (if c' = a then 1 else 0) (fun _ => 0) (fun e f => c c' a e f) := fun c' a =>
    (lovelockJet2_cubicJac c c' a).congr rfl (fun _ => rfl) (fun e f => by
      rw [lovelock_cubic_sym6 c h23 h34]
      ring)
  have hMet : ∀ c' d', LovelockJet2 (fun y => (g0 c' d' - if c' = d' then 1 else 0) +
      lovelockPolyMetric q 0 (fun e => lovelockCubicChange c y e) c' d') 0 (g0 c' d') (fun _ => 0)
      (fun e f => 1 / 2 * (q c' d' e f + q c' d' f e)) := fun c' d' =>
    (lovelockJet2_add (lovelockJet2_const _ 0) (lovelockJet2_polyMetric_comp q 0
      (fun e y => lovelockCubicChange c y e) (fun e => lovelockJet2_cubicChange_zero c e) c' d')).congr
      (by ring) (fun _ => by ring) (fun _ _ => by ring)
  have H : ∀ a b, LovelockJet2
      (fun y => lovelockPullback (lovelockBasePolyMetric g0 q 0) (lovelockCubicChange c) y a b) 0
      (g0 a b) (fun _ => 0)
      (fun e f => 1 / 2 * (q a b e f + q a b f e) +
        ((∑ k, g0 a k * c k b e f) + ∑ k, g0 b k * c k a e f)) := by
    intro a b
    rw [hfun a b]
    refine (lovelockJet2_sum Finset.univ fun c' => lovelockJet2_sum Finset.univ fun d' =>
      lovelockJet2_mul (lovelockJet2_mul (hJac c' a) (hJac d' b)) (hMet c' d')).congr ?_
      (fun e => by simp) (fun e f => ?_)
    · simp [Finset.sum_ite_eq']
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_add, Finset.sum_add_distrib,
        ite_mul, mul_ite, one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      have hs : ∑ k, g0 k b * c k a e f = ∑ k, g0 b k * c k a e f :=
        Finset.sum_congr rfl fun k _ => by rw [hg0 k b]
      rw [hs]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    rw [show (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric g0 q 0)
      (lovelockCubicChange c))).1 a b = _ from (H a b).2.1]
    simp [lovelockBasePolyJet, lovelockBasePolyMetric, lovelockCoordChangeJet]
  · funext a b e
    rw [show (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric g0 q 0)
      (lovelockCubicChange c))).2.1 a b e = _ from (H a b).2.2.1 e]
    simp [lovelockBasePolyJet, lovelockPolyFirst, lovelockCoordChangeJet]
  · funext a b e f
    rw [show (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric g0 q 0)
      (lovelockCubicChange c))).2.2 a b e f = _ from (H a b).2.2.2 e f]
    simp [lovelockBasePolyJet, lovelockPolySecond, lovelockCoordChangeJet]

/-! ### The covariant divergence at the Minkowski base -/

omit [Fintype ι] in
theorem lovelockEta_symm (τ : ι) (a b : ι) : lovelockEta τ a b = lovelockEta τ b a := by
  simp only [lovelockEta, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

omit [Fintype ι] in
theorem lovelockEta_diag_ne_zero (τ : ι) (a : ι) : lovelockEta τ a a ≠ 0 := by
  simp only [lovelockEta, Matrix.diagonal_apply_eq]
  split_ifs <;> norm_num

theorem lovelockEta_inv (τ : ι) : (lovelockEta τ)⁻¹ = lovelockEta τ :=
  Matrix.inv_eq_left_inv (lovelockEta_mul_self τ)

/-- Along the cubic metric `η + ½ q x x + ⅙ t x x x` the covariant divergence at the
origin is the coordinate divergence with the summed index raised by `η`:
`∇^j T_ij(0) = ∑_j η^{jj} ∂_j T_ij(0)` (at the origin `g = η` and `∂g = 0`, so the Christoffel
symbols vanish). Round 5's `lovelockCovDiv_eq_of_flat`/`lovelockPolyDivergence_eq_covDiv` is the Riemannian case. -/
theorem lovelockCovDiv_basePoly_eta (τ : ι) (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (T : (ι → ℝ) → ι → ι → ℝ) (i : ι) :
    lovelockCovDiv (lovelockBasePolyMetric (lovelockEta τ) q t) T 0 i =
      ∑ j, lovelockEta τ j j * lovelockPartial (fun y => T y i j) 0 j := by
  have hM : (Matrix.of fun a b => lovelockBasePolyMetric (lovelockEta τ) q t 0 a b) =
      lovelockEta τ := by
    ext a b
    simp [lovelockBasePolyMetric]
  have hdg : ∀ a b k, lovelockPartial
      (fun y => lovelockBasePolyMetric (lovelockEta τ) q t y a b) 0 k = 0 := by
    intro a b k
    have h := lovelockPolyMetric_hasDerivAt q t 0 a b k
    rw [lovelockPartial, lovelockBasePolyMetric_eq, deriv_const_add, h.deriv]
    simp [lovelockPolyFirst]
  have hΓ : ∀ l k i, lovelockChristoffel (lovelockBasePolyMetric (lovelockEta τ) q t) 0 l k i = 0 := by
    intro l k i
    simp [lovelockChristoffel, hdg]
  simp only [lovelockCovDiv, hM, lovelockEta_inv, hΓ, zero_mul, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [lovelockEta, Matrix.diagonal_apply]

/-! ### The tensor on shifted jets and the raised tensor -/

theorem lovelock_eta_covDiv_eq (τ : ι) (A : ι → ι → LovelockJet ι → ℝ) (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    lovelockCovDiv (lovelockBasePolyMetric (lovelockEta τ) q t)
        (fun y a b => A a b (lovelockBasePolyJet (lovelockEta τ) q t y)) 0 i =
      ∑ j, lovelockEta τ j j *
        deriv (fun s : ℝ => lovelockEtaShifted τ A i j (lovelockPolyJet q t (s • Pi.single j 1))) 0 := by
  rw [lovelockCovDiv_basePoly_eta]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lovelockPartial, zero_add, lovelockEtaShifted, lovelockBasePolyJet_eq]

/-- The raised tensor has vanishing round-3 (coordinate) divergence along every cubic metric:
`∑_j ∂_j A^{ij} = η^{ii} ∑_j η^{jj} ∂_j A_ij = η^{ii} ∇^j A_ij`. -/
theorem lovelockEtaRaised_div (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hDivCov : ∀ (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ),
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i,
      lovelockCovDiv (lovelockBasePolyMetric (lovelockEta τ) q t)
        (fun y a b => A a b (lovelockBasePolyJet (lovelockEta τ) q t y)) 0 i = 0)
    (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (ht : ∀ a b c d j, t a b c d j = t b a c d j) (i : ι) :
    lovelockPolyDivergence (lovelockEtaRaised τ A) q t i = 0 := by
  have h := hDivCov q t ht i
  rw [lovelock_eta_covDiv_eq] at h
  have hj : ∀ j, deriv (fun s : ℝ => lovelockEtaRaised τ A i j (lovelockPolyJet q t (s • Pi.single j 1))) 0 =
      lovelockEta τ i i * (lovelockEta τ j j *
        deriv (fun s : ℝ => lovelockEtaShifted τ A i j (lovelockPolyJet q t (s • Pi.single j 1))) 0) := by
    intro j
    simp only [lovelockEtaRaised, lovelockEtaShifted, smul_eq_mul]
    rw [deriv_const_mul_field]
    ring
  simp only [lovelockPolyDivergence, hj, ← Finset.mul_sum, h, mul_zero]

/-- Naturality under cubic changes at the base `η` makes the shifted tensor invariant under the
jets of the cubic coordinate changes (round 4's `hNat` for the shifted tensor). -/
theorem lovelockEtaShifted_natural (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hNatural : ∀ (q c : ι → ι → ι → ι → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric (lovelockEta τ) q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric (lovelockEta τ) q 0)))
    (q c : ι → ι → ι → ι → ℝ) (h23 : ∀ a b e f, c a b e f = c a e b f)
    (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : ι) :
    lovelockEtaShifted τ A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) =
      lovelockEtaShifted τ A i j (lovelockPolyJet q 0 0) := by
  set c'' : ι → ι → ι → ι → ℝ := fun a b e f => ∑ k, lovelockEta τ a k * c k b e f with hc''
  have hlow : (fun a b e f => ∑ k, lovelockEta τ a k * c'' k b e f) = c := by
    funext a b e f
    simp only [hc'', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul]
    have hm := congrFun (congrFun (lovelockEta_mul_self τ) a)
    simp only [Matrix.mul_apply] at hm
    simp only [hm, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h23'' : ∀ a b e f, c'' a b e f = c'' a e b f := fun a b e f => by
    simp only [hc'']
    exact Finset.sum_congr rfl fun k _ => by rw [h23]
  have h34'' : ∀ a b e f, c'' a b e f = c'' a b f e := fun a b e f => by
    simp only [hc'']
    exact Finset.sum_congr rfl fun k _ => by rw [h34]
  have hjet := lovelockMetricJet_cubicPullback_base (lovelockEta τ) (lovelockEta_symm τ) q c''
    h23'' h34''
  rw [hlow] at hjet
  have hN := hNatural q c'' h23'' h34'' i j
  rw [hjet, lovelockMetricJet_basePolyMetric] at hN
  simp only [(lovelockJet2_cubicChange_zero c'' _).2.2.1, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hN
  simp only [lovelockEtaShifted]
  rw [add_right_comm, ← lovelockBasePolyJet_eq]
  exact hN

theorem lovelockEtaShifted_contDiff (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (i j : ι) : ContDiff ℝ ∞ (lovelockEtaShifted τ A i j) :=
  (hA i j).comp (contDiff_id.add contDiff_const)

theorem lovelockEtaRaised_contDiff (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (i j : ι) : ContDiff ℝ ∞ (lovelockEtaRaised τ A i j) :=
  (lovelockEtaShifted_contDiff τ A hA i j).const_smul _

omit [Fintype ι] in
theorem lovelockEtaRaised_symm (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hSym : ∀ i j, A i j = A j i) (i j : ι) : lovelockEtaRaised τ A i j = lovelockEtaRaised τ A j i := by
  funext J
  simp only [lovelockEtaRaised, hSym i j, mul_comm (lovelockEta τ i i)]

theorem lovelockEtaRaised_natural (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hNatural : ∀ (q c : ι → ι → ι → ι → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric (lovelockEta τ) q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockBasePolyMetric (lovelockEta τ) q 0)))
    (q c : ι → ι → ι → ι → ℝ) (h23 : ∀ a b e f, c a b e f = c a e b f)
    (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : ι) :
    lovelockEtaRaised τ A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) =
      lovelockEtaRaised τ A i j (lovelockPolyJet q 0 0) := by
  have h := lovelockEtaShifted_natural τ A hNatural q c h23 h34 i j
  simp only [lovelockEtaShifted] at h
  simp only [lovelockEtaRaised, h]

/-- The derivative arrays of the raised tensor are those of the tensor at the `η`-based jets,
times `η^{ii} η^{jj}`. -/
theorem lovelockEtaRaised_derivPair (τ : ι) (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (k : ℕ) (J : LovelockJet ι) (x : Fin (k * 2 + 1) → ι × ι) :
    lovelockJetDerivPair (lovelockEtaRaised τ A) k J x =
      (lovelockEta τ (x 0).1 (x 0).1 * lovelockEta τ (x 0).2 (x 0).2) *
        lovelockJetDerivPair A k (J + lovelockBaseShift (lovelockEta τ)) x := by
  simp only [lovelockJetDerivPair]
  have hc : ContDiffAt ℝ k (fun J => A (x 0).1 (x 0).2 (J + lovelockBaseShift (lovelockEta τ))) J :=
    ((lovelockEtaShifted_contDiff τ A hA (x 0).1 (x 0).2).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [lovelockEtaRaised_def, iteratedFDeriv_const_smul_apply' hc, smul_apply,
    smul_eq_mul, iteratedFDeriv_comp_add_right]

/-! ### GR-15.34: the every-order cutoff at the Minkowski base -/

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
  have h := lovelockJetDerivPair_dimension_cutoff_smooth hDim (lovelockEtaRaised τ A)
    (lovelockEtaRaised_contDiff τ A hA) (lovelockEtaRaised_symm τ A hSym)
    (lovelockEtaRaised_natural τ A hNatural) (lovelockEtaRaised_div τ A hDivCov) q x
  rw [lovelockEtaRaised_derivPair τ A hA, ← lovelockBasePolyJet_eq] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (lovelockEta_diag_ne_zero τ _) (lovelockEta_diag_ne_zero τ _))

/-! ### GR-15.35: polynomial form on the Lorentzian slice -/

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
  have hCut : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n),
      lovelockJetDerivPair (lovelockEtaShifted τ A) (m + 1) (lovelockPolyJet q 0 0) x = 0 := by
    intro q x
    have h := lovelock_lorentz_dimension_cutoff hDim τ A hA hSym hNatural hDivCov q x
    rw [lovelockBasePolyJet_eq] at h
    simp only [lovelockJetDerivPair] at h ⊢
    rw [lovelockEtaShifted_def, iteratedFDeriv_comp_add_right]
    exact h
  have hNat := lovelockEtaShifted_natural τ A hNatural
  have hval : A i j ((lovelockEta τ, 0, Q) : LovelockJet (Fin n)) =
      lovelockEtaShifted τ A i j (lovelockPolyJet Q 0 0) := by
    rw [lovelockEtaShifted, ← lovelockBasePolyJet_eq, lovelockBasePolyJet_slice _ Q hef]
  rw [hval, lovelock_normalSlice_eq_riemann (lovelockEtaShifted τ A) hNat Q hab hef i j,
    ← zero_add (lovelockNormalJetOfRiemann (lovelockRiemannJet Q)),
    lovelock_normalSlice_taylor (lovelockEtaShifted τ A) (lovelockEtaShifted_contDiff τ A hA) m hCut
      0 _ (lovelockNormalJetOfRiemann_symm01 Q hab hef) (lovelockNormalJetOfRiemann_symm23 _) i j,
    zero_add]
  have hflat : lovelockPolyJet (0 : Fin n → Fin n → Fin n → Fin n → ℝ) 0 0 +
      lovelockBaseShift (lovelockEta τ) = ((lovelockEta τ, 0, 0) : LovelockJet (Fin n)) := by
    rw [← lovelockBasePolyJet_eq, lovelockBasePolyJet_slice _ 0 (fun _ _ _ _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lovelockEtaShifted_def, iteratedFDeriv_comp_add_right, hflat]

/-! ### GR-15.36–GR-15.38: four dimensions -/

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
  refine (lovelock_lorentz_slice_riemann_polynomial (m := 1) (by norm_num) 0 A hA hSym hNatural
    hDivCov Q hab hef i j).trans ?_
  simp [Finset.sum_range_succ, iteratedFDeriv_one_apply, lovelockMinkowski]

/-- The four-dimensional Lorentzian reduction: constant term, linear part in every symmetric
second-jet direction, and value on the slice. -/
theorem lovelock_lorentz_four_dim_linear_part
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
    ∃ Λ α β : ℝ, (∀ i j, A i j (lovelockMinkowski, 0, 0) = Λ * lovelockMinkowski i j) ∧
      (∀ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, T a b e f = T b a e f) →
        (∀ a b e f, T a b e f = T a b f e) → ∀ i j,
        fderiv ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))
            ((0, 0, T) : LovelockJet (Fin 4)) =
          α * lovelockRicciWith lovelockMinkowski (lovelockRiemannJet T) i j +
            β * lovelockScalarWith lovelockMinkowski (lovelockRiemannJet T) * lovelockMinkowski i j) ∧
      ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
        (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
        A i j ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) = Λ * lovelockMinkowski i j +
          α * lovelockRicciWith lovelockMinkowski (lovelockRiemannJet Q) i j +
            β * lovelockScalarWith lovelockMinkowski (lovelockRiemannJet Q) * lovelockMinkowski i j := by
  have hdiff : ∀ i j, DifferentiableAt ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) :=
    fun i j => ((hA i j).differentiable (by simp)).differentiableAt
  obtain ⟨Λ, α, β, hΛ, hR⟩ := lovelock_lorentz_flat_linear_part A hdiff hNatLor
  -- the jets of cubic changes are annihilated by the derivative at the flat Lorentzian jet
  have hflat : lovelockPolyJet (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) 0 0 +
      lovelockBaseShift (lovelockEta (0 : Fin 4)) = ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) := by
    rw [← lovelockBasePolyJet_eq, lovelockBasePolyJet_slice _ 0 (fun _ _ _ _ => rfl)]
    rfl
  have hNat0 : ∀ (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) + lovelockCoordChangeJet c) =
        A i j ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) := by
    intro c h23 h34 i j
    have h := lovelockEtaShifted_natural (0 : Fin 4) A hNatural 0 c h23 h34 i j
    simp only [lovelockEtaShifted] at h
    rw [add_right_comm, hflat] at h
    exact h
  have hLin : ∀ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, T a b e f = T b a e f) →
      (∀ a b e f, T a b e f = T a b f e) → ∀ i j,
      fderiv ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))
          ((0, 0, T) : LovelockJet (Fin 4)) =
        α * lovelockRicciWith lovelockMinkowski (lovelockRiemannJet T) i j +
          β * lovelockScalarWith lovelockMinkowski (lovelockRiemannJet T) * lovelockMinkowski i j := by
    intro T hab hef i j
    have hdec : ((0, 0, T) : LovelockJet (Fin 4)) =
        ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet T)) : LovelockJet (Fin 4)) +
          lovelockCoordChangeJet (lovelockNormalGauge T) := by
      simp only [lovelockCoordChangeJet, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
      funext a b e f
      exact lovelock_normalGauge_decomp T hab hef a b e f
    have hzero := lovelock_fderiv_coordChange_eq_zero (A i j) _ _ (hdiff i j).hasFDerivAt
      (fun c h23 h34 => hNat0 c h23 h34 i j)
      (lovelockNormalGauge T) (lovelockNormalGauge_symm23 T hab hef)
      (lovelockNormalGauge_symm34 T hab hef)
    rw [hdec, map_add, hzero, add_zero]
    exact hR _ (lovelockCurv_riemannJet T hab hef) i j
  refine ⟨Λ, α, β, hΛ, hLin, fun Q hab hef i j => ?_⟩
  have hRQ := lovelockCurv_riemannJet Q hab hef
  rw [lovelock_lorentz_four_dim_affine A hA hSym hNatural hDivCov Q hab hef i j, hΛ,
    hR _ hRQ i j]
  ring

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
  obtain ⟨Λ, α, β, -, -, h⟩ :=
    lovelock_lorentz_four_dim_linear_part A hA hSym hNatural hDivCov hNatLor
  exact ⟨Λ, α, β, h⟩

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
  obtain ⟨Λ, α, β, -, hLin, hQ⟩ :=
    lovelock_lorentz_four_dim_linear_part A hA hSym hNatural hDivCov hNatLor
  -- the raised tensor and the third-jet part of its divergence at the flat jet
  set C := lovelockEtaRaised (0 : Fin 4) A with hCdef
  have hC : ∀ i j, ContDiff ℝ ∞ (C i j) := lovelockEtaRaised_contDiff 0 A hA
  have hDC : ∀ i j, HasFDerivAt (C i j) (fderiv ℝ (C i j) (lovelockPolyJet 0 0 0))
      (lovelockPolyJet 0 0 0) := fun i j =>
    ((hC i j).differentiable (by simp)).differentiableAt.hasFDerivAt
  let W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b e f =>
    (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * (if e = 1 then 1 else 0) *
      (if f = 1 then 1 else 0)
  have hdiv := lovelock_thirdJet_of_polyDivergence C (fun i j => fderiv ℝ (C i j) (lovelockPolyJet 0 0 0))
    0 hDC (fun t ht i => lovelockEtaRaised_div 0 A hDivCov 0 t ht i)
    (fun a b c d j => W a b c d * (if j = 1 then 1 else 0))
    (fun a b c d j => by simp only [W]; ring) 1
  have hT : ∀ j : Fin 4, (fun a b e f => lovelockPolyThird
      (fun a b c d j => W a b c d * (if j = 1 then 1 else 0)) a b e f j) =
      fun a b e f => (if j = 1 then 1 else 0) * W a b e f := by
    intro j
    funext a b e f
    simp only [lovelockPolyThird, W]
    ring
  -- the derivative of the raised tensor at the flat jet
  have hflat : lovelockPolyJet (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) 0 0 +
      lovelockBaseShift (lovelockEta (0 : Fin 4)) = ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) := by
    rw [← lovelockBasePolyJet_eq, lovelockBasePolyJet_slice _ 0 (fun _ _ _ _ => rfl)]
    rfl
  have hC11 : C 1 1 = fun J => A 1 1 (J + lovelockBaseShift (lovelockEta (0 : Fin 4))) := by
    funext J
    simp [hCdef, lovelockEtaRaised, lovelockEta]
  have hterm : ∀ j : Fin 4, fderiv ℝ (C 1 j) (lovelockPolyJet 0 0 0) ((0, 0, fun a b e f =>
      lovelockPolyThird (fun a b c d j => W a b c d * (if j = 1 then 1 else 0)) a b e f j) :
        LovelockJet (Fin 4)) =
      (if j = 1 then 1 else 0) *
        (α * lovelockRicciWith lovelockMinkowski (lovelockRiemannJet W) 1 1 +
          β * lovelockScalarWith lovelockMinkowski (lovelockRiemannJet W) * lovelockMinkowski 1 1) := by
    intro j
    rw [hT j]
    by_cases hj : j = 1
    · subst hj
      simp only [ite_true, one_mul]
      rw [hC11, fderiv_comp_add_right, hflat]
      exact hLin W (fun a b e f => by simp only [W]; ring) (fun a b e f => by simp only [W]; ring) 1 1
    · have h0 : ((0, 0, fun a b e f => (if j = 1 then (1 : ℝ) else 0) * W a b e f) :
          LovelockJet (Fin 4)) = 0 := by
        simp only [hj, ite_false, zero_mul]
        rfl
      rw [h0, map_zero]
      simp [hj]
  rw [Finset.sum_congr rfl fun j _ => hterm j] at hdiv
  have hR11 : lovelockRicciWith lovelockMinkowski (lovelockRiemannJet W) 1 1 = 1 / 2 := by
    rw [lovelockRicciWith_minkowski]
    norm_num [lovelockRiemannJet, W]
  have hS : lovelockScalarWith lovelockMinkowski (lovelockRiemannJet W) = 1 := by
    rw [lovelockScalarWith_minkowski]
    simp only [lovelockRicciWith_minkowski]
    norm_num [lovelockRiemannJet, W]
  have hη11 : lovelockMinkowski 1 1 = 1 := by
    simp [lovelockMinkowski, lovelockEta]
  simp only [Fin.sum_univ_four] at hdiv
  norm_num [hR11, hS, hη11] at hdiv
  have hβ : β = -α / 2 := by linarith
  refine ⟨Λ, α, fun Q hab hef i j => ?_⟩
  rw [hQ Q hab hef i j, hβ]
  simp only [lovelockMinkowskiEinstein]
  ring

end Coelestis.GeneralRelativity
