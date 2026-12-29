import CoelestisStatements.GeneralRelativity.LovelockDivergencePairSymmetry

/-!
# GR-15 · The divergence identity of a jet-dependent tensor from its divergence along cubic metrics

**Theory.** Navarro–Navarro, *Lovelock's theorem revisited* (arXiv:1005.2386,
proof of Lemma 1.9), obtain the identity (4)
`K^{ij}_{ab,cd} + K^{ic}_{ab,dj} + K^{id}_{ab,jc} = 0` for the derivatives
`K^{ij}_{ab,cd} = ∂A^{ij}/∂g_{ab,cd}` of a divergence-free tensor
`A_ij(g, ∂g, ∂²g)` by reading off the coefficient of the third derivatives
`g_{ab,cdj}` in `∇_j A^{ij}`, using that the formula is valid for every metric.
The previous module (`lovelock_cyclic_of_thirdJet`) proved the last,
symmetrisation step from the hypothesis `hThird` that this coefficient pairs to
zero with every third jet. This module derives `hThird` from the divergence
condition itself, by the chain rule and an explicit family of metrics.

**Setting.** Finite index set `ι` (coordinates). A tensor component `A i j` is
any function on the jet space `LovelockJet ι` (values, first and second
derivatives as unconstrained coordinate arrays), Fréchet differentiable at the
jet `(δ, 0, ½(q + qᵀ))`. For a second-order array `q` and a third-order array
`t`, `lovelockPolyMetric q t` is the cubic metric
`g_ab(x) = δ_ab + ½ q_{abcd} x^c x^d + ⅙ t_{abcdj} x^c x^d x^j`; for `q` and
`t` symmetric in `ab` it is a symmetric matrix equal to `δ` at the origin, so
positive definite near the origin. `lovelockPolyFirst`, `lovelockPolySecond`
and `lovelockPolyThird` are its coordinate derivatives: the theorems
`lovelockPolyMetric_hasDerivAt`, `lovelockPolyFirst_hasDerivAt` and
`lovelockPolySecond_hasDerivAt` prove that each is the partial derivative of the
previous one at every point.

**Hypothesis (physical input).** `hDiv`: for every `t` symmetric in `ab`,
`lovelockPolyDivergence A q t i = ∑_j ∂_j (A_ij ∘ j²g)(0) = 0`. At the origin the
first derivatives of the cubic metric vanish, so the Christoffel symbols and the
derivatives of `g⁻¹` vanish there and this coordinate expression is the
covariant divergence `∇_j A^{ij}(0)` of the tensor with indices raised by `δ`.
This reduction is the standard normal-form fact and is stated here, not
formalized.

**Results.**
* `lovelock_thirdJet_of_polyDivergence`: the third-jet part of the divergence
  vanishes, `∑_j DA_ij(0, 0, ⅙ Σ_{perm} t_{ab·· j}) = 0` for every `t`
  symmetric in `ab` (chain rule; the value and the first-derivative velocity of
  the jet curve do not depend on `t`).
* `lovelock_cyclic_of_polyDivergence`: N–N eq. (4) for the derivative
  coefficients `lovelockJetSymCoeff (DA i j) a b c d`, the coefficient of
  `g_{ab,cd}` in `DA i j` symmetrised in `ab` and in `cd` (the derivative with
  respect to the symmetric variable `g_{ab,cd}`).

**Not covered.** The higher derivatives of Definition 1.10 (eq. (5)); the
normal-coordinate restriction of the base jet `q` (here any `q`); the
identification of the coefficient arrays with the pair arrays of
`LovelockDivergencePairSymmetry` for `m ≥ 1`, the normal-tensor cyclic identity
`hNormal`, the Hessian representation `hCoordinates` and the invariant theory of
N–N Lemma 2.2. Catalogue: GR-15.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Jet space of a metric at a point: values `g_ab`, first derivatives `g_{ab,e}`
and second derivatives `g_{ab,ef}`, as unconstrained coordinate arrays. -/
abbrev LovelockJet (ι : Type*) := (ι → ι → ℝ) × (ι → ι → ι → ℝ) × (ι → ι → ι → ι → ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cubic polynomial metric `g_ab(x) = δ_ab + ½ q_{abcd} x^c x^d + ⅙ t_{abcdj} x^c x^d x^j`. -/
noncomputable def lovelockPolyMetric (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ)
    (a b : ι) : ℝ :=
  (if a = b then 1 else 0) + 1 / 2 * ∑ c, ∑ d, q a b c d * x c * x d +
    1 / 6 * ∑ c, ∑ d, ∑ j, t a b c d j * x c * x d * x j

/-- Its first coordinate derivatives `∂_e g_ab(x)`. -/
noncomputable def lovelockPolyFirst (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ)
    (a b e : ι) : ℝ :=
  1 / 2 * (∑ d, q a b e d * x d + ∑ c, q a b c e * x c) +
    1 / 6 * (∑ d, ∑ j, t a b e d j * x d * x j + ∑ c, ∑ j, t a b c e j * x c * x j +
      ∑ c, ∑ d, t a b c d e * x c * x d)

/-- Its second coordinate derivatives `∂_f ∂_e g_ab(x)`. -/
noncomputable def lovelockPolySecond (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ)
    (a b e f : ι) : ℝ :=
  1 / 2 * (q a b e f + q a b f e) +
    1 / 6 * (∑ j, t a b e f j * x j + ∑ d, t a b e d f * x d + ∑ j, t a b f e j * x j +
      ∑ c, t a b c e f * x c + ∑ d, t a b f d e * x d + ∑ c, t a b c f e * x c)

/-- Its (constant) third coordinate derivatives `∂_g ∂_f ∂_e g_ab`: the
symmetrisation of `t_{ab efg}` over `efg`. -/
noncomputable def lovelockPolyThird (t : ι → ι → ι → ι → ι → ℝ) (a b e f g : ι) : ℝ :=
  1 / 6 * (t a b e f g + t a b e g f + t a b f e g + t a b g e f + t a b f g e + t a b g f e)

/-- The second-order jet of the polynomial metric at `x`. -/
noncomputable def lovelockPolyJet (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (x : ι → ℝ) :
    LovelockJet ι :=
  (lovelockPolyMetric q t x, lovelockPolyFirst q t x, lovelockPolySecond q t x)

/-- Coordinate divergence `∑_j ∂_j (A_ij ∘ j²g)` at the origin of a tensor depending on
the second-order jet, along the polynomial metric. -/
noncomputable def lovelockPolyDivergence (A : ι → ι → LovelockJet ι → ℝ)
    (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j, deriv (fun s : ℝ => A i j (lovelockPolyJet q t (s • Pi.single j 1))) 0

/-- Coefficient of `g_{ab,cd}` in a linear form on jets. -/
noncomputable def lovelockJetCoeff (L : LovelockJet ι →L[ℝ] ℝ) (a b c d : ι) : ℝ :=
  L (0, 0, fun a' b' c' d' => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then 1 else 0)

/-- Coefficient symmetrised in `ab` and in `cd`. -/
noncomputable def lovelockJetSymCoeff (L : LovelockJet ι →L[ℝ] ℝ) (a b c d : ι) : ℝ :=
  1 / 4 * (lovelockJetCoeff L a b c d + lovelockJetCoeff L b a c d +
    lovelockJetCoeff L a b d c + lovelockJetCoeff L b a d c)

/-- Velocity of the jet of the polynomial metric along the `j`-th coordinate line at the origin. -/
noncomputable def lovelockPolyJetVelocity (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (j : ι) : LovelockJet ι :=
  (fun a b => lovelockPolyFirst q t 0 a b j, fun a b e => lovelockPolySecond q t 0 a b e j,
    fun a b e f => lovelockPolyThird t a b e f j)

theorem lovelockPolyMetric_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (x : ι → ℝ) (a b e : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolyMetric q t (x + s • Pi.single e 1) a b)
      (lovelockPolyFirst q t x a b e) 0 := by
  sorry

theorem lovelockPolyFirst_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (x : ι → ℝ) (a b e f : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolyFirst q t (x + s • Pi.single f 1) a b e)
      (lovelockPolySecond q t x a b e f) 0 := by
  sorry

theorem lovelockPolySecond_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (x : ι → ℝ) (a b e f g : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolySecond q t (x + s • Pi.single g 1) a b e f)
      (lovelockPolyThird t a b e f g) 0 := by
  sorry

theorem lovelockPolyDivergence_eq (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    lovelockPolyDivergence A q t i = ∑ j, DA i j (lovelockPolyJetVelocity q t j) := by
  sorry

/-- Chain rule and freeness of third jets: if a jet-dependent tensor `A_ij` is
divergence-free along every cubic metric with second-order part `q` and the
same value and first derivatives at the origin, the third-jet part of its
divergence vanishes for every third jet `t` symmetric in `ab`. -/
theorem lovelock_thirdJet_of_polyDivergence (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (hDiv : ∀ t : ι → ι → ι → ι → ι → ℝ, (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockPolyDivergence A q t i = 0)
    (t : ι → ι → ι → ι → ι → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j) (i : ι) :
    ∑ j, DA i j (0, 0, fun a b e f => lovelockPolyThird t a b e f j) = 0 := by
  sorry

/-- Navarro–Navarro eq. (4) for an actual jet-dependent tensor: if `A_ij` is
divergence-free along every cubic metric through the second-order jet `q`, the
symmetrised derivatives `K^{ij}_{ab,cd}` of `A_ij` with respect to `g_{ab,cd}`
at that jet satisfy `K^{ij}_{ab,cd} + K^{id}_{ab,jc} + K^{ic}_{ab,dj} = 0`. -/
theorem lovelock_cyclic_of_polyDivergence (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (hDiv : ∀ t : ι → ι → ι → ι → ι → ℝ, (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockPolyDivergence A q t i = 0)
    (i a b j c d : ι) :
    lovelockJetSymCoeff (DA i j) a b c d + lovelockJetSymCoeff (DA i d) a b j c +
      lovelockJetSymCoeff (DA i c) a b d j = 0 := by
  sorry

end Coelestis.GeneralRelativity
