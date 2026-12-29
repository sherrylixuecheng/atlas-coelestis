import Coelestis.GeneralRelativity.LovelockDivergencePairSymmetry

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

omit [Fintype ι] in
theorem lovelock_line_hasDerivAt (x : ι → ℝ) (e c : ι) :
    HasDerivAt (fun s : ℝ => (x + s • (Pi.single e 1 : ι → ℝ)) c) ((Pi.single e 1 : ι → ℝ) c) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single e 1 : ι → ℝ) c)).const_add (x c)
  have hf : (fun s : ℝ => (x + s • (Pi.single e 1 : ι → ℝ)) c) =
      fun s => x c + id s * (Pi.single e 1 : ι → ℝ) c := by
    funext s
    simp [smul_eq_mul]
  rw [hf]
  simpa using h

theorem lovelockPolyMetric_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (x : ι → ℝ) (a b e : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolyMetric q t (x + s • Pi.single e 1) a b)
      (lovelockPolyFirst q t x a b e) 0 := by
  have hy := lovelock_line_hasDerivAt x e
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun d _ => ((hy c).const_mul (q a b c d)).fun_mul (hy d)))
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun d _ => HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((hy c).const_mul (t a b c d j)).fun_mul (hy d)).fun_mul (hy j))))
  have h := ((h2.const_mul (1 / 2 : ℝ)).const_add (if a = b then (1 : ℝ) else 0)).fun_add
    (h3.const_mul (1 / 6 : ℝ))
  refine h.congr_deriv ?_
  simp only [lovelockPolyFirst, zero_smul, add_zero, Pi.single_apply, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
    ite_true]

theorem lovelockPolyFirst_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (x : ι → ℝ) (a b e f : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolyFirst q t (x + s • Pi.single f 1) a b e)
      (lovelockPolySecond q t x a b e f) 0 := by
  have hy := lovelock_line_hasDerivAt x f
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => (hy d).const_mul (q a b e d))
  have h1' := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => (hy c).const_mul (q a b c e))
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ => ((hy d).const_mul (t a b e d j)).fun_mul (hy j)))
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ => ((hy c).const_mul (t a b c e j)).fun_mul (hy j)))
  have h4 := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun d _ => ((hy c).const_mul (t a b c d e)).fun_mul (hy d)))
  have h := ((h1.fun_add h1').const_mul (1 / 2 : ℝ)).fun_add
    (((h2.fun_add h3).fun_add h4).const_mul (1 / 6 : ℝ))
  refine h.congr_deriv ?_
  simp only [lovelockPolySecond, zero_smul, add_zero, Pi.single_apply, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
    ite_true]
  ring

theorem lovelockPolySecond_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (x : ι → ℝ) (a b e f g : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolySecond q t (x + s • Pi.single g 1) a b e f)
      (lovelockPolyThird t a b e f g) 0 := by
  have hy := lovelock_line_hasDerivAt x g
  have k1 := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hy j).const_mul (t a b e f j))
  have k2 := HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => (hy d).const_mul (t a b e d f))
  have k3 := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hy j).const_mul (t a b f e j))
  have k4 := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => (hy c).const_mul (t a b c e f))
  have k5 := HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => (hy d).const_mul (t a b f d e))
  have k6 := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => (hy c).const_mul (t a b c f e))
  have h := ((((((k1.fun_add k2).fun_add k3).fun_add k4).fun_add k5).fun_add k6).const_mul
    (1 / 6 : ℝ)).const_add (1 / 2 * (q a b e f + q a b f e))
  refine h.congr_deriv ?_
  simp only [lovelockPolyThird, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]


theorem lovelockPolyJet_zero (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) :
    lovelockPolyJet q t 0 = lovelockPolyJet q 0 0 := by
  simp only [lovelockPolyJet, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext a b
    simp [lovelockPolyMetric]
  · funext a b e
    simp [lovelockPolyFirst]
  · funext a b e f
    simp [lovelockPolySecond]

theorem lovelockPolyJet_hasDerivAt (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (j : ι) :
    HasDerivAt (fun s : ℝ => lovelockPolyJet q t (s • Pi.single j 1))
      (lovelockPolyJetVelocity q t j) 0 := by
  have hm := fun a b => lovelockPolyMetric_hasDerivAt q t 0 a b j
  have h1 := fun a b e => lovelockPolyFirst_hasDerivAt q t 0 a b e j
  have h2 := fun a b e f => lovelockPolySecond_hasDerivAt q t 0 a b e f j
  simp only [zero_add] at hm h1 h2
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => hm a b
  · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => hasDerivAt_pi.mpr fun e => h1 a b e
  · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => hasDerivAt_pi.mpr fun e =>
      hasDerivAt_pi.mpr fun f => h2 a b e f

omit [DecidableEq ι] in
theorem lovelockPolyJetVelocity_split (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (j : ι) :
    lovelockPolyJetVelocity q t j = lovelockPolyJetVelocity q 0 j +
      (0, 0, fun a b e f => lovelockPolyThird t a b e f j) := by
  simp [lovelockPolyJetVelocity, lovelockPolyFirst, lovelockPolySecond, lovelockPolyThird]
  rfl

theorem lovelockPolyDivergence_eq (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    lovelockPolyDivergence A q t i = ∑ j, DA i j (lovelockPolyJetVelocity q t j) := by
  unfold lovelockPolyDivergence
  refine Finset.sum_congr rfl fun j _ => ?_
  have hJ := lovelockPolyJet_hasDerivAt q t j
  have hA := hDA i j
  rw [← lovelockPolyJet_zero q t] at hA
  have hA' : HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q t ((0 : ℝ) • Pi.single j 1)) := by
    rwa [zero_smul]
  exact (hA'.comp_hasDerivAt (0 : ℝ) hJ).deriv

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
  have h0 := hDiv 0 (fun _ _ _ _ _ => rfl) i
  have ht' := hDiv t ht i
  rw [lovelockPolyDivergence_eq A DA q hDA] at h0 ht'
  simp only [lovelockPolyJetVelocity_split q t, map_add, Finset.sum_add_distrib, h0,
    zero_add] at ht'
  exact ht'

/-- Expansion of a linear form on the second-derivative slot in coefficients. -/
theorem lovelockJetCoeff_expand (L : LovelockJet ι →L[ℝ] ℝ) (T : ι → ι → ι → ι → ℝ) :
    L (0, 0, T) = ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * lovelockJetCoeff L a b c d := by
  have hT : ((0, 0, T) : LovelockJet ι) = ∑ a, ∑ b, ∑ c, ∑ d, T a b c d •
      ((0, 0, fun a' b' c' d' => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then 1 else 0) :
        LovelockJet ι) := by
    ext a' b' c' d' <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, ite_and]
  rw [hT]
  simp only [map_sum, map_smul, smul_eq_mul, lovelockJetCoeff]

theorem lovelockJetSymCoeff_pair (L : LovelockJet ι →L[ℝ] ℝ) (T : ι → ι → ι → ι → ℝ)
    (hT1 : ∀ a b c d, T a b c d = T b a c d) (hT2 : ∀ a b c d, T a b c d = T a b d c) :
    ∑ a, ∑ b, ∑ c, ∑ d, lovelockJetSymCoeff L a b c d * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * lovelockJetCoeff L a b c d := by
  have e1 : ∑ a, ∑ b, ∑ c, ∑ d, lovelockJetCoeff L a b c d * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * lovelockJetCoeff L a b c d := by
    simp only [mul_comm]
  have e2 : ∑ a, ∑ b, ∑ c, ∑ d, lovelockJetCoeff L b a c d * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * lovelockJetCoeff L a b c d := by
    rw [Finset.sum_comm]
    simp only [← hT1, mul_comm]
  have e3 : ∀ M : ι → ι → ι → ι → ℝ,
      ∑ a, ∑ b, ∑ c, ∑ d, M a b d c * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, M a b c d * T a b c d := by
    intro M
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    simp only [← hT2]
  have e4 := e3 (fun a b c d => lovelockJetCoeff L a b c d)
  have e5 := e3 (fun a b c d => lovelockJetCoeff L b a c d)
  have hpt : ∀ a b c d, lovelockJetSymCoeff L a b c d * T a b c d =
      1 / 4 * (lovelockJetCoeff L a b c d * T a b c d) +
      1 / 4 * (lovelockJetCoeff L b a c d * T a b c d) +
      1 / 4 * (lovelockJetCoeff L a b d c * T a b c d) +
      1 / 4 * (lovelockJetCoeff L b a d c * T a b c d) := by
    intro a b c d
    simp only [lovelockJetSymCoeff]
    ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e4, e5, e1, e2]
  ring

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
  refine lovelock_cyclic_of_thirdJet (fun a b j c d => lovelockJetSymCoeff (DA i j) a b c d)
    (fun a b j c d => by simp only [lovelockJetSymCoeff]; ring)
    (fun a b j c d => by simp only [lovelockJetSymCoeff]; ring) ?_ a b j c d
  intro t' s1 s2 s3
  have hfull : ∀ a b e f g, lovelockPolyThird (fun a b c d j => t' a b j c d) a b e f g =
      t' a b g e f := by
    intro a b e f g
    have := s2 a b g e f; have := s2 a b f e g; have := s2 a b e f g
    have := s2 a b g f e; have := s2 a b f g e; have := s2 a b e g f
    have := s3 a b g e f; have := s3 a b f e g; have := s3 a b e f g
    have := s3 a b g f e; have := s3 a b f g e; have := s3 a b e g f
    simp only [lovelockPolyThird]
    linarith
  have hm := lovelock_thirdJet_of_polyDivergence A DA q hDA hDiv (fun a b c d j => t' a b j c d)
    (fun a b c d j => s1 a b j c d) i
  simp only [hfull, lovelockJetCoeff_expand] at hm
  rw [← hm]
  calc ∑ a, ∑ b, ∑ j, ∑ c, ∑ d, lovelockJetSymCoeff (DA i j) a b c d * t' a b j c d
      = ∑ a, ∑ j, ∑ b, ∑ c, ∑ d, lovelockJetSymCoeff (DA i j) a b c d * t' a b j c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, lovelockJetSymCoeff (DA i j) a b c d * t' a b j c d :=
        Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, t' a b j c d * lovelockJetCoeff (DA i j) a b c d :=
        Finset.sum_congr rfl fun j _ => lovelockJetSymCoeff_pair (DA i j) (fun a b c d => t' a b j c d)
          (fun a b c d => s1 a b j c d) (fun a b c d => s3 a b j c d)

end Coelestis.GeneralRelativity
