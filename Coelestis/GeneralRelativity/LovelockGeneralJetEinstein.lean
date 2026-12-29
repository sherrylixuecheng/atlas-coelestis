import Coelestis.GeneralRelativity.LovelockFourDimEinstein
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

/-! ### Proof-only definitions and sum manipulations -/

/-- Correction to the second derivatives under a quadratic change at the unit metric. -/
noncomputable def lovelockQuadShift (Γ : ι → ι → ι → ℝ) (P : ι → ι → ι → ℝ) (a b e f : ι) : ℝ :=
  ∑ c, (Γ c a e * Γ c b f + Γ c a f * Γ c b e) + ∑ c, (Γ c a e * P c b f + Γ c a f * P c b e) +
    ∑ d, (Γ d b e * P a d f + Γ d b f * P a d e) + ∑ k, P a b k * Γ k e f

omit [DecidableEq ι] in
theorem lovelock_sum_comm_pair (f : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

omit [DecidableEq ι] in
theorem lovelockPull3_eq_tuple (L : Matrix ι ι ℝ) (S : ι → ι → ι → ℝ) (a b e : ι) :
    lovelockPull3 L S a b e = ∑ x : ι × ι × ι, L x.1 a * L x.2.1 b * L x.2.2 e * S x.1 x.2.1 x.2.2 := by
  simp only [lovelockPull3, Fintype.sum_prod_type]

omit [DecidableEq ι] in
theorem lovelockPull3_acb (L : Matrix ι ι ℝ) (S : ι → ι → ι → ℝ) (a b e : ι) :
    lovelockPull3 L (fun p q r => S p r q) a b e = lovelockPull3 L S a e b := by
  simp only [lovelockPull3_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2, x.2.1), fun x => (x.1, x.2.2, x.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull3_bca (L : Matrix ι ι ℝ) (S : ι → ι → ι → ℝ) (a b e : ι) :
    lovelockPull3 L (fun p q r => S q r p) a b e = lovelockPull3 L S b e a := by
  simp only [lovelockPull3_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2, x.1), fun x => (x.2.2, x.1, x.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull3_bac (L : Matrix ι ι ℝ) (S : ι → ι → ι → ℝ) (a b e : ι) :
    lovelockPull3 L (fun p q r => S q p r) a b e = lovelockPull3 L S b a e := by
  simp only [lovelockPull3_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [Fintype ι] in
theorem lovelock_of_unit : (Matrix.of fun a b : ι => if a = b then (1 : ℝ) else 0) = 1 := by
  ext a b
  simp [Matrix.one_apply]

theorem lovelock_sum_one_mul (F : ι → ι → ℝ) :
    ∑ p, ∑ q, (1 : Matrix ι ι ℝ) p q * F p q = ∑ p, F p p := by
  simp [Matrix.one_apply, ite_mul]

/-! ### Curvature under quadratic changes at the unit metric -/

theorem lovelockJetChristoffel_quadJet_unit (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (P : ι → ι → ι → ℝ) (Q : ι → ι → ι → ι → ℝ) (m k i : ι) :
    lovelockJetChristoffel (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q)) m k i =
      lovelockJetChristoffel ((fun a b => if a = b then 1 else 0), P, Q) m k i + Γ m k i := by
  simp only [lovelockJetChristoffel, lovelockQuadJet, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith [hΓ m i k, hΓ i m k, hΓ k m i]

theorem lovelockQuadJet_unit_second (Γ : ι → ι → ι → ℝ) (P : ι → ι → ι → ℝ)
    (Q : ι → ι → ι → ι → ℝ) (hQ : ∀ a b e f, Q a b e f = Q a b f e) :
    (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q)).2.2 =
      fun a b e f => Q a b e f + lovelockQuadShift Γ P a b e f := by
  funext a b e f
  simp only [lovelockQuadJet, lovelockQuadShift, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hQ a b e f]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockRiemannJet_add (Q S : ι → ι → ι → ι → ℝ) :
    lovelockRiemannJet (fun a b e f => Q a b e f + S a b e f) =
      fun a b c d => lovelockRiemannJet Q a b c d + lovelockRiemannJet S a b c d := by
  funext a b c d
  simp only [lovelockRiemannJet]
  ring

omit [DecidableEq ι] in
/-- The pointwise identity behind the invariance of the curvature, for symmetrised `P` and `Γ`. -/
theorem lovelock_quadShift_core (X Y : ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockRiemannJet (lovelockQuadShift (fun c e f => Y c e f + Y c f e)
        (fun a b e => X a b e + X b a e)) a b c d +
      ∑ p, ((1 / 2 * ((X p c b + X c p b) + (X p b c + X b p c) - (X b c p + X c b p)) +
            (Y p b c + Y p c b)) *
          (1 / 2 * ((X p d a + X d p a) + (X p a d + X a p d) - (X a d p + X d a p)) +
            (Y p a d + Y p d a)) -
        (1 / 2 * ((X p d b + X d p b) + (X p b d + X b p d) - (X b d p + X d b p)) +
            (Y p b d + Y p d b)) *
          (1 / 2 * ((X p c a + X c p a) + (X p a c + X a p c) - (X a c p + X c a p)) +
            (Y p a c + Y p c a))) =
    ∑ p, (1 / 2 * ((X p c b + X c p b) + (X p b c + X b p c) - (X b c p + X c b p)) *
          (1 / 2 * ((X p d a + X d p a) + (X p a d + X a p d) - (X a d p + X d a p))) -
        1 / 2 * ((X p d b + X d p b) + (X p b d + X b p d) - (X b d p + X d b p)) *
          (1 / 2 * ((X p c a + X c p a) + (X p a c + X a p c) - (X a c p + X c a p)))) := by
  simp only [lovelockRiemannJet, lovelockQuadShift]
  rw [← sub_eq_zero]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun x _ => by ring

theorem lovelockJetRiemann_quadJet_unit_sym (X Y : ι → ι → ι → ℝ) (Q : ι → ι → ι → ι → ℝ)
    (hQ : ∀ a b e f, Q a b e f = Q a b f e) :
    lovelockJetRiemann (lovelockQuadJet (fun c e f => Y c e f + Y c f e)
        ((fun a b => if a = b then 1 else 0), (fun a b e => X a b e + X b a e), Q)) =
      lovelockJetRiemann ((fun a b => if a = b then 1 else 0), (fun a b e => X a b e + X b a e), Q) := by
  funext a b c d
  have hcore := lovelock_quadShift_core X Y a b c d
  simp only [lovelockJetRiemann]
  rw [lovelockQuadJet_unit_second _ _ Q hQ, lovelockRiemannJet_add]
  simp only [lovelockJetChristoffel_quadJet_unit (fun c e f => Y c e f + Y c f e)
    (fun c e f => by ring)]
  have h1 : (lovelockQuadJet (fun c e f => Y c e f + Y c f e)
      ((fun a b => if a = b then (1 : ℝ) else 0), (fun a b e => X a b e + X b a e), Q)).1 =
      fun a b => if a = b then 1 else 0 := rfl
  rw [h1, lovelock_of_unit, inv_one, lovelock_sum_one_mul, lovelock_sum_one_mul]
  simp only [lovelockJetChristoffel]
  linarith [hcore]

/-- At the unit metric, a quadratic change of coordinates (identity Jacobian at
the origin) leaves the curvature of the jet unchanged. -/
theorem lovelockJetRiemann_quadJet_unit (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (P : ι → ι → ι → ℝ) (hP : ∀ a b e, P a b e = P b a e)
    (Q : ι → ι → ι → ι → ℝ) (hQ : ∀ a b e f, Q a b e f = Q a b f e) :
    lovelockJetRiemann (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q)) =
      lovelockJetRiemann ((fun a b => if a = b then 1 else 0), P, Q) := by
  have hPX : P = fun a b e => P a b e / 2 + P b a e / 2 := by
    funext a b e
    rw [← hP a b e]
    ring
  have hΓY : Γ = fun c e f => Γ c e f / 2 + Γ c f e / 2 := by
    funext c e f
    rw [← hΓ c e f]
    ring
  rw [hPX, hΓY]
  exact lovelockJetRiemann_quadJet_unit_sym (fun a b e => P a b e / 2) (fun c e f => Γ c e f / 2) Q hQ

/-! ### Curvature under linear changes -/

omit [DecidableEq ι] in
theorem lovelock_of_pull2 (M : Matrix ι ι ℝ) (g : ι → ι → ℝ) :
    Matrix.of (lovelockPull2 M g) = Mᵀ * Matrix.of g * M := by
  ext i j
  simp only [Matrix.of_apply, lovelockPull2, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem lovelock_inv_pull2 (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (g : ι → ι → ℝ) :
    M * (Matrix.of (lovelockPull2 M g))⁻¹ * Mᵀ = (Matrix.of g)⁻¹ := by
  have hMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  rw [lovelock_of_pull2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc, ← mul_assoc,
    Matrix.mul_nonsing_inv _ hM, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ hMt, mul_one]

omit [DecidableEq ι] in
theorem lovelock_contract2 (M K : Matrix ι ι ℝ) (W : ι → ι → ℝ) :
    ∑ p, ∑ q, K p q * ∑ x, ∑ y, M x p * M y q * W x y =
      ∑ x, ∑ y, (M * K * Mᵀ) x y * W x y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [lovelock_sum_comm_pair]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem lovelockJetChristoffel_linearJet (M : Matrix ι ι ℝ) (J : LovelockJet ι) :
    lovelockJetChristoffel (lovelockLinearJet M J) = lovelockPull3 M (lovelockJetChristoffel J) := by
  funext m k i
  simp only [lovelockJetChristoffel, lovelockLinearJet]
  rw [← lovelockPull3_acb M J.2.1 m k i, ← lovelockPull3_bca M J.2.1 m k i]
  simp only [lovelockPull3_eq_tuple, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [lovelockJetChristoffel]; ring

omit [DecidableEq ι] in
theorem lovelockPull3_split (M : Matrix ι ι ℝ) (C : ι → ι → ι → ℝ) (p b c : ι) :
    lovelockPull3 M C p b c = ∑ x, M x p * ∑ y, ∑ z, M y b * M z c * C x y z := by
  simp only [lovelockPull3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem lovelock_sum6_equiv (e : ι × ι × ι × ι × ι × ι ≃ ι × ι × ι × ι × ι × ι)
    (F G : ι → ι → ι → ι → ι → ι → ℝ)
    (h : ∀ t : ι × ι × ι × ι × ι × ι, F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 =
      G (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2.1 (e t).2.2.2.2.1 (e t).2.2.2.2.2) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, ∑ y, F a b c d x y = ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, ∑ y, G a b c d x y := by
  have := Fintype.sum_equiv e
    (fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
    (fun t => G t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) h
  simpa only [Fintype.sum_prod_type] using this

omit [DecidableEq ι] in
theorem lovelock_sum4_equiv (e : ι × ι × ι × ι ≃ ι × ι × ι × ι)
    (F G : ι → ι → ι → ι → ℝ)
    (h : ∀ t : ι × ι × ι × ι, F t.1 t.2.1 t.2.2.1 t.2.2.2 =
      G (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, G a b c d := by
  have := Fintype.sum_equiv e (fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t => G t.1 t.2.1 t.2.2.1 t.2.2.2) h
  simpa only [Fintype.sum_prod_type] using this

omit [DecidableEq ι] in
/-- The Christoffel-squared term transforms with `pull4` when `M K Mᵀ = N`. -/
theorem lovelock_quadTerm_pull (M K N : Matrix ι ι ℝ) (hKN : M * K * Mᵀ = N)
    (C : ι → ι → ι → ℝ) (a b c d : ι) :
    ∑ p, ∑ q, K p q * (lovelockPull3 M C p b c * lovelockPull3 M C q a d) =
      lovelockPull4 M (fun a b c d => ∑ p, ∑ q, N p q * (C p b c * C q a d)) a b c d := by
  simp only [lovelockPull3_split]
  have hprod : ∀ p q, (∑ x, M x p * ∑ y, ∑ z, M y b * M z c * C x y z) *
      (∑ x, M x q * ∑ y, ∑ z, M y a * M z d * C x y z) =
      ∑ x, ∑ y, M x p * M y q * ((∑ y', ∑ z, M y' b * M z c * C x y' z) *
        (∑ y', ∑ z, M y' a * M z d * C y y' z)) := by
    intro p q
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hprod]
  rw [lovelock_contract2, hKN]
  simp only [lovelockPull4, Finset.mul_sum, Finset.sum_mul]
  exact lovelock_sum6_equiv
    ⟨fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1, t.1, t.2.1),
      fun s => (s.2.2.2.2.1, s.2.2.2.2.2, s.1, s.2.2.2.1, s.2.1, s.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun t => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_split (M : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 M R a b c d =
      ∑ x, ∑ y, M x a * M y c * ∑ q, ∑ s, M q b * M s d * R x q y s := by
  simp only [lovelockPull4, Finset.mul_sum]
  exact lovelock_sum4_equiv ⟨fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2),
    fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2), fun _ => rfl, fun _ => rfl⟩ _ _
    fun t => by simp only [Equiv.coe_fn_mk]; ring

/-- The Riemann tensor of a jet transforms as a `(0,4)`-tensor under every
invertible linear change of coordinates. -/
theorem lovelockJetRiemann_linearJet (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (J : LovelockJet ι) :
    lovelockJetRiemann (lovelockLinearJet M J) = lovelockPull4 M (lovelockJetRiemann J) := by
  funext a b c d
  have hKN := lovelock_inv_pull2 M hM J.1
  have hH : ∀ a b c d, ∑ p, ∑ q, (Matrix.of (lovelockLinearJet M J).1)⁻¹ p q *
      (lovelockJetChristoffel (lovelockLinearJet M J) p b c *
        lovelockJetChristoffel (lovelockLinearJet M J) q a d) =
      lovelockPull4 M (fun a b c d => ∑ p, ∑ q, (Matrix.of J.1)⁻¹ p q *
        (lovelockJetChristoffel J p b c * lovelockJetChristoffel J q a d)) a b c d := by
    intro a b c d
    rw [lovelockJetChristoffel_linearJet]
    exact lovelock_quadTerm_pull M _ _ hKN _ a b c d
  have hsplit : ∀ (K : Matrix ι ι ℝ) (C : ι → ι → ι → ℝ) (a b c d : ι),
      ∑ p, ∑ q, K p q * (C p b c * C q a d - C p b d * C q a c) =
        ∑ p, ∑ q, K p q * (C p b c * C q a d) - ∑ p, ∑ q, K p q * (C p b d * C q a c) := by
    intro K C a b c d
    simp only [mul_sub, Finset.sum_sub_distrib]
  simp only [lovelockJetRiemann, hsplit]
  rw [hH a b c d, hH a b d c]
  simp only [lovelockLinearJet]
  rw [lovelockRiemannJet_pull4]
  rw [← lovelockPull4_abdc M (fun a b c d => ∑ p, ∑ q, (Matrix.of J.1)⁻¹ p q *
    (lovelockJetChristoffel J p b c * lovelockJetChristoffel J q a d)) a b c d]
  simp only [lovelockPull4_eq_tuple, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [lovelockJetRiemann, hsplit, mul_assoc]; ring

/-- The Ricci tensor of a jet transforms as a `(0,2)`-tensor. -/
theorem lovelockJetRicci_linearJet (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (J : LovelockJet ι) :
    lovelockJetRicci (lovelockLinearJet M J) = lovelockPull2 M (lovelockJetRicci J) := by
  funext b d
  have hKN := lovelock_inv_pull2 M hM J.1
  simp only [lovelockJetRicci, lovelockJetRiemann_linearJet M hM J, lovelockPull4_split]
  have h1 : (lovelockLinearJet M J).1 = lovelockPull2 M J.1 := rfl
  rw [h1, lovelock_contract2, hKN]
  simp only [lovelockPull2, lovelockJetRicci, Finset.mul_sum]
  rw [lovelock_sum_comm_pair]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The scalar curvature of a jet is invariant. -/
theorem lovelockJetScalar_linearJet (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (J : LovelockJet ι) :
    lovelockJetScalar (lovelockLinearJet M J) = lovelockJetScalar J := by
  have hKN := lovelock_inv_pull2 M hM J.1
  simp only [lovelockJetScalar, lovelockJetRicci_linearJet M hM J]
  have h1 : (lovelockLinearJet M J).1 = lovelockPull2 M J.1 := rfl
  rw [h1]
  simp only [lovelockPull2]
  rw [lovelock_contract2, hKN]

/-- The Einstein tensor of a jet transforms as a `(0,2)`-tensor under every
invertible linear change of coordinates. -/
theorem lovelockJetEinstein_linearJet (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (J : LovelockJet ι) :
    lovelockJetEinstein (lovelockLinearJet M J) = lovelockPull2 M (lovelockJetEinstein J) := by
  funext i j
  simp only [lovelockJetEinstein, lovelockJetRicci_linearJet M hM J,
    lovelockJetScalar_linearJet M hM J]
  have h1 : (lovelockLinearJet M J).1 = lovelockPull2 M J.1 := rfl
  rw [h1]
  simp only [lovelockPull2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [lovelockJetEinstein]; ring


/-! ### Quadratic changes: the jet of the pulled-back metric -/

/-- Second-order data of a quadratic change of coordinates at any point. -/
theorem lovelockJet2_quadChange (Γ : ι → ι → ι → ℝ) (c : ι) (x : ι → ℝ) :
    LovelockJet2 (fun y => lovelockQuadChange Γ y c) x (lovelockQuadChange Γ x c)
      (fun a => (if c = a then 1 else 0) + 1 / 2 * ∑ f, (Γ c f a + Γ c a f) * x f)
      (fun a b => 1 / 2 * (Γ c b a + Γ c a b)) := by
  have H := lovelockJet2_add (lovelockJet2_coord c x) (lovelockJet2_const_mul (1 / 2)
    (lovelockJet2_sum Finset.univ fun e => lovelockJet2_sum Finset.univ fun f =>
      lovelockJet2_mul (lovelockJet2_const_mul (Γ c e f) (lovelockJet2_coord e x))
        (lovelockJet2_coord f x)))
  refine H.congr rfl (fun a => ?_) (fun a b => ?_)
  · have hterm : ∀ e f, Γ c e f * x e * (if f = a then 1 else 0) +
        x f * (Γ c e f * (if e = a then 1 else 0)) =
        (if f = a then Γ c e f * x e else 0) + (if e = a then x f * Γ c e f else 0) := by
      intro e f
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, add_mul]
    congr 2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have hterm : ∀ e f, Γ c e f * (if e = b then 1 else 0) * (if f = a then 1 else 0) +
        Γ c e f * x e * 0 + ((if f = b then 1 else 0) * (Γ c e f * (if e = a then 1 else 0)) +
          x f * (Γ c e f * 0)) =
        (if e = b then (if f = a then Γ c e f else 0) else 0) +
          (if e = a then (if f = b then Γ c e f else 0) else 0) := by
      intro e f
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, zero_add]

/-- The Jacobian polynomial `δ_ca + ∑_f Γ^c_{af} y^f` of a quadratic change with symmetric `Γ`. -/
theorem lovelockJet2_quadJac (Γ : ι → ι → ι → ℝ) (c a : ι) :
    LovelockJet2 (fun y => (if c = a then (1 : ℝ) else 0) + ∑ f, Γ c a f * y f) 0
      (if c = a then 1 else 0) (fun f => Γ c a f) (fun _ _ => 0) := by
  have H := lovelockJet2_add (lovelockJet2_const (if c = a then (1 : ℝ) else 0) (0 : ι → ℝ))
    (lovelockJet2_sum Finset.univ fun f => lovelockJet2_const_mul (Γ c a f)
      (lovelockJet2_coord f (0 : ι → ℝ)))
  refine H.congr (by simp) (fun e => ?_) (fun e f => by simp)
  simp [mul_ite]

/-- The quadratic metric composed with functions agreeing to first order with the
coordinates at the origin. -/
theorem lovelockJet2_quadMetric_comp (J : LovelockJet ι) (u : ι → (ι → ℝ) → ℝ)
    (w : ι → ι → ι → ℝ)
    (hu : ∀ e, LovelockJet2 (u e) 0 0 (fun f => if e = f then 1 else 0) (w e)) (c d : ι) :
    LovelockJet2 (fun y => lovelockQuadMetric J (fun e => u e y) c d) 0 (J.1 c d)
      (fun a => J.2.1 c d a)
      (fun a b => ∑ e, J.2.1 c d e * w e a b + 1 / 2 * (J.2.2 c d a b + J.2.2 c d b a)) := by
  have H := lovelockJet2_add (lovelockJet2_add (lovelockJet2_const (J.1 c d) (0 : ι → ℝ))
    (lovelockJet2_sum Finset.univ fun e => lovelockJet2_const_mul (J.2.1 c d e) (hu e)))
    (lovelockJet2_const_mul (1 / 2) (lovelockJet2_sum Finset.univ fun e =>
      lovelockJet2_sum Finset.univ fun f =>
        lovelockJet2_mul (lovelockJet2_const_mul (J.2.2 c d e f) (hu e)) (hu f)))
  refine H.congr (by simp) (fun a => ?_) (fun a b => ?_)
  · simp [mul_ite, Finset.sum_ite_eq']
  · have hterm : ∀ e f, J.2.2 c d e f * (if e = b then 1 else 0) * (if f = a then 1 else 0) +
        J.2.2 c d e f * 0 * w f a b + ((if f = b then 1 else 0) *
          (J.2.2 c d e f * (if e = a then 1 else 0)) + 0 * (J.2.2 c d e f * w e a b)) =
        (if e = b then (if f = a then J.2.2 c d e f else 0) else 0) +
          (if e = a then (if f = b then J.2.2 c d e f else 0) else 0) := by
      intro e f
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, zero_add]
    ring

/-- The Fréchet second-order jet of the quadratic metric at the origin is `J`, with the
second derivatives symmetrised in `ef`. -/
theorem lovelockMetricJet_quadMetric (J : LovelockJet ι) :
    lovelockMetricJet (lovelockQuadMetric J) =
      (J.1, J.2.1, fun a b e f => 1 / 2 * (J.2.2 a b e f + J.2.2 a b f e)) := by
  have H : ∀ a b, LovelockJet2 (fun y => lovelockQuadMetric J y a b) 0 (J.1 a b)
      (fun e => J.2.1 a b e) (fun e f => 1 / 2 * (J.2.2 a b e f + J.2.2 a b f e)) := by
    intro a b
    refine (lovelockJet2_quadMetric_comp J (fun e y => y e) (fun _ _ _ => 0)
      (fun e => (lovelockJet2_coord e 0).congr rfl (fun _ => rfl) (fun _ _ => rfl)) a b).congr
      rfl (fun _ => rfl) (fun e f => by simp)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    exact (H a b).2.1
  · funext a b e
    exact (H a b).2.2.1 e
  · funext a b e f
    exact (H a b).2.2.2 e f

theorem lovelockMetricJet_quadPullback_sym (Y : ι → ι → ι → ℝ) (J : LovelockJet ι) :
    lovelockMetricJet (lovelockPullback (lovelockQuadMetric J)
        (lovelockQuadChange fun c e f => Y c e f + Y c f e)) =
      lovelockQuadJet (fun c e f => Y c e f + Y c f e) J := by
  set Γ : ι → ι → ι → ℝ := fun c e f => Y c e f + Y c f e with hΓdef
  have hd : ∀ (y : ι → ℝ) (c a : ι), fderiv ℝ (fun z => lovelockQuadChange Γ z c) y (Pi.single a 1) =
      (if c = a then 1 else 0) + ∑ f, Γ c a f * y f := by
    intro y c a
    rw [(lovelockJet2_quadChange Γ c y).2.2.1 a]
    dsimp only
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [hΓdef]; ring
  have hphi : ∀ e, LovelockJet2 (fun y => lovelockQuadChange Γ y e) 0 0
      (fun f => if e = f then 1 else 0) (fun a b => Γ e a b) := fun e =>
    (lovelockJet2_quadChange Γ e 0).congr (by simp [lovelockQuadChange]) (fun a => by simp)
      (fun a b => by simp only [hΓdef]; ring)
  have hfun : ∀ a b, (fun y => lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ) y a b) =
      fun y => ∑ c, ∑ d, ((if c = a then 1 else 0) + ∑ f, Γ c a f * y f) *
        ((if d = b then 1 else 0) + ∑ f, Γ d b f * y f) *
        lovelockQuadMetric J (fun e => lovelockQuadChange Γ y e) c d := by
    intro a b
    funext y
    simp only [lovelockPullback, hd]
  have H : ∀ a b, LovelockJet2
      (fun y => lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ) y a b) 0
      ((lovelockQuadJet Γ J).1 a b) (fun e => (lovelockQuadJet Γ J).2.1 a b e)
      (fun e f => (lovelockQuadJet Γ J).2.2 a b e f) := by
    intro a b
    rw [hfun a b]
    refine (lovelockJet2_sum Finset.univ fun c => lovelockJet2_sum Finset.univ fun d =>
      lovelockJet2_mul (lovelockJet2_mul (lovelockJet2_quadJac Γ c a) (lovelockJet2_quadJac Γ d b))
        (lovelockJet2_quadMetric_comp J (fun e y => lovelockQuadChange Γ y e) (fun e a b => Γ e a b)
          hphi c d)).congr ?_ (fun e => ?_) (fun e f => ?_)
    · simp [lovelockQuadJet, Finset.sum_ite_eq', ite_mul]
    · simp only [lovelockQuadJet, mul_add, add_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have s1 : ∑ x, J.1 a x * Γ x b e = ∑ d, Γ d b e * J.1 a d :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have s2 : ∑ x, J.1 x b * Γ x a e = ∑ c, Γ c a e * J.1 c b :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [s1, s2]
      ring
    · simp only [lovelockQuadJet, mul_add, add_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, add_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have dd : ∑ x, ∑ x_1, J.1 x x_1 * (Γ x_1 b f * Γ x a e) =
          ∑ x, ∑ x_1, Γ x a e * Γ x_1 b f * J.1 x x_1 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have dd' : ∑ x, ∑ x_1, J.1 x x_1 * (Γ x a f * Γ x_1 b e) =
          ∑ x, ∑ x_1, Γ x a f * Γ x_1 b e * J.1 x x_1 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have s4 : ∑ x, J.2.1 a x f * Γ x b e = ∑ x, Γ x b e * J.2.1 a x f :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have s5 : ∑ x, J.2.1 x b f * Γ x a e = ∑ x, Γ x a e * J.2.1 x b f :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [dd, dd', s4, s5]
      ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    exact (H a b).2.1
  · funext a b e
    exact (H a b).2.2.1 e
  · funext a b e f
    exact (H a b).2.2.2 e f

/-- The second-order jet at the origin of the pull-back of the quadratic metric
with jet `J` by the quadratic change `x = y + ½ Γ(y, y)` (`Γ^c_{ef}` symmetric in `ef`) is
`lovelockQuadJet Γ J`. -/
theorem lovelockMetricJet_quadPullback (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (J : LovelockJet ι) :
    lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ)) =
      lovelockQuadJet Γ J := by
  have hΓY : Γ = fun c e f => Γ c e f / 2 + Γ c f e / 2 := by
    funext c e f
    rw [← hΓ c e f]
    ring
  rw [hΓY]
  exact lovelockMetricJet_quadPullback_sym (fun c e f => Γ c e f / 2) J

/-! ### Orthonormalising a positive-definite metric -/

/-- `lovelock_exists_orthonormalizing` (step 1): a positive-definite `g` is brought to `δ` by an invertible linear
change of coordinates, `Lᵀ g L = 1`. -/
theorem lovelock_exists_orthonormalizing (g : ι → ι → ℝ) (hg : (Matrix.of g).PosDef) :
    ∃ L : Matrix ι ι ℝ, IsUnit L.det ∧
      lovelockPull2 L g = fun i j => if i = j then 1 else 0 := by
  have hH := hg.1
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set w : ι → ℝ := fun i => 1 / Real.sqrt (hH.eigenvalues i) with hw
  have hspec : Matrix.of g = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    have h := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hstar : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  set L : Matrix ι ι ℝ := U * Matrix.diagonal w with hL
  have key : Lᵀ * Matrix.of g * L = 1 := by
    rw [hspec, hL, Matrix.transpose_mul, Matrix.diagonal_transpose, hstar]
    simp only [← mul_assoc]
    rw [mul_assoc (Matrix.diagonal w) (star U) U, hUU, mul_one,
      mul_assoc (Matrix.diagonal w * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) (star U) U,
      hUU, mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
      id, hw]
    split_ifs
    · have hpos := hg.eigenvalues_pos i
      have hs := Real.mul_self_sqrt hpos.le
      have hs0 : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp
      linarith [hs]
    · rfl
  refine ⟨L, Matrix.isUnit_det_of_left_inverse key, ?_⟩
  funext i j
  have h := congrFun (congrFun key i) j
  rw [← lovelock_of_pull2] at h
  simpa [Matrix.one_apply] using h

/-! ### Symmetries of pulled-back arrays; composition of linear changes -/

omit [DecidableEq ι] in
theorem lovelockPull3_symm (L : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ)
    (hP : ∀ a b e, P a b e = P b a e) (a b e : ι) :
    lovelockPull3 L P a b e = lovelockPull3 L P b a e := by
  have h : (fun p q r => P q p r) = P := funext fun p => funext fun q => funext fun r => (hP q p r)
  rw [← lovelockPull3_bac L P a b e, h]

omit [DecidableEq ι] in
theorem lovelockPull4_symm_ab (L : Matrix ι ι ℝ) (Q : ι → ι → ι → ι → ℝ)
    (hQ : ∀ a b e f, Q a b e f = Q b a e f) (a b e f : ι) :
    lovelockPull4 L Q a b e f = lovelockPull4 L Q b a e f := by
  have h : (fun p q r s => Q q p r s) = Q :=
    funext fun p => funext fun q => funext fun r => funext fun s => (hQ q p r s)
  rw [← lovelockPull4_bacd L Q a b e f, h]

omit [DecidableEq ι] in
theorem lovelockPull4_symm_ef (L : Matrix ι ι ℝ) (Q : ι → ι → ι → ι → ℝ)
    (hQ : ∀ a b e f, Q a b e f = Q a b f e) (a b e f : ι) :
    lovelockPull4 L Q a b e f = lovelockPull4 L Q a b f e := by
  have h : (fun p q r s => Q p q s r) = Q :=
    funext fun p => funext fun q => funext fun r => funext fun s => (hQ p q s r)
  rw [← lovelockPull4_abdc L Q a b e f, h]

omit [DecidableEq ι] in
theorem lovelockPull2_comp (L M : Matrix ι ι ℝ) (S : ι → ι → ℝ) :
    lovelockPull2 M (lovelockPull2 L S) = lovelockPull2 (L * M) S := by
  funext i j
  simp only [lovelockPull2, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [lovelock_sum_comm_pair]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lovelockPull2_id (S : ι → ι → ℝ) : lovelockPull2 1 S = S := by
  funext i j
  simp [lovelockPull2, Matrix.one_apply, ite_mul, Finset.sum_ite_eq']

omit [DecidableEq ι] in
theorem lovelockPull2_lin2 (L : Matrix ι ι ℝ) (x y : ℝ) (S T : ι → ι → ℝ) (i j : ι) :
    lovelockPull2 L (fun k l => x * S k l + y * T k l) i j =
      x * lovelockPull2 L S i j + y * lovelockPull2 L T i j := by
  simp only [lovelockPull2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- At the unit metric the Einstein tensor of a jet is round 7's `lovelockEinstein` of its
Riemann tensor. -/
theorem lovelockJetEinstein_unit (J : LovelockJet ι) (h1 : J.1 = fun a b => if a = b then 1 else 0)
    (i j : ι) : lovelockJetEinstein J i j = lovelockEinstein (lovelockJetRiemann J) i j := by
  simp only [lovelockJetEinstein, lovelockJetScalar, lovelockJetRicci, lovelockEinstein,
    lovelockScalar, lovelockRicci, h1, lovelock_of_unit, inv_one, lovelock_sum_one_mul]

/-! ### Step 2: quadratic changes remove the first derivatives -/

omit [DecidableEq ι] in
theorem lovelockQuadShift_symm_ab (Γ : ι → ι → ι → ℝ) (P : ι → ι → ι → ℝ)
    (hP : ∀ a b e, P a b e = P b a e) (a b e f : ι) :
    lovelockQuadShift Γ P a b e f = lovelockQuadShift Γ P b a e f := by
  have hPX : P = fun a b e => P a b e / 2 + P b a e / 2 := by
    funext a b e
    rw [← hP a b e]
    ring
  rw [hPX]
  simp only [lovelockQuadShift]
  rw [← sub_eq_zero]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun x _ => by ring

omit [DecidableEq ι] in
theorem lovelockQuadShift_symm_ef (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (P : ι → ι → ι → ℝ) (a b e f : ι) :
    lovelockQuadShift Γ P a b e f = lovelockQuadShift Γ P a b f e := by
  have hΓY : Γ = fun c e f => Γ c e f / 2 + Γ c f e / 2 := by
    funext c e f
    rw [← hΓ c e f]
    ring
  rw [hΓY]
  simp only [lovelockQuadShift]
  rw [← sub_eq_zero]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun x _ => by ring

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
  have hJ : lovelockMetricJet (lovelockQuadMetric J) = J := by
    rw [lovelockMetricJet_quadMetric]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext a b e f
    show 1 / 2 * (J.2.2 a b e f + J.2.2 a b f e) = J.2.2 a b e f
    rw [← hQef a b e f]
    ring
  have hjac : ∀ k i, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) =
      if k = i then 1 else 0 := by
    intro k i
    rw [(lovelockJet2_quadChange Γ k 0).2.2.1 i]
    simp
  rw [← lovelockMetricJet_quadPullback Γ hΓ J, hNatQuad J Γ hpos hP hQab hQef hΓ i j, hJ]
  simp only [hjac, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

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
  obtain ⟨g, P, Q⟩ := J
  simp only at h1 hP hQab hQef
  subst h1
  set Γ : ι → ι → ι → ℝ := fun c a e =>
    -lovelockJetChristoffel ((fun a b => if a = b then 1 else 0), P, Q) c a e with hΓdef
  have hΓ : ∀ c e f, Γ c e f = Γ c f e := by
    intro c e f
    simp only [hΓdef, lovelockJetChristoffel]
    linarith [hP e f c]
  have hfirst : (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q)).2.1 = 0 := by
    funext a b e
    simp only [lovelockQuadJet, hΓdef, lovelockJetChristoffel, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
    linarith [hP a b e, hP a e b, hP b e a]
  have hQ2eq := lovelockQuadJet_unit_second Γ P Q hQef
  set Q2 := (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q)).2.2 with hQ2
  have hjet : lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), P, Q) =
      ((fun a b => if a = b then 1 else 0), 0, Q2) := Prod.ext rfl (Prod.ext hfirst rfl)
  have hsab : ∀ a b e f, Q2 a b e f = Q2 b a e f := by
    intro a b e f
    rw [hQ2eq]
    dsimp only
    rw [hQab a b e f, lovelockQuadShift_symm_ab Γ P hP a b e f]
  have hsef : ∀ a b e f, Q2 a b e f = Q2 a b f e := by
    intro a b e f
    rw [hQ2eq]
    dsimp only
    rw [hQef a b e f, lovelockQuadShift_symm_ef Γ hΓ P a b e f]
  have hposδ : (Matrix.of fun a b : ι => if a = b then (1 : ℝ) else 0).PosDef := by
    rw [lovelock_of_unit]
    exact Matrix.PosDef.one
  refine ⟨Q2, hsab, hsef, ?_, fun i j => ?_⟩
  · rw [← lovelockJetRiemann_quadJet_unit Γ hΓ P hP Q hQef, hjet]
    funext a b c d
    simp [lovelockJetRiemann, lovelockJetChristoffel]
  · rw [← lovelock_quadJet_invariant_of_natural A hNatQuad _ hposδ hP hQab hQef Γ hΓ i j, hjet]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a b
      simp [lovelockPolyJet, lovelockPolyMetric]
    · funext a b e
      simp [lovelockPolyJet, lovelockPolyFirst]
    · funext a b e f
      simp only [lovelockPolyJet, lovelockPolySecond, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [← hsef a b e f]
      ring


/-! ### Local smoothness: cutting the metric off near `δ` -/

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

theorem lovelockDist_nonneg (g : ι → ι → ℝ) : 0 ≤ lovelockDist g := by
  unfold lovelockDist
  positivity

theorem lovelockCut_eq (J : LovelockJet ι) (h : lovelockDist J.1 ≤ 1 / 200) : lovelockCut J = J := by
  have hb : lovelockBump (lovelockDist J.1) = 1 := by
    apply lovelockBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (lovelockDist_nonneg _)]
    exact h
  refine Prod.ext ?_ rfl
  funext a b
  simp only [lovelockCut, lovelockCutMetric, hb]
  ring

theorem lovelockCut_unit (J : LovelockJet ι) (h : J.1 = fun a b => if a = b then 1 else 0) :
    lovelockCut J = J := by
  refine lovelockCut_eq J ?_
  rw [h]
  simp [lovelockDist]

theorem lovelockDist_cut_lt (g : ι → ι → ℝ) : lovelockDist (lovelockCutMetric g) < 1 / 100 := by
  have hcalc : lovelockDist (lovelockCutMetric g) =
      lovelockBump (lovelockDist g) ^ 2 * lovelockDist g := by
    simp only [lovelockDist, lovelockCutMetric, add_sub_cancel_left, mul_pow, Finset.mul_sum]
  rw [hcalc]
  have h0 := lovelockBump.nonneg' (lovelockDist g)
  have h1 : lovelockBump (lovelockDist g) ≤ 1 := lovelockBump.le_one
  have hs := lovelockDist_nonneg g
  by_cases hlt : lovelockDist g < 1 / 100
  · have : lovelockBump (lovelockDist g) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have hz : lovelockBump (lovelockDist g) = 0 := by
      apply lovelockBump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
      show (1 / 100 : ℝ) ≤ _
      linarith
    rw [hz]
    norm_num

/-- Near `δ` (in Frobenius distance) the metric is a positive quadratic form. -/
theorem lovelock_positive_of_dist (J : LovelockJet ι) (h : lovelockDist J.1 < 1 / 4) :
    LovelockPositiveJet J := by
  intro v hv
  set H : ι → ι → ℝ := fun a b => J.1 a b - if a = b then 1 else 0 with hH
  set S := ∑ a, v a ^ 2 with hS
  set X := ∑ a, ∑ b, H a b * (v a * v b) with hX
  have hsplit : ∑ a, ∑ b, v a * J.1 a b * v b = S + X := by
    have hpt : ∀ a b, v a * J.1 a b * v b =
        (if a = b then v a * v b else 0) + H a b * (v a * v b) := by
      intro a b
      simp only [hH]
      split_ifs <;> ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hS, hX, sq]
  have hSpos : 0 < S := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun b _ => sq_nonneg (v b)) ⟨a, Finset.mem_univ a, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))⟩
  have hCS : X ^ 2 ≤ lovelockDist J.1 * S ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => H p.1 p.2) (fun p => v p.1 * v p.2)
    simp only [Fintype.sum_prod_type] at h
    have hvv : ∑ a, ∑ b, (v a * v b) ^ 2 = S ^ 2 := by
      rw [hS, sq (∑ a, v a ^ 2), Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hvv] at h
    exact h
  rw [hsplit]
  by_contra hneg
  push Not at hneg
  have hXS : S ^ 2 ≤ X ^ 2 := by nlinarith
  have hd := lovelockDist_nonneg J.1
  nlinarith

omit [DecidableEq ι] in
theorem lovelock_positive_of_posDef (J : LovelockJet ι) (h : (Matrix.of J.1).PosDef) :
    LovelockPositiveJet J := by
  intro v hv
  have h2 := h.dotProduct_mulVec_pos hv
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Matrix.of_apply] at h2
  refine h2.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

theorem lovelockDist_pull2 (L : Matrix ι ι ℝ) (hL : Lᵀ * L = 1) (g : ι → ι → ℝ) :
    lovelockDist (lovelockPull2 L g) = lovelockDist g := by
  have hLL : L * Lᵀ = 1 := mul_eq_one_comm.mp hL
  have hfro : ∀ h : ι → ι → ℝ, lovelockDist h = Matrix.trace ((Matrix.of h - 1)ᵀ * (Matrix.of h - 1)) := by
    intro h
    simp only [lovelockDist, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, sq]
    exact Finset.sum_comm
  have hsub : Matrix.of (lovelockPull2 L g) - 1 = Lᵀ * (Matrix.of g - 1) * L := by
    rw [lovelock_of_pull2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL]
  rw [hfro, hfro, hsub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [← mul_assoc]
  rw [mul_assoc (Lᵀ * (Matrix.of g - 1)ᵀ) L Lᵀ, hLL, mul_one, Matrix.trace_mul_comm, ← mul_assoc,
    ← mul_assoc, hLL, one_mul]

theorem lovelockCutMetric_pull2 (L : Matrix ι ι ℝ) (hL : Lᵀ * L = 1) (g : ι → ι → ℝ) :
    lovelockCutMetric (lovelockPull2 L g) = lovelockPull2 L (lovelockCutMetric g) := by
  funext i j
  have hlin : lovelockCutMetric g = fun a b =>
      (1 - lovelockBump (lovelockDist g)) * (if a = b then 1 else 0) +
        lovelockBump (lovelockDist g) * g a b := by
    funext a b
    simp only [lovelockCutMetric]
    ring
  rw [hlin, lovelockPull2_lin2, lovelockPull2_one L hL]
  simp only [lovelockCutMetric, lovelockDist_pull2 L hL]
  ring

theorem lovelockCut_linearJet (L : Matrix ι ι ℝ) (hL : Lᵀ * L = 1) (J : LovelockJet ι) :
    lovelockCut (lovelockLinearJet L J) = lovelockLinearJet L (lovelockCut J) :=
  Prod.ext (lovelockCutMetric_pull2 L hL J.1) rfl

theorem lovelockDist_contDiff : ContDiff ℝ ∞ (fun J : LovelockJet ι => lovelockDist J.1) := by
  unfold lovelockDist
  fun_prop

theorem lovelockCut_contDiff : ContDiff ℝ ∞ (lovelockCut : LovelockJet ι → LovelockJet ι) := by
  have hχ : ContDiff ℝ ∞ (fun J : LovelockJet ι => lovelockBump (lovelockDist J.1)) :=
    lovelockBump.contDiff.comp lovelockDist_contDiff
  have hg : ContDiff ℝ ∞ (fun J : LovelockJet ι => lovelockCutMetric J.1) := by
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    simp only [lovelockCutMetric]
    exact contDiff_const.add (hχ.mul (by fun_prop))
  exact hg.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)

theorem lovelock_isOpen_dist : IsOpen {J : LovelockJet ι | lovelockDist J.1 < 1 / 4} :=
  isOpen_lt lovelockDist_contDiff.continuous continuous_const

/-- The covariant divergence at the origin depends only on the germ of the tensor field. -/
theorem lovelockCovDiv_congr (g T T' : (ι → ℝ) → ι → ι → ℝ) (h : T =ᶠ[nhds 0] T') (i : ι) :
    lovelockCovDiv g T 0 i = lovelockCovDiv g T' 0 i := by
  have h0 : T 0 = T' 0 := h.eq_of_nhds
  have hp : ∀ a b k, lovelockPartial (fun y => T y a b) 0 k =
      lovelockPartial (fun y => T' y a b) 0 k := by
    intro a b k
    unfold lovelockPartial
    apply Filter.EventuallyEq.deriv_eq
    have hc : Filter.Tendsto (fun s : ℝ => (0 : ι → ℝ) + s • Pi.single k (1 : ℝ)) (nhds 0) (nhds 0) := by
      have hcont : Continuous (fun s : ℝ => (0 : ι → ℝ) + s • Pi.single k (1 : ℝ)) := by fun_prop
      simpa using hcont.tendsto 0
    exact (hc.eventually h).mono fun s hs => congrFun (congrFun hs a) b
  simp only [lovelockCovDiv, h0, hp]

/-! ### Lovelock's theorem at every positive-definite jet in four dimensions -/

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
  -- the cut-off tensor `B = A ∘ cut` is smooth everywhere and satisfies round 7's hypotheses
  set B : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ := fun i j J => A i j (lovelockCut J) with hBdef
  have hcutpos : ∀ J : LovelockJet (Fin 4), LovelockPositiveJet (lovelockCut J) := fun J =>
    lovelock_positive_of_dist _ (lt_trans (lovelockDist_cut_lt J.1) (by norm_num))
  have hB : ∀ i j, ContDiff ℝ ∞ (B i j) := by
    intro i j
    rw [contDiff_iff_contDiffAt]
    intro J
    have hlt : lovelockDist (lovelockCut J).1 < 1 / 4 :=
      lt_trans (lovelockDist_cut_lt J.1) (by norm_num)
    have hmem : lovelockCut J ∈ {K : LovelockJet (Fin 4) | lovelockDist K.1 < 1 / 4} := hlt
    have hD : {K : LovelockJet (Fin 4) | LovelockPositiveJet K} ∈ nhds (lovelockCut J) :=
      Filter.mem_of_superset (lovelock_isOpen_dist.mem_nhds hmem)
        fun K hK => lovelock_positive_of_dist K hK
    exact ((hA i j).contDiffAt hD).comp J lovelockCut_contDiff.contDiffAt
  have hBsym : ∀ i j, B i j = B j i := fun i j =>
    funext fun J => hSym i j (lovelockCut J) (hcutpos J)
  have hBnat : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      B i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          B k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
    intro q c h23 h34 i j
    have e1 : lovelockCut (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0)
        (lovelockCubicChange c))) =
        lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c)) := by
      apply lovelockCut_unit
      rw [lovelockMetricJet_cubicPullback q c h23 h34]
      funext a b
      simp [lovelockPolyJet, lovelockPolyMetric, lovelockCoordChangeJet]
    have e2 : lovelockCut (lovelockMetricJet (lovelockPolyMetric q 0)) =
        lovelockMetricJet (lovelockPolyMetric q 0) := by
      apply lovelockCut_unit
      rw [lovelockMetricJet_polyMetric]
      funext a b
      simp [lovelockPolyJet, lovelockPolyMetric]
    simp only [hBdef, e1, e2]
    exact hNatural q c h23 h34 i j
  have hBdiv : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => B a b (lovelockPolyJet q t y)) 0 i = 0 := by
    intro q t ht i
    have hcont : Continuous (fun y : Fin 4 → ℝ => lovelockDist (lovelockPolyJet q t y).1) := by
      simp only [lovelockDist, lovelockPolyJet, lovelockPolyMetric]
      fun_prop
    have hzero : lovelockDist (lovelockPolyJet q t 0).1 = 0 := by
      simp [lovelockDist, lovelockPolyJet, lovelockPolyMetric]
    have hev : ∀ᶠ y in nhds (0 : Fin 4 → ℝ), lovelockDist (lovelockPolyJet q t y).1 < 1 / 200 :=
      hcont.continuousAt.eventually_lt continuousAt_const (by rw [hzero]; norm_num)
    have heq : (fun y a b => B a b (lovelockPolyJet q t y)) =ᶠ[nhds 0]
        (fun y a b => A a b (lovelockPolyJet q t y)) :=
      hev.mono fun y hy => by
        funext a b
        simp only [hBdef, lovelockCut_eq _ hy.le]
    rw [lovelockCovDiv_congr _ _ _ heq]
    exact hDivCov q t ht i
  have hBlin : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ (J : LovelockJet (Fin 4)) (i j : Fin 4),
      B i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * B k l J := by
    intro L hL J i j
    simp only [hBdef, lovelockCut_linearJet L hL J]
    exact hNatGL L (Matrix.isUnit_det_of_left_inverse hL) _ (hcutpos J) i j
  obtain ⟨Λ, α, h7B⟩ := lovelock_four_dim_einstein B hB hBsym hBnat hBdiv hBlin
  have h7 : ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
      (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      A i j (lovelockPolyJet Q 0 0) = Λ * (if i = j then 1 else 0) +
        α * lovelockEinstein (lovelockRiemannJet Q) i j := by
    intro Q hab hef i j
    have hc : lovelockCut (lovelockPolyJet Q 0 0) = lovelockPolyJet Q 0 0 := by
      apply lovelockCut_unit
      funext a b
      simp [lovelockPolyJet, lovelockPolyMetric]
    have := h7B Q hab hef i j
    simp only [hBdef, hc] at this
    exact this
  -- general jets: steps 1 and 2
  refine ⟨Λ, α, fun J hpos hP hQab hQef i j => ?_⟩
  obtain ⟨L, hL, hLg⟩ := lovelock_exists_orthonormalizing J.1 hpos
  have h1 : (lovelockLinearJet L J).1 = fun a b => if a = b then 1 else 0 := hLg
  obtain ⟨Q, hQab', hQef', hR, hAQ⟩ := lovelock_normalize_firstJet A hNatQuad
    (lovelockLinearJet L J) h1 (fun a b e => lovelockPull3_symm L J.2.1 hP a b e)
    (fun a b e f => lovelockPull4_symm_ab L J.2.2 hQab a b e f)
    (fun a b e f => lovelockPull4_symm_ef L J.2.2 hQef a b e f)
  have hval : ∀ i j, A i j (lovelockLinearJet L J) =
      lovelockPull2 L (fun k l => Λ * J.1 k l + α * lovelockJetEinstein J k l) i j := by
    intro i j
    rw [hAQ i j, h7 Q hQab' hQef' i j, lovelockPull2_lin2, ← hR,
      ← lovelockJetEinstein_unit _ h1 i j, lovelockJetEinstein_linearJet L hL J]
    have h1' : lovelockPull2 L J.1 i j = if i = j then 1 else 0 := congrFun (congrFun hLg i) j
    rw [h1']
  have hJpos := lovelock_positive_of_posDef J hpos
  have hX : lovelockPull2 L (fun k l => A k l J) =
      lovelockPull2 L (fun k l => Λ * J.1 k l + α * lovelockJetEinstein J k l) :=
    funext fun i => funext fun j => (hNatGL L hL J hJpos i j).symm.trans (hval i j)
  have hY := congrArg (lovelockPull2 L⁻¹) hX
  rw [lovelockPull2_comp, lovelockPull2_comp, Matrix.mul_nonsing_inv _ hL, lovelockPull2_id,
    lovelockPull2_id] at hY
  exact congrFun (congrFun hY i) j

end Coelestis.GeneralRelativity
