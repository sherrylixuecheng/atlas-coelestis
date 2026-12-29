import Coelestis.GeneralRelativity.LovelockGeneralJetEinstein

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

/-! ### Proof-only definitions -/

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

/-! ### Curvature under quadratic changes at a general metric -/

omit [DecidableEq ι] in
theorem lovelockQuadJet_second (C : ι → ι → ι → ℝ) (J : LovelockJet ι)
    (hQ : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) :
    (lovelockQuadJet C J).2.2 = fun a b e f =>
      J.2.2 a b e f + lovelockQuadShiftG C J.1 a b e f + lovelockQuadShiftP C J.2.1 a b e f := by
  funext a b e f
  simp only [lovelockQuadJet, lovelockQuadShiftG, lovelockQuadShiftP]
  rw [← hQ a b e f]
  ring

omit [DecidableEq ι] in
/-- Christoffel symbols of the first kind under a quadratic change:
`Γ'_{m,ki} = Γ_{m,ki} + g_{md} C^d_{ki}` (for symmetric `g` and `C`). -/
theorem lovelockJetChristoffel_quadJet (C : ι → ι → ι → ℝ) (hC : ∀ c e f, C c e f = C c f e)
    (J : LovelockJet ι) (hg : ∀ a b, J.1 a b = J.1 b a) (m k i : ι) :
    lovelockJetChristoffel (lovelockQuadJet C J) m k i =
      lovelockJetChristoffel J m k i + ∑ d, J.1 m d * C d k i := by
  have key : (∑ c, C c m k * J.1 c i + ∑ d, C d i k * J.1 m d) +
      (∑ c, C c m i * J.1 c k + ∑ d, C d k i * J.1 m d) -
      (∑ c, C c k m * J.1 c i + ∑ d, C d i m * J.1 k d) = 2 * ∑ d, J.1 m d * C d k i := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC x k m, hg x k, hC x i m, hC x i k]
    ring
  simp only [lovelockJetChristoffel, lovelockQuadJet]
  linarith [key]

/-- Contraction of the shifted Christoffel symbols with the inverse metric. -/
theorem lovelock_contract_metric (H : Matrix ι ι ℝ) (g : ι → ι → ℝ) (hg : ∀ a b, g a b = g b a)
    (hHg : H * Matrix.of g = 1) (X Y U V : ι → ℝ) :
    ∑ p, ∑ q, H p q * ((X p + ∑ d, g p d * U d) * (Y q + ∑ d, g q d * V d)) =
      ∑ p, ∑ q, H p q * (X p * Y q) + ∑ p, X p * V p + ∑ p, U p * Y p +
        ∑ p, V p * ∑ d, g p d * U d := by
  have hGH : Matrix.of g * H = 1 := mul_eq_one_comm.mp hHg
  have eHg : ∀ p x, ∑ q, H p q * g q x = if p = x then 1 else 0 := fun p x => by
    have h := congrFun (congrFun hHg p) x
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have egH : ∀ x q, ∑ p, g x p * H p q = if x = q then 1 else 0 := fun x q => by
    have h := congrFun (congrFun hGH x) q
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have h2 : ∀ p (W : ι → ℝ), ∑ q, H p q * ∑ d, g q d * W d = W p := by
    intro p W
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hd : ∀ d, ∑ q, H p q * (g q d * W d) = (∑ q, H p q * g q d) * W d := fun d => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [hd, eHg, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∀ q (W : ι → ℝ), ∑ p, H p q * ∑ d, g p d * W d = W q := by
    intro q W
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hd : ∀ d, ∑ p, H p q * (g p d * W d) = (∑ p, g d p * H p q) * W d := fun d => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [hg p d]; ring
    simp only [hd, egH, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ p q, H p q * ((X p + ∑ d, g p d * U d) * (Y q + ∑ d, g q d * V d)) =
      H p q * (X p * Y q) + X p * (H p q * ∑ d, g q d * V d) +
        Y q * (H p q * ∑ d, g p d * U d) + (∑ d, g p d * U d) * (H p q * ∑ d, g q d * V d) :=
    fun p q => by ring
  simp only [e, Finset.sum_add_distrib]
  have t2 : ∑ p, ∑ q, X p * (H p q * ∑ d, g q d * V d) = ∑ p, X p * V p :=
    Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, h2]
  have t3 : ∑ p, ∑ q, Y q * (H p q * ∑ d, g p d * U d) = ∑ p, U p * Y p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum, h1]; ring
  have t4 : ∑ p, ∑ q, (∑ d, g p d * U d) * (H p q * ∑ d, g q d * V d) =
      ∑ p, V p * ∑ d, g p d * U d :=
    Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, h2]; ring
  rw [t2, t3, t4]

omit [DecidableEq ι] in
theorem lovelock_sum_antisymm (F : ι → ι → ℝ) (h : ∀ u v, F u v + F v u = 0) :
    ∑ u, ∑ v, F u v = 0 := by
  have h1 : ∑ u, ∑ v, F u v = ∑ u, ∑ v, F v u := Finset.sum_comm
  have h2 : ∑ u, ∑ v, (F u v + F v u) = 0 :=
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => h u v
  simp only [Finset.sum_add_distrib] at h2
  linarith

omit [DecidableEq ι] in
/-- The part of the curvature identity bilinear in `C` and `P` (pointwise in the summation index). -/
theorem lovelock_quadShiftP_core (C : ι → ι → ι → ℝ) (hC : ∀ c e f, C c e f = C c f e)
    (J : LovelockJet ι) (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (a b c d : ι) :
    lovelockRiemannJet (lovelockQuadShiftP C J.2.1) a b c d +
      (∑ p, lovelockJetChristoffel J p b c * C p a d + ∑ p, C p b c * lovelockJetChristoffel J p a d) -
      (∑ p, lovelockJetChristoffel J p b d * C p a c + ∑ p, C p b d * lovelockJetChristoffel J p a c) =
      0 := by
  obtain ⟨g, P, Q⟩ := J
  simp only at hP ⊢
  have hPX : P = fun a b e => P a b e / 2 + P b a e / 2 := by
    funext a b e
    rw [← hP a b e]
    ring
  have hCY : C = fun c e f => C c e f / 2 + C c f e / 2 := by
    funext c e f
    rw [← hC c e f]
    ring
  rw [hPX, hCY]
  simp only [lovelockRiemannJet, lovelockQuadShiftP, lovelockJetChristoffel]
  simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun x _ => by ring

omit [DecidableEq ι] in
/-- The part of the curvature identity quadratic in `C` (a double sum, antisymmetric under
exchange of the two summation indices). -/
theorem lovelock_quadShiftG_core (C : ι → ι → ι → ℝ) (hC : ∀ c e f, C c e f = C c f e)
    (g : ι → ι → ℝ) (hg : ∀ a b, g a b = g b a) (a b c d : ι) :
    lovelockRiemannJet (lovelockQuadShiftG C g) a b c d +
      ∑ p, C p a d * ∑ e, g p e * C e b c - ∑ p, C p a c * ∑ e, g p e * C e b d = 0 := by
  have hgZ : g = fun a b => g a b / 2 + g b a / 2 := by
    funext a b
    rw [← hg a b]
    ring
  have hCY : C = fun c e f => C c e f / 2 + C c f e / 2 := by
    funext c e f
    rw [← hC c e f]
    ring
  rw [hgZ, hCY]
  simp only [lovelockRiemannJet, lovelockQuadShiftG]
  simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact lovelock_sum_antisymm _ fun u v => by ring

/-- The Riemann tensor of a jet is invariant under every quadratic change of
coordinates `x = y + ½ C(y, y)` at every jet with symmetric invertible `g`, `∂g` symmetric
in `ab` and `∂²g` symmetric in `ef` (`lovelockJetRiemann_quadJet_unit` was the case `g = δ`). -/
theorem lovelockJetRiemann_quadJet (C : ι → ι → ι → ℝ) (hC : ∀ c e f, C c e f = C c f e)
    (J : LovelockJet ι) (hg : ∀ a b, J.1 a b = J.1 b a) (hdet : IsUnit (Matrix.of J.1).det)
    (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (hQ : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) :
    lovelockJetRiemann (lovelockQuadJet C J) = lovelockJetRiemann J := by
  funext a b c d
  have hHg : (Matrix.of J.1)⁻¹ * Matrix.of J.1 = 1 := Matrix.nonsing_inv_mul _ hdet
  have hsplit : ∀ (K : Matrix ι ι ℝ) (F : ι → ι → ι → ℝ),
      ∑ p, ∑ q, K p q * (F p b c * F q a d - F p b d * F q a c) =
        ∑ p, ∑ q, K p q * (F p b c * F q a d) - ∑ p, ∑ q, K p q * (F p b d * F q a c) := by
    intro K F
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : (lovelockQuadJet C J).1 = J.1 := rfl
  simp only [lovelockJetRiemann, hsplit]
  simp only [h1, lovelockJetChristoffel_quadJet C hC J hg, lovelockQuadJet_second C J hQ,
    lovelockRiemannJet]
  have k1 := lovelock_contract_metric (Matrix.of J.1)⁻¹ J.1 hg hHg
    (fun p => lovelockJetChristoffel J p b c) (fun q => lovelockJetChristoffel J q a d)
    (fun x => C x b c) (fun x => C x a d)
  have k2 := lovelock_contract_metric (Matrix.of J.1)⁻¹ J.1 hg hHg
    (fun p => lovelockJetChristoffel J p b d) (fun q => lovelockJetChristoffel J q a c)
    (fun x => C x b d) (fun x => C x a c)
  have cs := lovelock_quadShiftP_core C hC J hP a b c d
  have cd := lovelock_quadShiftG_core C hC J.1 hg a b c d
  simp only [lovelockRiemannJet] at cs cd
  beta_reduce at k1 k2
  linarith

/-- The Einstein tensor of a jet is invariant under quadratic changes at every jet with
symmetric invertible `g` and the usual symmetries of `∂g`, `∂²g`. -/
theorem lovelockJetEinstein_quadJet (C : ι → ι → ι → ℝ) (hC : ∀ c e f, C c e f = C c f e)
    (J : LovelockJet ι) (hg : ∀ a b, J.1 a b = J.1 b a) (hdet : IsUnit (Matrix.of J.1).det)
    (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (hQ : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) :
    lovelockJetEinstein (lovelockQuadJet C J) = lovelockJetEinstein J := by
  have hR := lovelockJetRiemann_quadJet C hC J hg hdet hP hQ
  have h1 : (lovelockQuadJet C J).1 = J.1 := rfl
  funext i j
  simp only [lovelockJetEinstein, lovelockJetScalar, lovelockJetRicci, hR, h1]

/-! ### Smoothness on positive jets -/

theorem lovelock_det_ne_zero_of_positive (J : LovelockJet ι) (h : LovelockPositiveJet J) :
    (Matrix.of J.1).det ≠ 0 := by
  have hinj : Function.Injective (Matrix.of J.1).mulVec := by
    intro v w hvw
    by_contra hne
    have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
    have hpos := h (v - w) hsub
    have hz : (Matrix.of J.1).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hsum : ∑ a, ∑ b, (v - w) a * J.1 a b * (v - w) b = 0 := by
      have h0 : ∀ a, (Matrix.of J.1).mulVec (v - w) a = 0 := fun a => by rw [hz]; rfl
      have h0' : ∀ a, ∑ b, J.1 a b * (v - w) b = 0 := fun a => by
        have := h0 a
        simpa [Matrix.mulVec, dotProduct] using this
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ∑ b, (v - w) a * J.1 a b * (v - w) b = (v - w) a * ∑ b, J.1 a b * (v - w) b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [this, h0' a, mul_zero]
    linarith
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

theorem lovelock_contDiff_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix ι ι ℝ) (hF : ∀ a b, ContDiff ℝ ∞ fun x => F x a b) :
    ContDiff ℝ ∞ fun x => (F x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hF _ _)

theorem lovelock_contDiffAt_inv (J₀ : LovelockJet ι) (h : (Matrix.of J₀.1).det ≠ 0) (p q : ι) :
    ContDiffAt ℝ ∞ (fun J : LovelockJet ι => (Matrix.of J.1)⁻¹ p q) J₀ := by
  have hdet : ContDiff ℝ ∞ (fun J : LovelockJet ι => (Matrix.of J.1).det) :=
    lovelock_contDiff_det (fun J : LovelockJet ι => Matrix.of J.1) fun a b => by
      simp only [Matrix.of_apply]
      fun_prop
  have hent : ∀ a b, ContDiff ℝ ∞ fun J : LovelockJet ι =>
      ((Matrix.of J.1).updateRow q (Pi.single p 1)) a b := by
    intro a b
    by_cases ha : a = q
    · subst ha
      have hc : (fun J : LovelockJet ι => ((Matrix.of J.1).updateRow a (Pi.single p 1)) a b) =
          fun _ => (Pi.single p (1 : ℝ) : ι → ℝ) b := funext fun J => by rw [Matrix.updateRow_self]
      rw [hc]
      exact contDiff_const
    · have hc : (fun J : LovelockJet ι => ((Matrix.of J.1).updateRow q (Pi.single p 1)) a b) =
          fun J => J.1 a b := funext fun J => by rw [Matrix.updateRow_ne ha, Matrix.of_apply]
      rw [hc]
      fun_prop
  have hadj : ContDiff ℝ ∞ (fun J : LovelockJet ι => (Matrix.of J.1).adjugate p q) := by
    simp only [Matrix.adjugate_apply]
    exact lovelock_contDiff_det _ hent
  have heq : (fun J : LovelockJet ι => (Matrix.of J.1)⁻¹ p q) =
      fun J => ((Matrix.of J.1).det)⁻¹ * (Matrix.of J.1).adjugate p q := by
    funext J
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet.contDiffAt.inv h).mul hadj.contDiffAt

omit [DecidableEq ι] in
theorem lovelockEinsteinH_contDiff (i j : ι) :
    ContDiff ℝ ∞ (fun x : LovelockJet ι × (ι → ι → ℝ) => lovelockEinsteinH x.1 x.2 i j) := by
  have hchr : ∀ m k i, ContDiff ℝ ∞
      (fun x : LovelockJet ι × (ι → ι → ℝ) => lovelockJetChristoffel x.1 m k i) := by
    intro m k i
    unfold lovelockJetChristoffel
    fun_prop
  have hH : ∀ p q, ContDiff ℝ ∞ (fun x : LovelockJet ι × (ι → ι → ℝ) => x.2 p q) := by
    intro p q
    fun_prop
  have hg : ContDiff ℝ ∞ (fun x : LovelockJet ι × (ι → ι → ℝ) => x.1.1 i j) := by fun_prop
  have hR2 : ∀ a b c d, ContDiff ℝ ∞
      (fun x : LovelockJet ι × (ι → ι → ℝ) => lovelockRiemannJet x.1.2.2 a b c d) := by
    intro a b c d
    unfold lovelockRiemannJet
    fun_prop
  have hRie : ∀ a b c d, ContDiff ℝ ∞
      (fun x : LovelockJet ι × (ι → ι → ℝ) => lovelockRiemannH x.1 x.2 a b c d) := by
    intro a b c d
    unfold lovelockRiemannH
    exact (hR2 a b c d).add (ContDiff.sum fun p _ => ContDiff.sum fun q _ => (hH p q).mul
      (((hchr p b c).mul (hchr q a d)).sub ((hchr p b d).mul (hchr q a c))))
  unfold lovelockEinsteinH
  exact (ContDiff.sum fun a _ => ContDiff.sum fun c _ => (hH a c).mul (hRie a i c j)).sub
    ((contDiff_const.mul (ContDiff.sum fun b _ => ContDiff.sum fun d _ => (hH b d).mul
      (ContDiff.sum fun a _ => ContDiff.sum fun c _ => (hH a c).mul (hRie a b c d)))).mul hg)

theorem lovelockJetEinstein_contDiffAt (J₀ : LovelockJet ι) (h : LovelockPositiveJet J₀) (i j : ι) :
    ContDiffAt ℝ ∞ (fun J : LovelockJet ι => lovelockJetEinstein J i j) J₀ := by
  have hinv : ContDiffAt ℝ ∞ (fun J : LovelockJet ι => fun p q => (Matrix.of J.1)⁻¹ p q) J₀ :=
    contDiffAt_pi.2 fun p => contDiffAt_pi.2 fun q =>
      lovelock_contDiffAt_inv J₀ (lovelock_det_ne_zero_of_positive J₀ h) p q
  have heq : (fun J : LovelockJet ι => lovelockJetEinstein J i j) =
      (fun x : LovelockJet ι × (ι → ι → ℝ) => lovelockEinsteinH x.1 x.2 i j) ∘
        (fun J : LovelockJet ι => (J, fun p q => (Matrix.of J.1)⁻¹ p q)) := by
    funext J
    simp only [Function.comp, lovelockEinsteinH, lovelockRiemannH, lovelockJetEinstein,
      lovelockJetScalar, lovelockJetRicci, lovelockJetRiemann]
  rw [heq]
  exact ContDiffAt.comp J₀ (lovelockEinsteinH_contDiff i j).contDiffAt (contDiffAt_id.prodMk hinv)

theorem lovelockJetEinsteinSym_contDiffAt (i j : ι) (J₀ : LovelockJet ι) (h : LovelockPositiveJet J₀) :
    ContDiffAt ℝ ∞ (lovelockJetEinsteinSym i j) J₀ :=
  ((lovelockJetEinstein_contDiffAt J₀ h i j).add (lovelockJetEinstein_contDiffAt J₀ h j i)).div_const 2

/-- The (symmetrised) Einstein tensor of a jet is smooth on the positive jets. -/
theorem lovelockJetEinsteinSym_contDiffOn (i j : ι) :
    ContDiffOn ℝ ∞ (lovelockJetEinsteinSym i j) {J | LovelockPositiveJet J} :=
  fun J hJ => (lovelockJetEinsteinSym_contDiffAt i j J hJ).contDiffWithinAt

/-! ### Naturality -/

theorem lovelockJetEinsteinSym_symm (i j : ι) (J : LovelockJet ι) :
    lovelockJetEinsteinSym i j J = lovelockJetEinsteinSym j i J := by
  simp only [lovelockJetEinsteinSym]
  ring

/-- The (symmetrised) Einstein tensor of a jet satisfies the `(0,2)`
transformation law under every invertible linear change of coordinates. -/
theorem lovelockJetEinsteinSym_natGL (L : Matrix ι ι ℝ) (hL : IsUnit L.det) (J : LovelockJet ι)
    (i j : ι) :
    lovelockJetEinsteinSym i j (lovelockLinearJet L J) =
      ∑ k, ∑ l, L k i * L l j * lovelockJetEinsteinSym k l J := by
  have hsw : ∑ k, ∑ l, L k j * L l i * lovelockJetEinstein J k l =
      ∑ k, ∑ l, L k i * L l j * lovelockJetEinstein J l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [lovelockJetEinsteinSym, lovelockJetEinstein_linearJet L hL J, lovelockPull2]
  rw [hsw, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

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
  have hg : ∀ a b, J.1 a b = J.1 b a := fun a b => by simpa using hpos.1.apply b a
  have hdet : IsUnit (Matrix.of J.1).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  rw [lovelockMetricJet_quadPullback Γ hΓ J, hJ]
  simp only [hjac, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [lovelockJetEinsteinSym, lovelockJetEinstein_quadJet Γ hΓ J hg hdet hP hQef]

/-! ### Jets at the unit metric -/

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockRiemannJet_add_mul (Q S : ι → ι → ι → ι → ℝ) (t : ℝ) :
    lovelockRiemannJet (fun a b e f => Q a b e f + t * S a b e f) =
      fun a b c d => lovelockRiemannJet Q a b c d + t * lovelockRiemannJet S a b c d := by
  funext a b c d
  simp only [lovelockRiemannJet]
  ring

theorem lovelockJetRiemann_unit (K : LovelockJet ι) (h1 : K.1 = fun a b => if a = b then 1 else 0) :
    lovelockJetRiemann K = fun a b c d => lovelockRiemannJet K.2.2 a b c d + lovelockChrSq K a b c d := by
  funext a b c d
  simp only [lovelockJetRiemann, lovelockChrSq, h1, lovelock_of_unit, inv_one, lovelock_sum_one_mul]

theorem lovelockJetEinsteinSym_flat (J : LovelockJet ι) (h1 : J.1 = fun a b => if a = b then 1 else 0)
    (h2 : J.2.1 = 0) (i j : ι) :
    lovelockJetEinsteinSym i j J = (lovelockEinstein (lovelockRiemannJet J.2.2) i j +
      lovelockEinstein (lovelockRiemannJet J.2.2) j i) / 2 := by
  have hc : lovelockChrSq J = 0 := by
    funext a b c d
    simp [lovelockChrSq, lovelockJetChristoffel, h2]
  simp only [lovelockJetEinsteinSym, lovelockJetEinstein_unit J h1, lovelockJetRiemann_unit J h1, hc,
    Pi.zero_apply, add_zero]

theorem lovelockJetEinsteinSym_line (J₀ V : LovelockJet ι)
    (h1 : J₀.1 = fun a b => if a = b then 1 else 0) (h2 : J₀.2.1 = 0) (hV : V.1 = 0) (s : ℝ)
    (i j : ι) :
    lovelockJetEinsteinSym i j (J₀ + s • V) =
      (lovelockEinstein (lovelockRiemannJet J₀.2.2) i j +
          lovelockEinstein (lovelockRiemannJet J₀.2.2) j i) / 2 +
        s * ((lovelockEinstein (lovelockRiemannJet V.2.2) i j +
          lovelockEinstein (lovelockRiemannJet V.2.2) j i) / 2) +
        s ^ 2 * ((lovelockEinstein (lovelockChrSq V) i j + lovelockEinstein (lovelockChrSq V) j i) / 2) := by
  have hs1 : (J₀ + s • V).1 = fun a b => if a = b then 1 else 0 := by
    rw [Prod.fst_add, Prod.smul_fst, h1, hV, smul_zero, add_zero]
  have hchr : lovelockChrSq (J₀ + s • V) = fun a b c d => s ^ 2 * lovelockChrSq V a b c d := by
    have hP : (J₀ + s • V).2.1 = fun a b e => s * V.2.1 a b e := by
      funext a b e
      show J₀.2.1 a b e + s * V.2.1 a b e = s * V.2.1 a b e
      rw [h2, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_add]
    funext a b c d
    simp only [lovelockChrSq, lovelockJetChristoffel, hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQ : (J₀ + s • V).2.2 = fun a b e f => J₀.2.2 a b e f + s * V.2.2 a b e f := rfl
  simp only [lovelockJetEinsteinSym, lovelockJetEinstein_unit _ hs1, lovelockJetRiemann_unit _ hs1,
    hchr, hQ, lovelockRiemannJet_add_mul]
  simp only [lovelockEinstein, lovelockScalar, lovelockRicci, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Derivative of the Einstein tensor at a normal jet `(δ, 0, Q)` in a direction that does
not move the metric: the Christoffel-squared term is quadratic and drops out. -/
theorem lovelockJetEinsteinSym_fderiv_flat (J₀ V : LovelockJet ι)
    (h1 : J₀.1 = fun a b => if a = b then 1 else 0) (h2 : J₀.2.1 = 0) (hV : V.1 = 0) (i j : ι) :
    fderiv ℝ (lovelockJetEinsteinSym i j) J₀ V =
      (lovelockEinstein (lovelockRiemannJet V.2.2) i j +
        lovelockEinstein (lovelockRiemannJet V.2.2) j i) / 2 := by
  have hpos : LovelockPositiveJet J₀ :=
    lovelock_positive_of_posDef J₀ (by rw [h1, lovelock_of_unit]; exact Matrix.PosDef.one)
  have hD : DifferentiableAt ℝ (lovelockJetEinsteinSym i j) J₀ :=
    (lovelockJetEinsteinSym_contDiffAt i j J₀ hpos).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => J₀ + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add J₀
  have hcomp : HasDerivAt (fun s : ℝ => lovelockJetEinsteinSym i j (J₀ + s • V))
      (fderiv ℝ (lovelockJetEinsteinSym i j) J₀ V) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  set E0 := (lovelockEinstein (lovelockRiemannJet J₀.2.2) i j +
    lovelockEinstein (lovelockRiemannJet J₀.2.2) j i) / 2
  set E1 := (lovelockEinstein (lovelockRiemannJet V.2.2) i j +
    lovelockEinstein (lovelockRiemannJet V.2.2) j i) / 2
  set E2 := (lovelockEinstein (lovelockChrSq V) i j + lovelockEinstein (lovelockChrSq V) j i) / 2
  have heq : (fun s : ℝ => lovelockJetEinsteinSym i j (J₀ + s • V)) =
      fun s => E0 + s * E1 + s ^ 2 * E2 :=
    funext fun s => lovelockJetEinsteinSym_line J₀ V h1 h2 hV s i j
  have hpoly : HasDerivAt (fun s : ℝ => E0 + s * E1 + s ^ 2 * E2) E1 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const E1).const_add E0).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const E2)
    convert h using 1
    · funext s
      simp
    · simp
  rw [heq] at hcomp
  exact hcomp.unique hpoly

/-! ### Divergence along cubic metrics: the contracted Bianchi identity -/

omit [DecidableEq ι] in
/-- The contracted Bianchi identity, linearised: for a third jet symmetric in its last
three indices, `∑_j Ric_ij(R(P_{·,·j})) = ½ Scal(R(P_{·,·i}))`. -/
theorem lovelockRicci_thirdJet_div (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    ∑ j, lovelockRicci (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j =
      1 / 2 * lovelockScalar (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f i) := by
  have p12 : ∀ a b e f g, lovelockPolyThird t a b e f g = lovelockPolyThird t a b f e g :=
    fun a b e f g => by simp only [lovelockPolyThird]; ring
  have p23 : ∀ a b e f g, lovelockPolyThird t a b e f g = lovelockPolyThird t a b e g f :=
    fun a b e f g => by simp only [lovelockPolyThird]; ring
  have e1 : ∀ a j, lovelockPolyThird t a j i a j = lovelockPolyThird t a j a j i := fun a j => by
    rw [p12, p23]
  have e2 : ∀ a j, lovelockPolyThird t a a i j j = lovelockPolyThird t a a j j i := fun a j => by
    rw [p12, p23]
  have e3 : ∀ a b, lovelockPolyThird t a b b a i = lovelockPolyThird t a b a b i := fun a b => by
    rw [p12]
  have hcancel : ∑ j, ∑ a, lovelockPolyThird t i j a a j = ∑ j, ∑ a, lovelockPolyThird t i a a j j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [p23, p12]
  have hbb : ∑ b, ∑ a, lovelockPolyThird t b b a a i = ∑ b, ∑ a, lovelockPolyThird t a a b b i :=
    Finset.sum_comm
  have hba : ∑ b, ∑ a, lovelockPolyThird t b a b a i = ∑ b, ∑ a, lovelockPolyThird t a b a b i :=
    Finset.sum_comm
  simp only [lovelockScalar, lovelockRicci, lovelockRiemannJet, e1, e2, e3]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hab2 : ∑ b, ∑ a, lovelockPolyThird t a b b a i = ∑ b, ∑ a, lovelockPolyThird t a b a b i :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => e3 a b
  rw [hcancel, hbb, hba, hab2]
  ring

theorem lovelockEinstein_thirdJet_div (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    ∑ j, lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j = 0 := by
  simp only [lovelockEinstein, Finset.sum_sub_distrib, lovelockRicci_thirdJet_div t i, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem lovelockPolyJet_zero_fst (q : ι → ι → ι → ι → ℝ) :
    (lovelockPolyJet q 0 0).1 = fun a b => if a = b then 1 else 0 := by
  funext a b
  simp [lovelockPolyJet, lovelockPolyMetric]

theorem lovelockPolyJet_zero_snd_fst (q : ι → ι → ι → ι → ℝ) : (lovelockPolyJet q 0 0).2.1 = 0 := by
  funext a b e
  simp [lovelockPolyJet, lovelockPolyFirst]

theorem lovelockPolyJet_zero_positive (q : ι → ι → ι → ι → ℝ) :
    LovelockPositiveJet (lovelockPolyJet q 0 0) :=
  lovelock_positive_of_posDef _ (by rw [lovelockPolyJet_zero_fst, lovelock_of_unit]; exact Matrix.PosDef.one)

/-- The divergence of the Einstein tensor along the cubic metrics, written with its
derivative at the normal jet: zero for every third jet symmetric in `ab`. -/
theorem lovelockJetEinsteinSym_div_velocity (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j) (i : ι) :
    ∑ j, fderiv ℝ (lovelockJetEinsteinSym i j) (lovelockPolyJet q 0 0)
      (lovelockPolyJetVelocity q t j) = 0 := by
  have hV : ∀ j, (lovelockPolyJetVelocity q t j).1 = 0 := fun j => by
    funext a b
    simp [lovelockPolyJetVelocity, lovelockPolyFirst]
  have hsym : ∀ j, lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) j i =
      lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j := by
    intro j
    have hC := lovelockCurv_riemannJet (fun a b e f => lovelockPolyThird t a b e f j)
      (fun a b e f => by simp only [lovelockPolyThird, ht a b])
      (fun a b e f => by simp only [lovelockPolyThird]; ring)
    obtain ⟨-, -, r3, -⟩ := hC
    simp only [lovelockEinstein, lovelockRicci]
    rw [Finset.sum_congr rfl fun a _ => r3 a i a j]
    by_cases h : i = j
    · subst h
      rfl
    · simp [h, Ne.symm h]
  have hv : ∀ j, fderiv ℝ (lovelockJetEinsteinSym i j) (lovelockPolyJet q 0 0)
      (lovelockPolyJetVelocity q t j) =
      lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j := by
    intro j
    rw [lovelockJetEinsteinSym_fderiv_flat _ _ (lovelockPolyJet_zero_fst q)
      (lovelockPolyJet_zero_snd_fst q) (hV j)]
    simp only [lovelockPolyJetVelocity]
    rw [hsym j]
    ring
  simp only [hv]
  exact lovelockEinstein_thirdJet_div t i

/-- GR-15.29: the (symmetrised) Einstein tensor of a jet is covariantly divergence-free at
the origin along every cubic metric `δ + ½ q x x + ⅙ t x x x` with `t` symmetric in `ab`
(the contracted Bianchi identity at those jets). -/
theorem lovelockJetEinsteinSym_covDiv (q : ι → ι → ι → ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j) (i : ι) :
    lovelockCovDiv (lovelockPolyMetric q t)
      (fun y a b => lovelockJetEinsteinSym a b (lovelockPolyJet q t y)) 0 i = 0 := by
  have hD : ∀ i j, HasFDerivAt (lovelockJetEinsteinSym i j)
      (fderiv ℝ (lovelockJetEinsteinSym i j) (lovelockPolyJet q 0 0)) (lovelockPolyJet q 0 0) :=
    fun i j => ((lovelockJetEinsteinSym_contDiffAt i j _ (lovelockPolyJet_zero_positive q)).differentiableAt
      (by simp)).hasFDerivAt
  rw [← lovelockPolyDivergence_eq_covDiv lovelockJetEinsteinSym q t i,
    lovelockPolyDivergence_eq lovelockJetEinsteinSym
      (fun i j => fderiv ℝ (lovelockJetEinsteinSym i j) (lovelockPolyJet q 0 0)) q hD t i]
  exact lovelockJetEinsteinSym_div_velocity q t ht i

/-- The (symmetrised) Einstein tensor of a jet is natural under the cubic
coordinate changes in the geometric form of `hNatural`. -/
theorem lovelockJetEinsteinSym_natural (q c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : ι) :
    lovelockJetEinsteinSym i j
        (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        lovelockJetEinsteinSym k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
  have hval : ∀ i j, lovelockJetEinsteinSym i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) =
      lovelockJetEinsteinSym i j (lovelockPolyJet q 0 0) := by
    intro i j
    have h1 : (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c).1 = fun a b => if a = b then 1 else 0 := by
      funext a b
      simp [lovelockPolyJet, lovelockPolyMetric, lovelockCoordChangeJet]
    have h2 : (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c).2.1 = 0 := by
      funext a b e
      simp [lovelockPolyJet, lovelockPolyFirst, lovelockCoordChangeJet]
    have hQ : (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c).2.2 = fun a b e f =>
        (lovelockPolyJet q 0 0).2.2 a b e f + (lovelockCoordChangeJet c).2.2 a b e f := rfl
    rw [lovelockJetEinsteinSym_flat _ h1 h2, lovelockJetEinsteinSym_flat _ (lovelockPolyJet_zero_fst q)
      (lovelockPolyJet_zero_snd_fst q), hQ, lovelockRiemannJet_add, lovelockRiemannJet_coordChange c h23 h34]
    simp only [Pi.zero_apply, add_zero]
  rw [lovelockMetricJet_cubicPullback q c h23 h34, lovelockMetricJet_polyMetric, hval]
  simp [(lovelockJet2_cubicChange_zero c _).2.2.1, Finset.sum_ite_eq']

/-! ### Four dimensions: GR-15.28 applied to the Einstein tensor -/

/-- The coefficients are read off at the flat jet (`Λ = 0`) and at the probe jet
`g_{00,11} = 1` (`G_22 = ½`, so `α = 1`). -/
theorem lovelockJetEinsteinSym_coefficients (Λ α : ℝ)
    (h : ∀ J : LovelockJet (Fin 4), (Matrix.of J.1).PosDef →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
      lovelockJetEinsteinSym i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j) :
    Λ = 0 ∧ α = 1 := by
  have hpos : (Matrix.of fun a b : Fin 4 => if a = b then (1 : ℝ) else 0).PosDef := by
    rw [lovelock_of_unit]
    exact Matrix.PosDef.one
  have hflat := h ((fun a b => if a = b then 1 else 0), 0, 0) hpos (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) 0 0
  have hG0 : ∀ i j, lovelockJetEinstein (((fun a b => if a = b then 1 else 0), 0, 0) : LovelockJet (Fin 4)) i j = 0 := by
    intro i j
    rw [lovelockJetEinstein_unit _ rfl]
    simp [lovelockEinstein, lovelockScalar, lovelockRicci, lovelockJetRiemann, lovelockRiemannJet,
      lovelockJetChristoffel]
  simp only [lovelockJetEinsteinSym, hG0] at hflat
  have hΛ : Λ = 0 := by
    norm_num at hflat
    linarith
  let W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b e f =>
    (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * (if e = 1 then 1 else 0) * (if f = 1 then 1 else 0)
  have hWab : ∀ a b e f, W a b e f = W b a e f := fun a b e f => by simp only [W]; ring
  have hWef : ∀ a b e f, W a b e f = W a b f e := fun a b e f => by simp only [W]; ring
  have hprobe := h ((fun a b => if a = b then 1 else 0), 0, W) hpos (fun _ _ _ => rfl) hWab hWef 2 2
  have hG : lovelockJetEinstein (((fun a b => if a = b then 1 else 0), 0, W) : LovelockJet (Fin 4)) 2 2 =
      1 / 2 := by
    rw [lovelockJetEinstein_unit _ rfl]
    have hR : lovelockJetRiemann (((fun a b => if a = b then 1 else 0), 0, W) : LovelockJet (Fin 4)) =
        lovelockRiemannJet W := by
      rw [lovelockJetRiemann_unit _ rfl]
      funext a b c d
      simp [lovelockChrSq, lovelockJetChristoffel]
    rw [hR]
    norm_num [lovelockEinstein, lovelockScalar, lovelockRicci, lovelockRiemannJet, W, Fin.sum_univ_four]
  simp only [lovelockJetEinsteinSym, hG, hΛ] at hprobe
  refine ⟨hΛ, ?_⟩
  norm_num at hprobe
  linarith

end Coelestis.GeneralRelativity
