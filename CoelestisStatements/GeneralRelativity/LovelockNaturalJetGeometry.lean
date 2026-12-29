import CoelestisStatements.GeneralRelativity.LovelockNaturalJetPairSymmetry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# GR-15 · Geometric meaning of the naturality and divergence hypotheses; smooth cutoff

**Theory.** Navarro–Navarro, *Lovelock's theorem revisited* (arXiv:1005.2386),
work with a natural tensor `A_ij(g, ∂g, ∂²g)` at a normal jet. Round 4
(`LovelockNaturalJetPairSymmetry`) derived all pair symmetries of its derivative
arrays from three properties of `A`: `hSym`, `hNat` (invariance of `A` when the
second jet is shifted by `c_{abef} + c_{baef}`) and `hDiv` (vanishing of the
coordinate divergence `∑_j ∂_j (A_ij ∘ j²g)(0)` along cubic metrics). It stated
two jet computations only in prose and assumed analyticity for the cutoff at
order ≥ 2. This module formalizes both computations and removes analyticity.

**Setting.** Coordinates `y ∈ ι → ℝ`; a metric field is `G : (ι → ℝ) → ι → ι → ℝ`.
* `lovelockCubicChange c` is the coordinate change `x^a = y^a + ⅙ c_{abef} y^b y^e y^f`.
* `lovelockPullback G φ` is `(φ^*G)_ab(y) = ∑_{cd} ∂_aφ^c(y) ∂_bφ^d(y) G_cd(φ(y))`, with
  the Jacobian taken as the Fréchet derivative.
* `lovelockMetricJet G` is the second-order jet at the origin: `G_ab(0)`,
  `∂_e G_ab(0)` and `∂_f ∂_e G_ab(0)` as iterated Fréchet derivatives.
* `lovelockPartial`, `lovelockChristoffel` and `lovelockCovDiv` give the
  coordinate partial derivative (along coordinate lines), the Christoffel symbols
  `Γ^l_{ki} = ½ g^{lm}(∂_k g_{mi} + ∂_i g_{mk} − ∂_m g_{ki})` with `g^{lm}` the matrix
  inverse, and the covariant divergence `g^{jk}(∂_k T_ij − Γ^l_{ki} T_lj − Γ^l_{kj} T_il)`.

**Results.**
* `lovelock_iteratedFDeriv_comp_perm` (helper; Schwarz's theorem at every order):
  the `k`-th iterated Fréchet derivative of a `C^∞` map is invariant under every
  permutation of its arguments. Mathlib states this for analytic maps only;
  the proof is an induction on `k` from `ContDiffAt.isSymmSndFDerivAt`, using
  `Equiv.Perm.decomposeFin` to generate permutations.
* GR-15.14 `lovelockJetDerivPair_dimension_cutoff_smooth`: `lovelockJetDerivPair_dimension_cutoff` under
  `ContDiff ℝ ∞` instead of `ContDiff ℝ ω`.
* `lovelockMetricJet_polyMetric`: the Fréchet jet of round 3's cubic
  metric is round 3's `lovelockPolyJet q t 0` (the jets used so far are the
  genuine jets).
* `lovelockMetricJet_cubicPullback`: for `c` symmetric in its last three
  indices, the jet of the pull-back of `δ + ½ q x x` by the cubic change is
  `lovelockPolyJet q 0 0 + lovelockCoordChangeJet c`; this is round 4's documented
  computation (i).
* `lovelock_coordChange_invariant_of_natural`: naturality under the cubic
  changes, stated as the `(0,2)` transformation law
  `A_ij(j²(φ^*G)(0)) = ∂_iφ^k(0) ∂_jφ^l(0) A_kl(j²G(0))`, implies round 4's `hNat`
  (the Jacobian at the origin is `1`).
* `lovelockCovDiv_eq_of_flat`: where `g = δ` and `∂g = 0`, the covariant
  divergence equals the coordinate divergence (Christoffel symbols vanish).
* `lovelockPolyDivergence_eq_covDiv`: round 3's divergence along a cubic
  metric is the covariant divergence of `y ↦ A(j²g(y))` at the origin; this is
  round 4's documented computation (ii).
* GR-15.15 `lovelockJetDerivPair_dimension_cutoff_geometric`: the every-order
  cutoff with the geometric hypotheses (smoothness, symmetry, naturality under
  cubic changes, vanishing covariant divergence along cubic metrics).

**Assumptions and what is not covered.** As in rounds 3–4 the arrays `q`, `t`, `c`
range over all real arrays, including arrays that are not symmetric in the
metric indices, and naturality is assumed only for the cubic changes and the
quadratic metrics `δ + ½ q x x`; a natural tensor defined only on symmetric
nondegenerate metrics must be extended to these arrays. The covariant divergence
is taken at the origin only, where it is used. Not covered: the polynomial form
of `A` from the vanishing derivative arrays, the reconstruction of `A` from
normal jets, the invariant theory of N–N Lemma 2.2 and the identification with
the Einstein tensor and `Λ g` in four dimensions. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cubic coordinate change `x^a = y^a + ⅙ c_{abef} y^b y^e y^f`. -/
noncomputable def lovelockCubicChange (c : ι → ι → ι → ι → ℝ) (y : ι → ℝ) (a : ι) : ℝ :=
  y a + 1 / 6 * ∑ b, ∑ e, ∑ f, c a b e f * y b * y e * y f

/-- Pull-back of a metric field `G` by a coordinate change `φ`:
`(φ^*G)_ab(y) = ∑_{cd} ∂_a φ^c(y) ∂_b φ^d(y) G_cd(φ(y))`. -/
noncomputable def lovelockPullback (G : (ι → ℝ) → ι → ι → ℝ) (φ : (ι → ℝ) → ι → ℝ) (y : ι → ℝ)
    (a b : ι) : ℝ :=
  ∑ c, ∑ d, fderiv ℝ (fun z => φ z c) y (Pi.single a 1) *
    fderiv ℝ (fun z => φ z d) y (Pi.single b 1) * G (φ y) c d

/-- The second-order jet at the origin of a metric field: values `G_ab(0)`, first
derivatives `∂_e G_ab(0)` and second derivatives `∂_f ∂_e G_ab(0)` (Fréchet
derivatives in the coordinate directions). -/
noncomputable def lovelockMetricJet (G : (ι → ℝ) → ι → ι → ℝ) : LovelockJet ι :=
  (fun a b => G 0 a b, fun a b e => fderiv ℝ (fun y => G y a b) 0 (Pi.single e 1),
    fun a b e f => fderiv ℝ (fun y => fderiv ℝ (fun z => G z a b) y (Pi.single e 1)) 0
      (Pi.single f 1))

/-- Coordinate partial derivative `∂_k F(x)`: the derivative along the `k`-th
coordinate line. -/
noncomputable def lovelockPartial (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  deriv (fun s : ℝ => F (x + s • Pi.single k 1)) 0

/-- Christoffel symbols `Γ^l_{ki} = ½ g^{lm}(∂_k g_{mi} + ∂_i g_{mk} − ∂_m g_{ki})` of a
metric field at `x` (`g^{lm}` the matrix inverse of `g_{ab}(x)`). -/
noncomputable def lovelockChristoffel (g : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ) (l k i : ι) : ℝ :=
  1 / 2 * ∑ m, (Matrix.of fun a b => g x a b)⁻¹ l m *
    (lovelockPartial (fun y => g y m i) x k + lovelockPartial (fun y => g y m k) x i -
      lovelockPartial (fun y => g y k i) x m)

/-- Covariant divergence `g^{jk} ∇_k T_{ij}` at `x` of a `(0,2)`-tensor field `T`, with
`∇_k T_{ij} = ∂_k T_{ij} − Γ^l_{ki} T_{lj} − Γ^l_{kj} T_{il}`. -/
noncomputable def lovelockCovDiv (g T : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ∑ k, (Matrix.of fun a b => g x a b)⁻¹ j k *
    (lovelockPartial (fun y => T y i j) x k - ∑ l, lovelockChristoffel g x l k i * T x l j -
      ∑ l, lovelockChristoffel g x l k j * T x i l)

/-- Dimension cutoff at every order for smooth tensors (`lovelockJetDerivPair_dimension_cutoff` without
analyticity): for a `C^∞` symmetric tensor `A` that is natural and
divergence-free along cubic metrics through every normal jet, in `n` coordinates
the `(m+1)`-th derivative array at a normal jet vanishes when `n < 2(m+1)+1`. The
interchange of two derivative variables uses `lovelock_iteratedFDeriv_comp_perm`. -/
theorem lovelockJetDerivPair_dimension_cutoff_smooth {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNat : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (hDiv : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ) (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A q t i = 0)
    (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n) :
    lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0) x = 0 := by
  sorry

/-- Second-order data of a smooth function at a point. -/
def LovelockJet2 (h : (ι → ℝ) → ℝ) (x : ι → ℝ) (v0 : ℝ) (v1 : ι → ℝ) (v2 : ι → ι → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ h x = v0 ∧ (∀ e, fderiv ℝ h x (Pi.single e 1) = v1 e) ∧
    ∀ e f, fderiv ℝ (fun y => fderiv ℝ h y (Pi.single e 1)) x (Pi.single f 1) = v2 e f

/-- The Fréchet second-order jet of the polynomial metric at the origin is the
round-3 jet `lovelockPolyJet q t 0`. -/
theorem lovelockMetricJet_polyMetric (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) :
    lovelockMetricJet (lovelockPolyMetric q t) = lovelockPolyJet q t 0 := by
  sorry

/-- The second-order jet at the origin of the pull-back of the quadratic metric
`δ + ½ q x x` by the cubic coordinate change `x = y + ⅙ c(y, y, y)` (`c`
symmetric in its last three indices) is the normal jet shifted by
`c_{abef} + c_{baef}` in the second derivatives. -/
theorem lovelockMetricJet_cubicPullback (q c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) :
    lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c)) =
      lovelockPolyJet q 0 0 + lovelockCoordChangeJet c := by
  sorry

/-- Naturality under the cubic coordinate changes, stated geometrically (the
components of `A` at the pulled-back jet are the pulled-back components), gives
round 4's `hNat`: the Jacobian is `1` at the origin and the pulled-back jet is the
shifted normal jet. -/
theorem lovelock_coordChange_invariant_of_natural (A : ι → ι → LovelockJet ι → ℝ)
    (hNatural : ∀ (q c : ι → ι → ι → ι → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (q c : ι → ι → ι → ι → ℝ) (h23 : ∀ a b e f, c a b e f = c a e b f)
    (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : ι) :
    A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0) := by
  sorry

/-- Where the metric equals `δ` and its first derivatives vanish, the covariant
divergence is the coordinate divergence. -/
theorem lovelockCovDiv_eq_of_flat (g T : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ)
    (hg : ∀ a b, g x a b = if a = b then 1 else 0)
    (hdg : ∀ a b k, lovelockPartial (fun y => g y a b) x k = 0) (i : ι) :
    lovelockCovDiv g T x i = ∑ j, lovelockPartial (fun y => T y i j) x j := by
  sorry

/-- The coordinate divergence along a cubic metric at the origin (round 3's
`lovelockPolyDivergence`) is the covariant divergence of the tensor field
`y ↦ A(j²g(y))` there: at the origin the metric is `δ` and its first
derivatives vanish. -/
theorem lovelockPolyDivergence_eq_covDiv (A : ι → ι → LovelockJet ι → ℝ)
    (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    lovelockPolyDivergence A q t i =
      lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i := by
  sorry

/-- Dimension cutoff at every order with the geometric hypotheses: for a `C^∞`
symmetric tensor `A` that is natural under the cubic coordinate changes (its
components at the pulled-back jet are the pulled-back components) and whose
covariant divergence vanishes at the origin along every cubic metric with normal
second-order part, in `n` coordinates the `(m+1)`-th derivative array at every
normal jet vanishes when `n < 2(m+1)+1`. -/
theorem lovelockJetDerivPair_dimension_cutoff_geometric {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ)
      (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n) :
    lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0) x = 0 := by
  sorry

end Coelestis.GeneralRelativity
