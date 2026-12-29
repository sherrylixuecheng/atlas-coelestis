import Coelestis.GeneralRelativity.LovelockNaturalJetGeometry
import Mathlib.Analysis.Calculus.Taylor

/-!
# GR-15 · Polynomial form on the normal slice and reduction to the curvature

**Theory.** Navarro–Navarro, *Lovelock's theorem revisited* (arXiv:1005.2386),
Corollary 2.3: a symmetric, natural, divergence-free (0,2)-tensor is polynomial
of degree at most `⌊(n−1)/2⌋`, because its higher derivatives vanish (Lemma 2.2).
Their Theorem 1.3 (attributed there to Stredder) reduces a natural tensor to a
function of the normal-coordinate jet `δ_ab + g_{ab,cd}`. Rounds 1–5
(`LovelockNaturalJetGeometry`, GR-15.15) proved the vanishing part: in `n`
coordinates the `(m+1)`-th derivative pair arrays at every normal jet vanish when
`n < 2m + 3`. This module takes the next two steps on the slice of jets
`(δ, 0, Q)`.

**Setting.** As in rounds 3–5, `A : ι → ι → LovelockJet ι → ℝ` is a family of
functions of the second-order jet; `lovelockPolyJet q 0 0 = (δ, 0, ½(q + qᵀ_{ef}))` are
the jets with `g = δ`, `∂g = 0`. A second jet `Q` is *symmetric* when it is
symmetric in `ab` and in `ef`.
* `lovelockRiemannJet Q` is `R_{abcd} = ½(g_{ad,bc} + g_{bc,ad} − g_{ac,bd} − g_{bd,ac})`,
  the coordinate expression of the curvature where `∂g = 0` (one sign convention).
* `lovelockNormalJetOfRiemann R` is `−⅓(R_{aebf} + R_{afbe})`, the second derivatives
  of the metric in normal coordinates with curvature `R`.
* `lovelockNormalGauge Q` is the cubic coordinate change `x = y + ⅙ c(y,y,y)` with
  `c = (3/2) Sym_{bef} Q − Sym_{abef} Q`, which brings `(δ, 0, Q)` to normal form.

**Results.**
* `lovelock_normalSlice_taylor`: if every `(m+1)`-th derivative pair array
  vanishes at every normal jet, then `A(δ, 0, q + T)` equals the Taylor polynomial of
  degree `m` of `A` at `(δ, 0, q)` evaluated at `(0, 0, T)`, for every symmetric `T`.
  Proof: expand `(0,0,T)` in the symmetrised unit directions, so the `(m+1)`-th
  derivative along the line is a combination of pair-array entries; then Taylor's
  theorem with Lagrange remainder on the line (`lovelock_line_taylor`).
* GR-15.16 `lovelock_normalSlice_polynomial_geometric`: the same from the geometric
  hypotheses of GR-15.15 when `n < 2m + 3`.
* `lovelockRiemannJet_coordChange`: the jets `c_{abef} + c_{baef}` of cubic
  coordinate changes carry no curvature.
* GR-15.17 `lovelock_normalGauge_decomp`: every symmetric `Q` is the normal jet of its
  curvature plus the jet of the cubic change `lovelockNormalGauge Q`.
* GR-15.18 `lovelock_normalSlice_eq_riemann`: a tensor invariant under the cubic
  coordinate-change jets (round 4's `hNat`) satisfies
  `A(δ, 0, Q) = A(δ, 0, normal jet of R(Q))`; on the slice it depends on `Q` only
  through its curvature.
* GR-15.19 `lovelock_normalSlice_riemann_polynomial`: under the geometric hypotheses,
  for `n < 2m + 3`, `A(δ, 0, Q)` is a polynomial of degree at most `m` in `R(Q)`.
* GR-15.20 `lovelock_four_dim_affine_in_riemann`: in four dimensions,
  `A_ij(δ, 0, Q) = A_ij(flat) + DA_ij(flat)·(0, 0, normal jet of R(Q))`, affine in
  the curvature.

**Assumptions and what is not covered.** Everything is on the slice `g = δ`,
`∂g = 0`; reaching it from a general jet needs naturality under linear and
quadratic coordinate changes, which the hypotheses (cubic changes only) do not
provide, so the reduction of a general jet is not formalized. The directions are
restricted to symmetric second jets; the antisymmetric parts of the unconstrained
arrays are not controlled. Not covered: `O(n)`-equivariance of the constant term
and of the linear map `R ↦ DA(flat)·(0,0,N(R))` (which would give `A(flat) = Λδ`
and `ℓ(R) = α Ric + β Scal δ`), the divergence condition on `ℓ` (`β = −α/2`), and so
the identification `A = α G + Λ g`; also the invariant theory of N–N Lemma 2.2 in
general dimension. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped ContDiff Nat

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Riemann-type combination of second metric derivatives at a jet with `∂g = 0`:
`R_{abcd} = ½ (g_{ad,bc} + g_{bc,ad} − g_{ac,bd} − g_{bd,ac})`. -/
noncomputable def lovelockRiemannJet (Q : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  1 / 2 * (Q a d b c + Q b c a d - Q a c b d - Q b d a c)

/-- Second derivatives of the metric in normal coordinates with curvature `R`:
`g_{ab,ef} = −⅓ (R_{aebf} + R_{afbe})`. -/
noncomputable def lovelockNormalJetOfRiemann (R : ι → ι → ι → ι → ℝ) (a b e f : ι) : ℝ :=
  -(1 / 3) * (R a e b f + R a f b e)

/-- The cubic coordinate change `x = y + ⅙ c(y, y, y)` that brings the jet
`(δ, 0, Q)` to normal form: `c = (3/2) Sym_{bef} Q − Sym_{abef} Q`, written for `Q`
symmetric in `ab` and in `ef`. -/
noncomputable def lovelockNormalGauge (Q : ι → ι → ι → ι → ℝ) (a b e f : ι) : ℝ :=
  1 / 2 * (Q a b e f + Q a e b f + Q a f b e) -
    1 / 6 * (Q a b e f + Q e f a b + Q a e b f + Q b f a e + Q a f b e + Q b e a f)

/-! ### Taylor's theorem along a line -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function whose `(m+1)`-th derivative along the direction `v` vanishes
on the line through `x` is, at `x + v`, its Taylor polynomial of degree `m`. -/
theorem lovelock_line_taylor (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (m : ℕ) (x v : E)
    (hv : ∀ s : ℝ, iteratedFDeriv ℝ (m + 1) f (x + s • v) (fun _ => v) = 0) :
    f (x + v) =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hLs : ∀ s : ℝ, L s = s • v := fun s => by simp [L]
  have hfx : ContDiff ℝ ∞ (fun y => f (x + y)) := hf.comp (contDiff_const.add contDiff_id)
  let g : ℝ → ℝ := (fun y => f (x + y)) ∘ L
  have hgc : ContDiff ℝ ∞ g := hfx.comp L.contDiff
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => by
    exact_mod_cast (ENat.natCast_lt_top k).le
  have hiter : ∀ (k : ℕ) (s : ℝ),
      iteratedDeriv k g s = iteratedFDeriv ℝ k f (x + s • v) (fun _ => v) := by
    intro k s
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hfx s (hle k)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_left, hLs, one_smul]
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  obtain ⟨y, -, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h01
    (hgc.of_le (by exact_mod_cast hle (m + 1))).contDiffOn
  rw [hiter, hv, zero_mul, zero_div, sub_eq_zero] at hy
  have hg1 : g 1 = f (x + v) := by simp [g, hLs]
  rw [← hg1, hy, taylor_within_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h01)
    (hgc.contDiffAt.of_le (hle k)) Set.left_mem_uIcc, hiter]
  simp

end Taylor

/-! ### Step 1: polynomial form on the normal slice -/

/-- A second-derivative direction symmetric in `ab` and in `ef` is a combination
of the symmetrised unit directions. -/
theorem lovelock_symDir_expand (T : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, T a b e f = T b a e f) (hef : ∀ a b e f, T a b e f = T a b f e) :
    ((0, 0, T) : LovelockJet ι) =
      ∑ p : (ι × ι) × (ι × ι), T p.1.1 p.1.2 p.2.1 p.2.2 •
        lovelockJetSymBasis p.1.1 p.1.2 p.2.1 p.2.2 := by
  ext a' b' c' d'
  · simp [Prod.fst_sum, lovelockJetSymBasis]
  · simp [Prod.snd_sum, Prod.fst_sum, lovelockJetSymBasis]
  · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      lovelockJetSymBasis, Fintype.sum_prod_type]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← hab a' b' c' d', ← hef a' b' c' d', ← hab a' b' d' c', ← hef a' b' c' d']
    ring

/-- Pair array with free pair `(i, j)` and derivative blocks `r`. -/
def lovelockBlockArray {m : ℕ} (i j : ι) (r : Fin m → (ι × ι) × (ι × ι)) :
    Fin (m * 2 + 1) → ι × ι :=
  Fin.cons (i, j) (fun s => if (finProdFinEquiv.symm s).2 = 0 then (r (finProdFinEquiv.symm s).1).1
    else (r (finProdFinEquiv.symm s).1).2)

omit [Fintype ι] in
theorem lovelockJetBlockDir_blockArray {m : ℕ} (i j : ι) (r : Fin m → (ι × ι) × (ι × ι)) :
    lovelockJetBlockDir (lovelockBlockArray i j r) =
      fun h => lovelockJetSymBasis (r h).1.1 (r h).1.2 (r h).2.1 (r h).2.2 := by
  funext h
  simp only [lovelockJetBlockDir, lovelockBlockArray, lovelockBlockSlot, Fin.cons_succ,
    Equiv.symm_apply_apply]
  simp

/-- Polynomial form on the normal slice: if every `(m+1)`-th derivative pair array
vanishes at every normal jet, then along the normal slice `A` equals its Taylor
polynomial of degree `m` in every second-derivative direction `T` symmetric in
`ab` and in `ef`. -/
theorem lovelock_normalSlice_taylor (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (m : ℕ)
    (hCut : ∀ (q : ι → ι → ι → ι → ℝ) (x : Fin ((m + 1) * 2 + 1) → ι × ι),
      lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0) x = 0)
    (q T : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, T a b e f = T b a e f) (hef : ∀ a b e f, T a b e f = T a b f e) (i j : ι) :
    A i j (lovelockPolyJet (q + T) 0 0) =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (A i j) (lovelockPolyJet q 0 0) (fun _ => ((0, 0, T) : LovelockJet ι)) := by
  have hq : lovelockPolyJet (q + T) 0 0 = lovelockPolyJet q 0 0 + ((0, 0, T) : LovelockJet ι) := by
    simpa using (lovelockPolyJet_add_dir q T hef 1).symm
  rw [hq]
  refine lovelock_line_taylor (A i j) (hA i j) m _ _ (fun s => ?_)
  rw [lovelockPolyJet_add_dir q T hef s, lovelock_symDir_expand T hab hef,
    ContinuousMultilinearMap.map_sum]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ _
    (fun k => T (r k).1.1 (r k).1.2 (r k).2.1 (r k).2.2)
    (fun k => lovelockJetSymBasis (r k).1.1 (r k).1.2 (r k).2.1 (r k).2.2)]
  have hr := hCut (q + s • T) (lovelockBlockArray i j r)
  rw [lovelockJetDerivPair, lovelockJetBlockDir_blockArray] at hr
  simp only [lovelockBlockArray, Fin.cons_zero] at hr
  rw [hr, smul_zero]

/-! ### Step 2: reduction to the curvature on the normal slice -/

omit [Fintype ι] [DecidableEq ι] in
/-- An array symmetric in `ab` and in `ef` equals its symmetrisation. -/
theorem lovelock_eq_symmetrise (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) :
    Q = fun a b e f => (Q a b e f + Q b a e f + Q a b f e + Q b a f e) / 4 := by
  funext a b e f
  rw [← hab a b f e, ← hab a b e f, ← hef a b e f]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- An array symmetric in its last three indices equals its symmetrisation there. -/
theorem lovelock_eq_symmetrise3 (c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) :
    c = fun a b e f => (c a b e f + c a b f e + c a e b f + c a e f b + c a f b e + c a f e b) / 6 := by
  funext a b e f
  have h1 : c a b f e = c a b e f := (h34 a b e f).symm
  have h2 : c a e b f = c a b e f := (h23 a b e f).symm
  have h3 : c a e f b = c a b e f := by rw [← h34 a e b f, ← h23 a b e f]
  have h4 : c a f b e = c a b e f := by rw [← h23 a b f e, ← h34 a b e f]
  have h5 : c a f e b = c a b e f := by rw [← h34 a f b e, ← h23 a b f e, ← h34 a b e f]
  rw [h1, h2, h3, h4, h5]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The jets of cubic coordinate changes carry no curvature. -/
theorem lovelockRiemannJet_coordChange (c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) :
    lovelockRiemannJet (lovelockCoordChangeJet c).2.2 = 0 := by
  funext a b c' d
  simp only [lovelockRiemannJet, lovelockCoordChangeJet, Pi.zero_apply]
  rw [lovelock_eq_symmetrise3 c h23 h34]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Every second jet `Q` (symmetric in `ab` and `ef`) is the normal-coordinate jet
of its own curvature shifted by the jet of the cubic change `lovelockNormalGauge Q`. -/
theorem lovelock_normalGauge_decomp (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (a b e f : ι) :
    Q a b e f = lovelockNormalJetOfRiemann (lovelockRiemannJet Q) a b e f +
      (lovelockNormalGauge Q a b e f + lovelockNormalGauge Q b a e f) := by
  simp only [lovelockNormalJetOfRiemann, lovelockRiemannJet, lovelockNormalGauge]
  rw [lovelock_eq_symmetrise Q hab hef]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockNormalGauge_symm23 (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (a b e f : ι) :
    lovelockNormalGauge Q a b e f = lovelockNormalGauge Q a e b f := by
  simp only [lovelockNormalGauge]
  rw [lovelock_eq_symmetrise Q hab hef]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockNormalGauge_symm34 (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (a b e f : ι) :
    lovelockNormalGauge Q a b e f = lovelockNormalGauge Q a b f e := by
  simp only [lovelockNormalGauge]
  rw [lovelock_eq_symmetrise Q hab hef]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockNormalJetOfRiemann_symm01 (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (a b e f : ι) :
    lovelockNormalJetOfRiemann (lovelockRiemannJet Q) a b e f =
      lovelockNormalJetOfRiemann (lovelockRiemannJet Q) b a e f := by
  simp only [lovelockNormalJetOfRiemann, lovelockRiemannJet]
  rw [lovelock_eq_symmetrise Q hab hef]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockNormalJetOfRiemann_symm23 (R : ι → ι → ι → ι → ℝ) (a b e f : ι) :
    lovelockNormalJetOfRiemann R a b e f = lovelockNormalJetOfRiemann R a b f e := by
  simp only [lovelockNormalJetOfRiemann]
  ring

/-- Reconstruction on the normal slice: a tensor invariant under the jets of the
cubic coordinate changes takes, at the jet `(δ, 0, Q)`, the value it takes at the
normal-coordinate jet of the curvature of `Q`. -/
theorem lovelock_normalSlice_eq_riemann (A : ι → ι → LovelockJet ι → ℝ)
    (hNat : ∀ (q c : ι → ι → ι → ι → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : ι) :
    A i j (lovelockPolyJet Q 0 0) =
      A i j (lovelockPolyJet (lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) 0 0) := by
  have hJ : lovelockPolyJet Q 0 0 =
      lovelockPolyJet (lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) 0 0 +
        lovelockCoordChangeJet (lovelockNormalGauge Q) := by
    simp only [lovelockPolyJet, lovelockCoordChangeJet, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext a b
      simp [lovelockPolyMetric]
    · funext a b e
      simp [lovelockPolyFirst]
    · funext a b e f
      simp only [lovelockPolySecond, Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero,
        add_zero, mul_zero]
      rw [← hef a b e f, lovelockNormalJetOfRiemann_symm23 _ a b f e,
        lovelock_normalGauge_decomp Q hab hef]
      ring
  rw [hJ, hNat _ _ (lovelockNormalGauge_symm23 Q hab hef) (lovelockNormalGauge_symm34 Q hab hef)]

/-! ### Geometric corollaries -/

/-- Polynomial form from the geometric hypotheses: for a `C^∞` symmetric tensor that
is natural under the cubic coordinate changes and covariantly divergence-free along
cubic metrics, in `n < 2m + 3` coordinates `A` is, along the normal slice, its Taylor
polynomial of degree `m` in every second-jet direction symmetric in `ab` and `ef`. -/
theorem lovelock_normalSlice_polynomial_geometric {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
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
    (q T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hab : ∀ a b e f, T a b e f = T b a e f) (hef : ∀ a b e f, T a b e f = T a b f e) (i j : Fin n) :
    A i j (lovelockPolyJet (q + T) 0 0) =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (A i j) (lovelockPolyJet q 0 0)
          (fun _ => ((0, 0, T) : LovelockJet (Fin n))) :=
  lovelock_normalSlice_taylor A hA m
    (fun q x => lovelockJetDerivPair_dimension_cutoff_geometric hDim A hA hSym hNatural hDivCov q x)
    q T hab hef i j

/-- Curvature polynomial: under the same hypotheses, in `n < 2m + 3` coordinates the
value of `A` at the jet `(δ, 0, Q)` is a polynomial of degree at most `m` in the
curvature `R(Q)`, namely the Taylor polynomial at the flat jet evaluated at the
normal-coordinate jet of `R(Q)`. -/
theorem lovelock_normalSlice_riemann_polynomial {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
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
    (Q : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : Fin n) :
    A i j (lovelockPolyJet Q 0 0) =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (A i j) (lovelockPolyJet 0 0 0)
          (fun _ => ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) : LovelockJet (Fin n))) := by
  rw [lovelock_normalSlice_eq_riemann A
    (fun q c h23 h34 i j => lovelock_coordChange_invariant_of_natural A hNatural q c h23 h34 i j)
    Q hab hef i j, ← zero_add (lovelockNormalJetOfRiemann (lovelockRiemannJet Q))]
  rw [lovelock_normalSlice_polynomial_geometric hDim A hA hSym hNatural hDivCov 0 _
    (lovelockNormalJetOfRiemann_symm01 Q hab hef) (lovelockNormalJetOfRiemann_symm23 _) i j, zero_add]

/-- Four dimensions: under the same hypotheses the tensor is affine in the curvature
on the normal slice, `A_ij(δ, 0, Q) = A_ij(flat) + DA_ij(flat)·(normal jet of R(Q))`. -/
theorem lovelock_four_dim_affine_in_riemann
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : Fin 4) :
    A i j (lovelockPolyJet Q 0 0) =
      A i j (lovelockPolyJet 0 0 0) +
        fderiv ℝ (A i j) (lovelockPolyJet 0 0 0)
          ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) : LovelockJet (Fin 4)) := by
  rw [lovelock_normalSlice_riemann_polynomial (m := 1) (by norm_num) A hA hSym hNatural hDivCov
    Q hab hef i j]
  simp [Finset.sum_range_succ, iteratedFDeriv_one_apply]

end Coelestis.GeneralRelativity
