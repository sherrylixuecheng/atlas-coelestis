import CoelestisStatements.GeneralRelativity.LovelockNaturalJetGeometry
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


/-- Pair array with free pair `(i, j)` and derivative blocks `r`. -/
def lovelockBlockArray {m : ℕ} (i j : ι) (r : Fin m → (ι × ι) × (ι × ι)) :
    Fin (m * 2 + 1) → ι × ι :=
  Fin.cons (i, j) (fun s => if (finProdFinEquiv.symm s).2 = 0 then (r (finProdFinEquiv.symm s).1).1
    else (r (finProdFinEquiv.symm s).1).2)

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
  sorry

omit [Fintype ι] [DecidableEq ι] in
/-- The jets of cubic coordinate changes carry no curvature. -/
theorem lovelockRiemannJet_coordChange (c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) :
    lovelockRiemannJet (lovelockCoordChangeJet c).2.2 = 0 := by
  sorry

omit [Fintype ι] [DecidableEq ι] in
/-- Every second jet `Q` (symmetric in `ab` and `ef`) is the normal-coordinate jet
of its own curvature shifted by the jet of the cubic change `lovelockNormalGauge Q`. -/
theorem lovelock_normalGauge_decomp (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (a b e f : ι) :
    Q a b e f = lovelockNormalJetOfRiemann (lovelockRiemannJet Q) a b e f +
      (lovelockNormalGauge Q a b e f + lovelockNormalGauge Q b a e f) := by
  sorry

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
  sorry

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
          (fun _ => ((0, 0, T) : LovelockJet (Fin n))) := by
  sorry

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
