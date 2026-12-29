import CoelestisStatements.GeneralRelativity.LovelockLorentzNormalSlice

/-!
# GR-15 · Lovelock's theorem at every Lorentzian jet in four dimensions

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6, stated there for semi-Riemannian metrics of any signature): in
four dimensions a symmetric, divergence-free, natural `(0,2)`-tensor depending on the metric
and its first two derivatives is `Λ g + α G`. Round 8 (`LovelockGeneralJetEinstein`,
GR-15.27–GR-15.28) proved this at every positive-definite jet; round 11
(`LovelockLorentzNormalSlice`, GR-15.34–GR-15.38) proved it on the flat Lorentzian slice
`(η, 0, Q)`, `η = diag(−1, 1, 1, 1)`. This module is the Lorentzian analogue of GR-15.28: at
every jet `(g, ∂g, ∂²g)` with `g` of signature `(1, 3)` and the metric-jet symmetries,
`A_ij = Λ g_ij + α G_ij`, `G` the Einstein tensor of the jet (round 8's `lovelockJetEinstein`).

**Setting.** A jet is *Lorentzian* (`LovelockLorentzJet`) when its metric part `g` is
non-degenerate and its symmetric part `½(g + gᵀ)` has signature `(1, n − 1)` in round 10's sense
(`LovelockLorentzSignature`: symmetric, `det ≠ 0`, exactly one negative eigenvalue). On metric
jets (`g` symmetric) this is just signature `(1, n − 1)`. Non-symmetric `g` are admitted for the
same reason as round 8's positive jets: round 11's divergence hypothesis runs along cubic metrics
`η + ½ q x x + ⅙ t x x x` with `q` not symmetric in `ab`, whose jets leave the symmetric matrices.

**Hypotheses on `A` (all explicit).**
* `hA`: each `A i j` is `C^∞` on the Lorentzian jets; `hSym`: `A i j = A j i` there.
* `hNatural`, `hDivCov`: round 11's cubic-change naturality at `η + ½ q x x` and covariant
  divergence-freeness along the cubic metrics through `η`.
* `hNatGL`: the `(0,2)` jet transformation law under every invertible linear change, at every
  Lorentzian jet (round 8's `hNatGL` with the domain changed).
* `hNatQuad`: naturality under the quadratic changes `x = y + ½ Γ(y, y)` in round 8's geometric
  form, at every metric jet of signature `(1, 3)`.

**Method.**
1. `lovelock_lorentzSignature_of_etaDist`: the signature `(1, n − 1)` holds on the Frobenius ball of radius `½` around `η`
   (for symmetric matrices). Proof: `η S` is within `½` of `δ`, so round 8's
   `lovelock_positive_of_dist` makes `S` positive on `{v | v_τ = 0}`; with the spectral theorem,
   two eigenvectors with eigenvalues `≤ 0` would combine to a vector with `v_τ = 0` on which
   `S` is `≤ 0`; and `S_ττ < 0` excludes positive semidefiniteness.
2. Cut-off (proof only). `cut(g) = η + χ(|g − η|²_F)(g − η)` with round 8's bump `χ`. It is
   **not** Lorentz-invariant and need not be: round 11's GR-15.38 asks for the Lorentz law only on
   the slice `(η, 0, Q)`, where `cut` is the identity. `A ∘ cut` is globally smooth (its values
   lie in the open ball where every jet is Lorentzian, by `lovelock_lorentzSignature_of_etaDist` and a determinant bound),
   symmetric, equal to `A` on the slice and on a neighbourhood of every cubic metric's jet at the
   origin, so it satisfies every hypothesis of GR-15.38.
3. GR-15.39 (quadratic changes at a Lorentzian base): at `(η, P, Q)` the change with
   `Γ^c_{ae} = −η^{cc} Γ_{c,ae}` removes `P`; round 9's `lovelockJetRiemann_quadJet` keeps the curvature, and the
   new second jet keeps the symmetries in `ab` and `ef`.
4. GR-15.40: Sylvester's normal form (GR-15.32) brings `g` to `η` by `L`; `hNatGL` moves `A`
   along; GR-15.39 and GR-15.38 give `Λ η + α G^η(R)`; GL-tensoriality of the jet Einstein tensor
   (`lovelockJetEinstein_linearJet`) and `L⁻¹` return to the original jet.

**Results.**
* `lovelock_lorentzSignature_of_etaDist` (any finite index type and time index).
* GR-15.39 `lovelock_lorentz_normalize_firstJet` (any finite index type and time index).
* GR-15.40 `lovelock_lorentz_four_dim_einstein_general` (four dimensions).

**Not covered.** General dimension (N–N Lemma 2.2 for `O(1, n − 1)`); naturality under all
diffeomorphisms (linear, quadratic and cubic changes only; `hNatGL` is jet-level); the converse of
Sylvester's law of inertia (not needed: the hypotheses are stated at the original jet). Curvature
sign convention as in round 6. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Contract definition -/

/-- Lorentzian jets: the metric part `g` is non-degenerate and its symmetric part `½(g + gᵀ)` has
signature `(1, n − 1)`. On metric jets (`g` symmetric) this is signature `(1, n − 1)`. -/
def LovelockLorentzJet (J : LovelockJet ι) : Prop :=
  (Matrix.of J.1).det ≠ 0 ∧ LovelockLorentzSignature (Matrix.of fun a b => (J.1 a b + J.1 b a) / 2)



/-- Squared Frobenius distance of `g` from `η` (time index `τ`). -/
noncomputable def lovelockEtaDist (τ : ι) (g : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, (g a b - lovelockEta τ a b) ^ 2

/-- The array `η g` (`η` diagonal): `(η g)_ab = η_aa g_ab`. -/
noncomputable def lovelockEtaMul (τ : ι) (g : ι → ι → ℝ) (a b : ι) : ℝ :=
  lovelockEta τ a a * g a b

/-- The metric cut off towards `η`: `η + χ(|g − η|²) (g − η)` (round 8's bump `χ`). -/
noncomputable def lovelockEtaCutMetric (τ : ι) (g : ι → ι → ℝ) (a b : ι) : ℝ :=
  lovelockEta τ a b + lovelockBump (lovelockEtaDist τ g) * (g a b - lovelockEta τ a b)

/-- The jet with its metric part cut off towards `η`. -/
noncomputable def lovelockEtaCut (τ : ι) (J : LovelockJet ι) : LovelockJet ι :=
  (lovelockEtaCutMetric τ J.1, J.2.1, J.2.2)

/-- A symmetric matrix within Frobenius distance `½` of `η = diag(…, −1 at τ, …)` has
signature `(1, n − 1)`: it is non-degenerate with exactly one negative eigenvalue. -/
theorem lovelock_lorentzSignature_of_etaDist (τ : ι) (S : Matrix ι ι ℝ) (hS : S.IsHermitian)
    (h : ∑ a, ∑ b, (S a b - lovelockEta τ a b) ^ 2 < 1 / 4) : LovelockLorentzSignature S := by
  sorry

/-- GR-15.39 (normal coordinates to first order at a Lorentzian base): at a jet `(η, P, Q)` with
the metric-jet symmetries, the quadratic change `Γ^c_{ae} = −η^{cc} Γ_{c,ae}` removes `P`: the
tensor takes the value it has at a jet `(η, 0, Q')`, where `Q'` has the symmetries of a second
jet and `R(η, P, Q) = R(Q')`. -/
theorem lovelock_lorentz_normalize_firstJet (A : ι → ι → LovelockJet ι → ℝ)
    (hNatQuad : ∀ (J : LovelockJet ι) (Γ : ι → ι → ι → ℝ), LovelockLorentzSignature (Matrix.of J.1) →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → (∀ c e f, Γ c e f = Γ c f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockQuadMetric J)))
    (τ : ι) (J : LovelockJet ι) (h1 : J.1 = lovelockEta τ)
    (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (hQab : ∀ a b e f, J.2.2 a b e f = J.2.2 b a e f)
    (hQef : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) :
    ∃ Q : ι → ι → ι → ι → ℝ, (∀ a b e f, Q a b e f = Q b a e f) ∧
      (∀ a b e f, Q a b e f = Q a b f e) ∧ lovelockJetRiemann J = lovelockRiemannJet Q ∧
      ∀ i j, A i j J = A i j ((lovelockEta τ, 0, Q) : LovelockJet ι) := by
  sorry

/-- GR-15.40: Lovelock's theorem in four dimensions at every Lorentzian jet. A tensor of the
second jet that is smooth and symmetric on the Lorentzian jets, natural under cubic changes at
`η` (round 11), under invertible linear changes at the Lorentzian jets and under quadratic changes
at the metric jets of signature `(1, 3)`, and covariantly divergence-free along the cubic metrics
through `η`, satisfies `A_ij(g, ∂g, ∂²g) = Λ g_ij + α G_ij(g, ∂g, ∂²g)` at every metric jet with
`g` of signature `(1, 3)`, `G` the Einstein tensor of the jet. -/
theorem lovelock_lorentz_four_dim_einstein_general
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) {J | LovelockLorentzJet J})
    (hSym : ∀ i j J, LovelockLorentzJet J → A i j J = A j i J)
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
    (hNatGL : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, IsUnit L.det → ∀ J : LovelockJet (Fin 4),
      LovelockLorentzJet J → ∀ i j,
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J)
    (hNatQuad : ∀ (J : LovelockJet (Fin 4)) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ),
      LovelockLorentzSignature (Matrix.of J.1) →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → (∀ c e f, Γ c e f = Γ c f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockQuadMetric J))) :
    ∃ Λ α : ℝ, ∀ J : LovelockJet (Fin 4), LovelockLorentzSignature (Matrix.of J.1) →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
      A i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j := by
  sorry

end Coelestis.GeneralRelativity
