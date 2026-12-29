import Coelestis.GeneralRelativity.LovelockLorentzNormalSlice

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

/-! ### Proof-only definitions -/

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

/-! ### Entries of `η` -/

omit [Fintype ι] in
theorem lovelockEta_apply (τ a b : ι) :
    lovelockEta τ a b = if a = b then (if a = τ then -1 else 1) else 0 := by
  simp only [lovelockEta, Matrix.diagonal_apply]

omit [Fintype ι] in
theorem lovelockEta_diag_mul_self (τ a : ι) : lovelockEta τ a a * lovelockEta τ a a = 1 := by
  by_cases ha : a = τ <;> simp [lovelockEta_apply, ha]

theorem lovelockEta_sum_mul_left (τ : ι) (f : ι → ℝ) (b : ι) :
    ∑ c, f c * lovelockEta τ c b = f b * lovelockEta τ b b := by
  rw [Finset.sum_eq_single b]
  · intro c _ hcb
    simp [lovelockEta_apply, hcb]
  · simp

theorem lovelockEta_sum_mul_right (τ : ι) (f : ι → ℝ) (a : ι) :
    ∑ d, f d * lovelockEta τ a d = f a * lovelockEta τ a a := by
  rw [Finset.sum_eq_single a]
  · intro d _ hda
    simp [lovelockEta_apply, Ne.symm hda]
  · simp

/-- Lorentz transformations are invertible. -/
theorem lovelock_isUnit_det_of_lorentz (τ : ι) (L : Matrix ι ι ℝ)
    (hL : Lᵀ * lovelockEta τ * L = lovelockEta τ) : IsUnit L.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  apply lovelockEta_det_ne_zero τ
  rw [← hL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
  ring

/-! ### Distance from `η` -/

theorem lovelockEtaDist_nonneg (τ : ι) (g : ι → ι → ℝ) : 0 ≤ lovelockEtaDist τ g := by
  unfold lovelockEtaDist
  positivity

theorem lovelock_sq_le_etaDist (τ : ι) (g : ι → ι → ℝ) (a b : ι) :
    (g a b - lovelockEta τ a b) ^ 2 ≤ lovelockEtaDist τ g := by
  unfold lovelockEtaDist
  calc (g a b - lovelockEta τ a b) ^ 2 ≤ ∑ b', (g a b' - lovelockEta τ a b') ^ 2 :=
        Finset.single_le_sum (f := fun b' => (g a b' - lovelockEta τ a b') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', (g a' b' - lovelockEta τ a' b') ^ 2 :=
        Finset.single_le_sum (f := fun a' => ∑ b', (g a' b' - lovelockEta τ a' b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- `|η g − δ|_F = |g − η|_F`. -/
theorem lovelockDist_etaMul (τ : ι) (g : ι → ι → ℝ) :
    lovelockDist (lovelockEtaMul τ g) = lovelockEtaDist τ g := by
  unfold lovelockDist lovelockEtaDist lovelockEtaMul
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases eq_or_ne a τ with rfl | ha <;> rcases eq_or_ne a b with rfl | hab
  all_goals simp [lovelockEta_apply, *]
  ring

/-- On vectors with vanishing time component, `η g` and `g` have the same quadratic form. -/
theorem lovelockEtaMul_quad (τ : ι) (g : ι → ι → ℝ) (v : ι → ℝ) (hv : v τ = 0) :
    ∑ a, ∑ b, v a * lovelockEtaMul τ g a b * v b = ∑ a, ∑ b, v a * g a b * v b := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a = τ
  · rw [ha, hv]
    ring
  · simp [lovelockEtaMul, lovelockEta_apply, ha]

/-- The symmetric part is no farther from `η` than `g` itself. -/
theorem lovelockEtaDist_symPart (τ : ι) (g : ι → ι → ℝ) :
    lovelockEtaDist τ (fun a b => (g a b + g b a) / 2) ≤ lovelockEtaDist τ g := by
  unfold lovelockEtaDist
  have hpt : ∀ a b, ((g a b + g b a) / 2 - lovelockEta τ a b) ^ 2 ≤
      ((g a b - lovelockEta τ a b) ^ 2 + (g b a - lovelockEta τ b a) ^ 2) / 2 := by
    intro a b
    rw [lovelockEta_symm τ b a]
    nlinarith [sq_nonneg (g a b - g b a)]
  have hc : ∑ a, ∑ b, (g b a - lovelockEta τ b a) ^ 2 = ∑ a, ∑ b, (g a b - lovelockEta τ a b) ^ 2 :=
    Finset.sum_comm
  calc _ ≤ ∑ a, ∑ b, ((g a b - lovelockEta τ a b) ^ 2 + (g b a - lovelockEta τ b a) ^ 2) / 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = ∑ a, ∑ b, (g a b - lovelockEta τ a b) ^ 2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hc]
        ring

/-- Matrices close to `η` (in Frobenius distance) are invertible. -/
theorem lovelock_det_ne_zero_of_etaDist (τ : ι) (g : ι → ι → ℝ) (h : lovelockEtaDist τ g < 1 / 4) :
    (Matrix.of g).det ≠ 0 := by
  have hpos : LovelockPositiveJet ((lovelockEtaMul τ g, 0, 0) : LovelockJet ι) :=
    lovelock_positive_of_dist _ ((lovelockDist_etaMul τ g).trans_lt h)
  have hd := lovelock_det_ne_zero_of_positive _ hpos
  change (Matrix.of (lovelockEtaMul τ g)).det ≠ 0 at hd
  have hm : Matrix.of (lovelockEtaMul τ g) = lovelockEta τ * Matrix.of g := by
    ext a b
    simp [lovelockEtaMul, lovelockEta, Matrix.diagonal_mul]
  intro h0
  apply hd
  rw [hm, Matrix.det_mul, h0, mul_zero]

/-! ### The signature `(1, n − 1)` near `η` -/

/-- A symmetric matrix within Frobenius distance `½` of `η = diag(…, −1 at τ, …)` has
signature `(1, n − 1)`: it is non-degenerate with exactly one negative eigenvalue. -/
theorem lovelock_lorentzSignature_of_etaDist (τ : ι) (S : Matrix ι ι ℝ) (hS : S.IsHermitian)
    (h : ∑ a, ∑ b, (S a b - lovelockEta τ a b) ^ 2 < 1 / 4) : LovelockLorentzSignature S := by
  have h' : lovelockEtaDist τ S < 1 / 4 := h
  -- positivity on the spatial vectors
  have hpos : ∀ v : ι → ℝ, v ≠ 0 → v τ = 0 → 0 < ∑ a, ∑ b, v a * S a b * v b := by
    intro v hv hvτ
    have hp : LovelockPositiveJet ((lovelockEtaMul τ S, 0, 0) : LovelockJet ι) :=
      lovelock_positive_of_dist _ ((lovelockDist_etaMul τ S).trans_lt h')
    have h2 := hp v hv
    change 0 < ∑ a, ∑ b, v a * lovelockEtaMul τ S a b * v b at h2
    rwa [lovelockEtaMul_quad τ S v hvτ] at h2
  -- negativity on the time vector
  have hττ : S τ τ < 0 := by
    have h1 := lovelock_sq_le_etaDist τ S τ τ
    have h2 : lovelockEta τ τ τ = -1 := by simp [lovelockEta_apply]
    rw [h2] at h1
    nlinarith
  -- spectral data
  obtain ⟨u, hu⟩ : ∃ u : ι → ι → ℝ, ∀ i a, u i a = (hS.eigenvectorBasis i) a :=
    ⟨fun i a => (hS.eigenvectorBasis i) a, fun _ _ => rfl⟩
  have hmul : ∀ i a, ∑ b, S a b * u i b = hS.eigenvalues i * u i a := by
    intro i a
    have h1 := congrFun (hS.mulVec_eigenvectorBasis i) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    simpa only [hu] using h1
  have horth : ∀ i j, ∑ a, u i a * u j a = if i = j then 1 else 0 := by
    intro i j
    have hUU : star (hS.eigenvectorUnitary : Matrix ι ι ℝ) * (hS.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
      Unitary.coe_star_mul_self _
    have h1 := congrFun (congrFun hUU i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.one_apply] at h1
    simpa only [hu] using h1
  have hnorm : ∀ i, ∑ a, u i a * u i a = 1 := fun i => by simpa using horth i i
  have horth0 : ∀ i j, i ≠ j → ∑ a, u i a * u j a = 0 := fun i j hij => by simpa [hij] using horth i j
  have hQ1 : ∀ i, ∑ a, ∑ b, u i a * S a b * u i b = hS.eigenvalues i := by
    intro i
    have e : ∀ a, ∑ b, u i a * S a b * u i b = hS.eigenvalues i * (u i a * u i a) := by
      intro a
      have e2 : ∑ b, u i a * S a b * u i b = u i a * ∑ b, S a b * u i b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [e2, hmul i a]
      ring
    simp only [e, ← Finset.mul_sum, hnorm i, mul_one]
  have hQ2 : ∀ i j (x y : ℝ), i ≠ j → ∑ a, ∑ b, (x * u i a + y * u j a) * S a b *
      (x * u i b + y * u j b) = x ^ 2 * hS.eigenvalues i + y ^ 2 * hS.eigenvalues j := by
    intro i j x y hij
    have e : ∀ a, ∑ b, (x * u i a + y * u j a) * S a b * (x * u i b + y * u j b) =
        (x * u i a + y * u j a) * (x * hS.eigenvalues i * u i a + y * hS.eigenvalues j * u j a) := by
      intro a
      have e2 : ∑ b, (x * u i a + y * u j a) * S a b * (x * u i b + y * u j b) =
          (x * u i a + y * u j a) * (x * ∑ b, S a b * u i b + y * ∑ b, S a b * u j b) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [e2, hmul i a, hmul j a]
      ring
    have e3 : ∑ a, (x * u i a + y * u j a) * (x * hS.eigenvalues i * u i a +
        y * hS.eigenvalues j * u j a) =
        x ^ 2 * hS.eigenvalues i * ∑ a, u i a * u i a +
          x * y * (hS.eigenvalues i + hS.eigenvalues j) * ∑ a, u i a * u j a +
          y ^ 2 * hS.eigenvalues j * ∑ a, u j a * u j a := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [e]
    rw [e3, hnorm, hnorm, horth0 i j hij]
    ring
  -- at most one eigenvalue `≤ 0`
  have hA : ∀ i j, i ≠ j → hS.eigenvalues i ≤ 0 → hS.eigenvalues j ≤ 0 → False := by
    intro i j hij hi hj
    by_cases h0 : u i τ = 0
    · have hne : u i ≠ 0 := by
        intro hz
        have h1 := hnorm i
        simp [hz] at h1
      have h1 := hpos (u i) hne h0
      rw [hQ1 i] at h1
      linarith
    · have hwτ : u j τ * u i τ + -u i τ * u j τ = 0 := by ring
      have hwne : (fun a => u j τ * u i a + -u i τ * u j a) ≠ 0 := by
        intro hz
        have hsum : ∑ a, (u j τ * u i a + -u i τ * u j a) * u j a = -u i τ := by
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, horth0 i j hij,
            hnorm j]
          ring
        have hz' : ∀ a, u j τ * u i a + -u i τ * u j a = 0 := fun a => congrFun hz a
        simp only [hz', zero_mul, Finset.sum_const_zero] at hsum
        exact h0 (by linarith)
      have h1 := hpos _ hwne hwτ
      rw [hQ2 i j _ _ hij] at h1
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u j τ)) hi,
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-u i τ)) hj]
  -- at least one negative eigenvalue
  have hB : ∃ k, hS.eigenvalues k < 0 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hpsd : S.PosSemidef := hS.posSemidef_iff_eigenvalues_nonneg.mpr (Pi.le_def.mpr hcon)
    have h1 := hpsd.dotProduct_mulVec_nonneg (Pi.single τ 1)
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at h1
    linarith
  obtain ⟨k, hk⟩ := hB
  have hne : ∀ i, hS.eigenvalues i ≠ 0 := by
    intro i hi
    by_cases hik : i = k
    · rw [hik] at hi
      linarith
    · exact hA i k hik hi.le hk.le
  refine ⟨hS, ?_, ?_⟩
  · rw [hS.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using hne i
  · rw [Finset.card_eq_one]
    refine ⟨k, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hik
      exact hA i k hik hi.le hk.le
    · rintro rfl
      exact hk

/-! ### Lorentzian jets -/

/-- Jets whose metric is within Frobenius distance `½` of `η` are Lorentzian. -/
theorem lovelockLorentzJet_of_etaDist (τ : ι) (J : LovelockJet ι) (h : lovelockEtaDist τ J.1 < 1 / 4) :
    LovelockLorentzJet J := by
  refine ⟨lovelock_det_ne_zero_of_etaDist τ J.1 h, lovelock_lorentzSignature_of_etaDist τ _ ?_ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    ring
  · exact lt_of_le_of_lt (lovelockEtaDist_symPart τ J.1) h

theorem lovelock_symm_of_signature (g : ι → ι → ℝ) (h : LovelockLorentzSignature (Matrix.of g))
    (a b : ι) : g a b = g b a := by
  obtain ⟨hH, -, -⟩ := h
  simpa using hH.apply b a

/-- Metric jets of signature `(1, n − 1)` are Lorentzian jets. -/
theorem lovelockLorentzJet_of_signature (J : LovelockJet ι)
    (h : LovelockLorentzSignature (Matrix.of J.1)) : LovelockLorentzJet J := by
  have hm : (Matrix.of fun a b => (J.1 a b + J.1 b a) / 2) = Matrix.of J.1 := by
    ext a b
    simp only [Matrix.of_apply, lovelock_symm_of_signature J.1 h b a]
    ring
  refine ⟨h.2.1, ?_⟩
  rw [hm]
  exact h

/-! ### The cut-off towards `η` -/

theorem lovelockEtaCut_eq (τ : ι) (J : LovelockJet ι) (h : lovelockEtaDist τ J.1 ≤ 1 / 200) :
    lovelockEtaCut τ J = J := by
  have hb : lovelockBump (lovelockEtaDist τ J.1) = 1 := by
    apply lovelockBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (lovelockEtaDist_nonneg _ _)]
    exact h
  refine Prod.ext ?_ rfl
  funext a b
  simp only [lovelockEtaCut, lovelockEtaCutMetric, hb]
  ring

theorem lovelockEtaCut_base (τ : ι) (J : LovelockJet ι) (h : J.1 = lovelockEta τ) :
    lovelockEtaCut τ J = J := by
  refine lovelockEtaCut_eq τ J ?_
  rw [h]
  simp [lovelockEtaDist]

theorem lovelockEtaDist_cut_lt (τ : ι) (g : ι → ι → ℝ) :
    lovelockEtaDist τ (lovelockEtaCutMetric τ g) < 1 / 100 := by
  have hcalc : lovelockEtaDist τ (lovelockEtaCutMetric τ g) =
      lovelockBump (lovelockEtaDist τ g) ^ 2 * lovelockEtaDist τ g := by
    simp only [lovelockEtaDist, lovelockEtaCutMetric, add_sub_cancel_left, mul_pow, Finset.mul_sum]
  rw [hcalc]
  have h0 := lovelockBump.nonneg' (lovelockEtaDist τ g)
  have h1 : lovelockBump (lovelockEtaDist τ g) ≤ 1 := lovelockBump.le_one
  have hs := lovelockEtaDist_nonneg τ g
  by_cases hlt : lovelockEtaDist τ g < 1 / 100
  · have : lovelockBump (lovelockEtaDist τ g) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have hz : lovelockBump (lovelockEtaDist τ g) = 0 := by
      apply lovelockBump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
      show (1 / 100 : ℝ) ≤ _
      linarith
    rw [hz]
    norm_num

theorem lovelockEtaDist_contDiff (τ : ι) :
    ContDiff ℝ ∞ (fun J : LovelockJet ι => lovelockEtaDist τ J.1) := by
  unfold lovelockEtaDist
  fun_prop

theorem lovelockEtaCut_contDiff (τ : ι) :
    ContDiff ℝ ∞ (lovelockEtaCut τ : LovelockJet ι → LovelockJet ι) := by
  have hχ : ContDiff ℝ ∞ (fun J : LovelockJet ι => lovelockBump (lovelockEtaDist τ J.1)) :=
    lovelockBump.contDiff.comp (lovelockEtaDist_contDiff τ)
  have hg : ContDiff ℝ ∞ (fun J : LovelockJet ι => lovelockEtaCutMetric τ J.1) := by
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    simp only [lovelockEtaCutMetric]
    exact contDiff_const.add (hχ.mul (by fun_prop))
  exact hg.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)

theorem lovelock_isOpen_etaDist (τ : ι) :
    IsOpen {J : LovelockJet ι | lovelockEtaDist τ J.1 < 1 / 4} :=
  isOpen_lt (lovelockEtaDist_contDiff τ).continuous continuous_const

/-! ### Quadratic changes at a Lorentzian base -/

omit [DecidableEq ι] in
theorem lovelockQuadJet_second_symm_ef (Γ : ι → ι → ι → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e)
    (J : LovelockJet ι) (a b e f : ι) :
    (lovelockQuadJet Γ J).2.2 a b e f = (lovelockQuadJet Γ J).2.2 a b f e := by
  simp only [lovelockQuadJet]
  have h1 : ∑ c, ∑ d, (Γ c a e * Γ d b f + Γ c a f * Γ d b e) * J.1 c d =
      ∑ c, ∑ d, (Γ c a f * Γ d b e + Γ c a e * Γ d b f) * J.1 c d :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ c, (Γ c a e * J.2.1 c b f + Γ c a f * J.2.1 c b e) =
      ∑ c, (Γ c a f * J.2.1 c b e + Γ c a e * J.2.1 c b f) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ d, (Γ d b e * J.2.1 a d f + Γ d b f * J.2.1 a d e) =
      ∑ d, (Γ d b f * J.2.1 a d e + Γ d b e * J.2.1 a d f) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ k, J.2.1 a b k * Γ k e f = ∑ k, J.2.1 a b k * Γ k f e :=
    Finset.sum_congr rfl fun k _ => by rw [hΓ k e f]
  linear_combination h1 + h2 + h3 + h4

omit [DecidableEq ι] in
theorem lovelockQuadJet_second_symm_ab (Γ : ι → ι → ι → ℝ) (J : LovelockJet ι)
    (hg : ∀ a b, J.1 a b = J.1 b a) (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e)
    (hQ : ∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) (a b e f : ι) :
    (lovelockQuadJet Γ J).2.2 a b e f = (lovelockQuadJet Γ J).2.2 b a e f := by
  simp only [lovelockQuadJet]
  have h1 : ∑ c, ∑ d, (Γ c a e * Γ d b f + Γ c a f * Γ d b e) * J.1 c d =
      ∑ c, ∑ d, (Γ c b e * Γ d a f + Γ c b f * Γ d a e) * J.1 c d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [hg y x]
      ring
  have h2 : ∑ c, (Γ c a e * J.2.1 c b f + Γ c a f * J.2.1 c b e) =
      ∑ d, (Γ d a e * J.2.1 b d f + Γ d a f * J.2.1 b d e) :=
    Finset.sum_congr rfl fun c _ => by simp only [hP c b f, hP c b e]
  have h3 : ∑ d, (Γ d b e * J.2.1 a d f + Γ d b f * J.2.1 a d e) =
      ∑ c, (Γ c b e * J.2.1 c a f + Γ c b f * J.2.1 c a e) :=
    Finset.sum_congr rfl fun d _ => by simp only [hP a d f, hP a d e]
  have h4 : ∑ k, J.2.1 a b k * Γ k e f = ∑ k, J.2.1 b a k * Γ k e f :=
    Finset.sum_congr rfl fun k _ => by simp only [hP a b k]
  linear_combination h1 + h2 + h3 + h4 + 1 / 2 * (hQ a b e f + hQ a b f e)

/-- Naturality under quadratic changes at metric jets of signature `(1, n − 1)` makes the tensor
invariant under the jet action `lovelockQuadJet` (round 8's `lovelock_quadJet_invariant_of_natural` with the domain changed). -/
theorem lovelock_lorentz_quadJet_invariant (A : ι → ι → LovelockJet ι → ℝ)
    (hNatQuad : ∀ (J : LovelockJet ι) (Γ : ι → ι → ι → ℝ), LovelockLorentzSignature (Matrix.of J.1) →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → (∀ c e f, Γ c e f = Γ c f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockQuadMetric J)))
    (J : LovelockJet ι) (hsig : LovelockLorentzSignature (Matrix.of J.1))
    (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e) (hQab : ∀ a b e f, J.2.2 a b e f = J.2.2 b a e f)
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
  rw [← lovelockMetricJet_quadPullback Γ hΓ J, hNatQuad J Γ hsig hP hQab hQef hΓ i j, hJ]
  simp only [hjac, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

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
  set Γ : ι → ι → ι → ℝ := fun c a e => -(lovelockEta τ c c * lovelockJetChristoffel J c a e)
    with hΓdef
  have hΓ : ∀ c e f, Γ c e f = Γ c f e := by
    intro c e f
    simp only [hΓdef, lovelockJetChristoffel]
    rw [hP e f c]
    ring
  have hg : ∀ a b, J.1 a b = J.1 b a := fun a b => by rw [h1]; exact lovelockEta_symm τ a b
  have hdet : IsUnit (Matrix.of J.1).det := by
    rw [h1]
    exact isUnit_iff_ne_zero.mpr (lovelockEta_det_ne_zero τ)
  have hsig : LovelockLorentzSignature (Matrix.of J.1) := by
    rw [h1]
    exact lovelockEta_signature τ
  have hfirst : (lovelockQuadJet Γ J).2.1 = 0 := by
    funext a b e
    show J.2.1 a b e + ∑ c, Γ c a e * J.1 c b + ∑ d, Γ d b e * J.1 a d = 0
    rw [h1, lovelockEta_sum_mul_left, lovelockEta_sum_mul_right]
    simp only [hΓdef, lovelockJetChristoffel]
    have hb := lovelockEta_diag_mul_self τ b
    have ha := lovelockEta_diag_mul_self τ a
    linear_combination (-(1 / 2) * (J.2.1 b e a + J.2.1 b a e - J.2.1 a e b)) * hb +
      (-(1 / 2) * (J.2.1 a e b + J.2.1 a b e - J.2.1 b e a)) * ha + (1 / 2) * hP a b e
  set Q2 := (lovelockQuadJet Γ J).2.2 with hQ2
  have hjet : lovelockQuadJet Γ J = ((lovelockEta τ, 0, Q2) : LovelockJet ι) :=
    Prod.ext h1 (Prod.ext hfirst rfl)
  refine ⟨Q2, fun a b e f => lovelockQuadJet_second_symm_ab Γ J hg hP hQab a b e f,
    fun a b e f => lovelockQuadJet_second_symm_ef Γ hΓ J a b e f, ?_, fun i j => ?_⟩
  · rw [← lovelockJetRiemann_quadJet Γ hΓ J hg hdet hP hQef, hjet]
    funext a b c d
    simp [lovelockJetRiemann, lovelockJetChristoffel]
  · rw [← lovelock_lorentz_quadJet_invariant A hNatQuad J hsig hP hQab hQef Γ hΓ i j, hjet]

/-! ### The Einstein tensor of a jet at `η` -/

/-- At a jet with metric part `η` the Einstein tensor of the jet is the `η`-Einstein tensor of
its Riemann tensor. -/
theorem lovelockJetEinstein_minkowski (K : LovelockJet (Fin 4)) (h1 : K.1 = lovelockMinkowski)
    (i j : Fin 4) :
    lovelockJetEinstein K i j = lovelockMinkowskiEinstein (lovelockJetRiemann K) i j := by
  have hinv : (Matrix.of (lovelockMinkowski : Fin 4 → Fin 4 → ℝ))⁻¹ = lovelockMinkowski :=
    lovelockEta_inv 0
  simp only [lovelockJetEinstein, lovelockJetScalar, lovelockJetRicci, h1, hinv,
    lovelockMinkowskiEinstein, lovelockScalarWith, lovelockRicciWith]

/-! ### GR-15.40: Lovelock's theorem at every Lorentzian jet in four dimensions -/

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
  -- the cut-off tensor `B = A ∘ cut` satisfies the hypotheses of round 11's GR-15.38
  set B : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ := fun i j J => A i j (lovelockEtaCut 0 J)
    with hBdef
  have hlt : ∀ J : LovelockJet (Fin 4), lovelockEtaDist 0 (lovelockEtaCutMetric 0 J.1) < 1 / 4 :=
    fun J => lt_trans (lovelockEtaDist_cut_lt 0 J.1) (by norm_num)
  have hcutlor : ∀ J : LovelockJet (Fin 4), LovelockLorentzJet (lovelockEtaCut 0 J) := fun J =>
    lovelockLorentzJet_of_etaDist 0 _ (hlt J)
  have hB : ∀ i j, ContDiff ℝ ∞ (B i j) := by
    intro i j
    rw [contDiff_iff_contDiffAt]
    intro J
    have hmem : lovelockEtaCut 0 J ∈ {K : LovelockJet (Fin 4) | lovelockEtaDist 0 K.1 < 1 / 4} :=
      hlt J
    have hD : {K : LovelockJet (Fin 4) | LovelockLorentzJet K} ∈ nhds (lovelockEtaCut 0 J) :=
      Filter.mem_of_superset ((lovelock_isOpen_etaDist 0).mem_nhds hmem)
        fun K hK => lovelockLorentzJet_of_etaDist 0 K hK
    exact ((hA i j).contDiffAt hD).comp J (lovelockEtaCut_contDiff 0).contDiffAt
  have hBsym : ∀ i j, B i j = B j i := fun i j =>
    funext fun J => hSym i j (lovelockEtaCut 0 J) (hcutlor J)
  have hBnat : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      B i j (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
        (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          B k l (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)) := by
    intro q c h23 h34 i j
    have e1 : lovelockEtaCut 0 (lovelockMetricJet (lovelockPullback
        (lovelockBasePolyMetric lovelockMinkowski q 0) (lovelockCubicChange c))) =
        lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
          (lovelockCubicChange c)) := by
      apply lovelockEtaCut_base
      rw [lovelockMetricJet_cubicPullback_base lovelockMinkowski (lovelockEta_symm 0) q c h23 h34]
      funext a b
      simp [lovelockBasePolyJet, lovelockBasePolyMetric, lovelockCoordChangeJet, lovelockMinkowski]
    have e2 : lovelockEtaCut 0 (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)) =
        lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0) := by
      apply lovelockEtaCut_base
      rw [lovelockMetricJet_basePolyMetric]
      funext a b
      simp [lovelockBasePolyJet, lovelockBasePolyMetric, lovelockMinkowski]
    simp only [hBdef, e1, e2]
    exact hNatural q c h23 h34 i j
  have hBdiv : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockBasePolyMetric lovelockMinkowski q t)
        (fun y a b => B a b (lovelockBasePolyJet lovelockMinkowski q t y)) 0 i = 0 := by
    intro q t ht i
    have hcont : Continuous (fun y : Fin 4 → ℝ =>
        lovelockEtaDist 0 (lovelockBasePolyJet lovelockMinkowski q t y).1) := by
      simp only [lovelockEtaDist, lovelockBasePolyJet, lovelockBasePolyMetric]
      fun_prop
    have hzero : lovelockEtaDist 0 (lovelockBasePolyJet lovelockMinkowski q t 0).1 = 0 := by
      simp [lovelockEtaDist, lovelockBasePolyJet, lovelockBasePolyMetric, lovelockMinkowski]
    have hev : ∀ᶠ y in nhds (0 : Fin 4 → ℝ),
        lovelockEtaDist 0 (lovelockBasePolyJet lovelockMinkowski q t y).1 < 1 / 200 :=
      hcont.continuousAt.eventually_lt continuousAt_const (by rw [hzero]; norm_num)
    have heq : (fun y a b => B a b (lovelockBasePolyJet lovelockMinkowski q t y)) =ᶠ[nhds 0]
        (fun y a b => A a b (lovelockBasePolyJet lovelockMinkowski q t y)) :=
      hev.mono fun y hy => by
        funext a b
        simp only [hBdef, lovelockEtaCut_eq _ _ hy.le]
    rw [lovelockCovDiv_congr _ _ _ heq]
    exact hDivCov q t ht i
  have hc0 : ∀ Q' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      lovelockEtaCut 0 ((lovelockMinkowski, 0, Q') : LovelockJet (Fin 4)) = (lovelockMinkowski, 0, Q') :=
    fun Q' => lovelockEtaCut_base 0 _ rfl
  have hBlor : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4),
        B i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
          ∑ k, ∑ l, L k i * L l j * B k l (lovelockMinkowski, 0, Q) := by
    intro L hL Q i j
    have hLu : IsUnit L.det := lovelock_isUnit_det_of_lorentz 0 L hL
    have hflat := lovelock_lorentz_linearJet_flat L hL Q
    have hN := hNatGL L hLu ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4))
      (lovelockLorentzJet_of_signature ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4))
        (lovelockEta_signature 0)) i j
    rw [hflat] at hN
    simp only [hBdef, hflat, hc0]
    exact hN
  obtain ⟨Λ, α, h11B⟩ := lovelock_lorentz_four_dim_einstein B hB hBsym hBnat hBdiv hBlor
  have h11 : ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
      (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      A i j ((lovelockEta 0, 0, Q) : LovelockJet (Fin 4)) = Λ * lovelockMinkowski i j +
        α * lovelockMinkowskiEinstein (lovelockRiemannJet Q) i j := by
    intro Q hab hef i j
    have h2 := h11B Q hab hef i j
    simp only [hBdef, hc0] at h2
    exact h2
  -- general Lorentzian jets: Sylvester's normal form and quadratic changes
  refine ⟨Λ, α, fun J hsig hP hQab hQef i j => ?_⟩
  obtain ⟨L, hL, hLg⟩ := lovelock_lorentz_normal_form (Matrix.of J.1) hsig 0
  have h1 : (lovelockLinearJet L J).1 = lovelockEta 0 := by
    funext a b
    exact (lovelock_mul_eq_pull2 L (Matrix.of J.1) a b).symm.trans (by rw [hLg])
  obtain ⟨Q, hQab', hQef', hR, hAQ⟩ := lovelock_lorentz_normalize_firstJet A hNatQuad 0
    (lovelockLinearJet L J) h1 (fun a b e => lovelockPull3_symm L J.2.1 hP a b e)
    (fun a b e f => lovelockPull4_symm_ab L J.2.2 hQab a b e f)
    (fun a b e f => lovelockPull4_symm_ef L J.2.2 hQef a b e f)
  have hval : ∀ i j, A i j (lovelockLinearJet L J) =
      lovelockPull2 L (fun k l => Λ * J.1 k l + α * lovelockJetEinstein J k l) i j := by
    intro i j
    have hE : lovelockMinkowskiEinstein (lovelockRiemannJet Q) i j =
        lovelockPull2 L (lovelockJetEinstein J) i j := by
      rw [← hR, ← lovelockJetEinstein_minkowski _ h1 i j, lovelockJetEinstein_linearJet L hL J]
    have hη : lovelockMinkowski i j = lovelockPull2 L J.1 i j := (congrFun (congrFun h1 i) j).symm
    rw [hAQ i j, h11 Q hQab' hQef' i j, lovelockPull2_lin2, hE, hη]
  have hJlor := lovelockLorentzJet_of_signature J hsig
  have hX : lovelockPull2 L (fun k l => A k l J) =
      lovelockPull2 L (fun k l => Λ * J.1 k l + α * lovelockJetEinstein J k l) :=
    funext fun i => funext fun j => (hNatGL L hL J hJlor i j).symm.trans (hval i j)
  have hY := congrArg (lovelockPull2 L⁻¹) hX
  rw [lovelockPull2_comp, lovelockPull2_comp, Matrix.mul_nonsing_inv _ hL, lovelockPull2_id,
    lovelockPull2_id] at hY
  exact congrFun (congrFun hY i) j

end Coelestis.GeneralRelativity
