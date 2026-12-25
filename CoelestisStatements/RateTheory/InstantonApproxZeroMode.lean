import CoelestisStatements.RateTheory.InstantonPrimedLimit
import CoelestisStatements.RateTheory.InstantonSampledZeroMode

/-!
# The continuum primed determinant from an approximate zero mode (RT-13)

Theory. `primedDet_tendsto_continuum` assumes an exact zero eigenvalue of every discrete
fluctuation matrix. The sampled bounce has only a near-zero eigenvalue `λ_n → 0`. This module
removes the exact-zero assumption: if `λ` is an eigenvalue of `C_n`, the normalised primed
determinant `(Δτ²/m)ⁿ det'_λ C_n` (equal to `(Δτ²/m)ⁿ det C_n / λ` when `λ ≠ 0`) differs from the
discrete derivative `D_n = ∂_ε (Δτ²/m)ⁿ det(C_n + ε)|₀` by at most `C |λ|`, with `C` independent of
`n`. Hence it converges to the continuum `∂_ε tr M_ε(L)|₀` whenever `λ_n → 0`, and the sampled
bounce feeds the continuum primed determinant directly.

Setting and assumptions: `m > 0`, `L > 0`, `W` continuous; for the sampled bounce, the
hypotheses of `sampled_bounce_small_eigenvalue` and solution families for `W = V₂ ∘ q`.

Proof sketch.
* `primedDet_near_zero_bound` (algebra): with `F(ε) = c det(A + ε)` and a second-order bound
  `|F(ε) − F(0) − ε D| ≤ C ε²`, evaluating at `ε = −λ` (where `F` vanishes) gives
  `|c det'_λ A − D| ≤ C |λ|`; for `λ = 0` a limit `ε → 0` gives equality.
* `discrete_trace_sq_bound` supplies the uniform second-order bound.
* `det_shift`: the bounce matrix samples `W(τ − Δτ)`; a cyclic shift of the transfer product
  (trace invariance) shows that its `det(· + ε)` equals that of `W` when `W(nΔτ) = W(0)`.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- **Near-zero-mode bound (algebra).** -/
theorem primedDet_near_zero_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (c D C : ℝ) (i₀ : Fin n)
    (hUnif : ∀ ε : ℝ, |ε| ≤ 1 →
      |c * (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det - c * A.det - ε * D| ≤ C * ε ^ 2)
    (hSmall : |hA.eigenvalues i₀| ≤ 1) :
    |c * primedDet hA i₀ - D| ≤ C * |hA.eigenvalues i₀| := by
  sorry

/-- **Uniform near-zero-mode bound for the discrete fluctuation matrices.** For any symmetric
matrix `A` with `det(A + ε) = det C_n(W + ε)` (in particular `C_n(W)` itself) and any eigenvalue
`λ` of `A` with `|λ| ≤ 1`, `|(Δτ²/m)ⁿ det'_λ A − D_n| ≤ C |λ|` with `C` independent of `n`. -/
theorem discrete_primedDet_near_zero (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hA : A.IsHermitian),
      (∀ ε : ℝ, (A + ε • (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)).det =
        (periodicJacobiMatrix (k + 3) m (L / (k + 3)) (fun t => W t + ε)).det) →
      ∀ i : Fin (k + 3), |hA.eigenvalues i| ≤ 1 →
        |((L / (k + 3)) ^ 2 / m) ^ (k + 3) * primedDet hA i - discreteTraceDeriv m L W k| ≤
          C * |hA.eigenvalues i| := by
  sorry

/-- **Continuum primed determinant from approximate zero modes.** If the chosen eigenvalues
`λ_n` of the discrete matrices tend to `0`, the normalised primed determinants converge to
`∂_ε tr M_ε(L)|₀`; the error is at most `C |λ_n| + |D_n − ∂_ε tr M_ε(L)|₀|`. -/
theorem primedDet_tendsto_continuum_approx (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) (i : ∀ k : ℕ, Fin (k + 3))
    (hSmall : Tendsto (fun k : ℕ =>
      (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues (i k)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
        primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) (i k)) atTop
      (𝓝 (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0))) := by
  sorry

/-- Cyclic shift of the transfer product. -/
theorem transferProd_shift (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    transferProd Δ m (fun t => W (t - Δ)) (j + 1) =
      transferProd Δ m W j * transferMatrix Δ m W 0 := by
  sorry

/-- **Cyclic shift of the potential.** For `W(nΔτ) = W(0)` the matrices sampling `W(τ − Δτ)` and
`W(τ)` have the same determinant. -/
theorem det_shift (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ)
    (hPer : W (((k : ℝ) + 3) * Δ) = W 0) :
    (periodicJacobiMatrix (k + 3) m Δ (fun t => W (t - Δ))).det =
      (periodicJacobiMatrix (k + 3) m Δ W).det := by
  sorry

/-- **The sampled bounce feeds the continuum primed determinant.** For every `ε > 0`, once the
ring is fine enough, the sampled fluctuation matrix has an eigenvalue `λ` with `|λ| ≤ ε`,
`det = λ · det'`, and `(Δτ²/m)ⁿ det'` within `ε` of the continuum `∂_ε tr M_ε(P)|₀` for
`W = V₂ ∘ q`. -/
theorem sampled_bounce_primedDet_continuum (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((V2 (q t) + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((V2 (q t) + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i| ≤ ε ∧
      (sampledFluctuation N m P q V2).det =
        (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))) i ∧
      |((P / (N + 3)) ^ 2 / m) ^ (N + 3) *
          primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
            (fun τ => V2 (q (τ - P / (N + 3))))) i -
        monodromyTraceDeriv m P (uF 0) (u'F 0) (vF 0) (v'F 0)| ≤ ε := by
  sorry

end Coelestis.RateTheory
