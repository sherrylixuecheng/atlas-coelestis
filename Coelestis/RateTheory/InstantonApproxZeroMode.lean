import Coelestis.RateTheory.InstantonPrimedLimit
import Coelestis.RateTheory.InstantonSampledZeroMode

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
  set lam : ℝ := hA.eigenvalues i₀ with hlam
  set P : ℝ → ℝ := fun ε => ∏ i ∈ Finset.univ.erase i₀, (hA.eigenvalues i + ε) with hP
  have hDet : ∀ ε : ℝ, (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (lam + ε) * P ε := by
    intro ε
    rw [det_add_smul_one A hA ε,
      ← Finset.mul_prod_erase Finset.univ (fun i => hA.eigenvalues i + ε) (Finset.mem_univ i₀)]
  have hP0 : P 0 = primedDet hA i₀ := by simp [hP, primedDet]
  have hA0 : A.det = lam * P 0 := by
    rw [det_eq_eigenvalue_mul_primedDet A hA i₀, hP0]
  by_cases hl : lam = 0
  · -- exact zero mode: a limit argument
    have hCont : Continuous P := by rw [hP]; fun_prop
    have hLim : Tendsto (fun ε => |c * P ε - D| - C * |ε|) (𝓝[≠] 0) (𝓝 (|c * P 0 - D| - C * |0|)) :=
      ((((hCont.tendsto 0).const_mul c).sub_const D).abs.sub
        ((continuous_abs.tendsto 0).const_mul C)).mono_left nhdsWithin_le_nhds
    have hEv : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |c * P ε - D| - C * |ε| ≤ 0 := by
      have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| ≤ 1 := by
        apply nhdsWithin_le_nhds
        have := (continuous_abs.tendsto (0 : ℝ)).eventually
          (ge_mem_nhds (show |(0 : ℝ)| < 1 by simp))
        exact this
      filter_upwards [h1, self_mem_nhdsWithin] with ε hε hne
      have hne' : ε ≠ 0 := hne
      have h := hUnif ε hε
      rw [hDet, hA0, hl, zero_add, zero_mul, mul_zero, sub_zero] at h
      have hEq : c * (ε * P ε) - ε * D = ε * (c * P ε - D) := by ring
      rw [hEq, abs_mul, sq, ← abs_mul_abs_self ε] at h
      have hpos : 0 < |ε| := abs_pos.2 hne'
      have : |c * P ε - D| ≤ C * |ε| := by nlinarith
      linarith
    have := le_of_tendsto hLim hEv
    rw [hl, abs_zero, mul_zero] at *
    rw [← hP0]
    linarith
  · have hpos : 0 < |lam| := abs_pos.2 hl
    have h := hUnif (-lam) (by rw [abs_neg]; exact hSmall)
    rw [hDet, hA0, add_neg_cancel, zero_mul, mul_zero, zero_sub] at h
    have hEq : -(c * (lam * P 0)) - -lam * D = -(lam * (c * P 0 - D)) := by ring
    rw [hEq, abs_neg, abs_mul, neg_sq, sq, ← abs_mul_abs_self lam] at h
    rw [← hP0]
    have : |lam| * |c * P 0 - D| ≤ |lam| * (C * |lam|) := by linarith
    exact le_of_mul_le_mul_left this hpos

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
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hW.continuousOn
  obtain ⟨C, hC0, hC⟩ := discrete_trace_sq_bound m L W (max Cw 0) hm hL (le_max_right _ _)
    (fun t ht => by rw [← Real.norm_eq_abs]; exact (hCw t ht).trans (le_max_left _ _))
  refine ⟨C, hC0, fun k A hA hDet i hi => ?_⟩
  refine primedDet_near_zero_bound A hA _ _ C i (fun ε hε => ?_) hi
  have h := hC k ε hε
  have hA0 : A.det = (periodicJacobiMatrix (k + 3) m (L / (k + 3)) (fun t => W t + 0)).det := by
    have := hDet 0
    rwa [zero_smul, add_zero] at this
  rw [hDet ε, hA0]
  exact h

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
  obtain ⟨C, _, hC⟩ := discrete_primedDet_near_zero m L W hm hL hW
  have hD := discreteTraceDeriv_tendsto m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0
    hv'0
  have hSmall1 : ∀ᶠ k in atTop,
      |(periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues (i k)| ≤ 1 := by
    have := (hSmall.abs).eventually (ge_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    exact this
  have hDiff : Tendsto (fun k : ℕ => ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
      primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) (i k) -
        discreteTraceDeriv m L W k) atTop (𝓝 0) := by
    have hB : Tendsto (fun k : ℕ =>
        C * |(periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues (i k)|) atTop
        (𝓝 0) := by
      simpa using (hSmall.abs).const_mul C
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [hSmall1] with k hk
    rw [Real.norm_eq_abs]
    refine hC k _ _ (fun ε => ?_) (i k) hk
    rw [periodicJacobi_add_const]
  simpa using hDiff.add hD

/-- Cyclic shift of the transfer product. -/
theorem transferProd_shift (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    transferProd Δ m (fun t => W (t - Δ)) (j + 1) =
      transferProd Δ m W j * transferMatrix Δ m W 0 := by
  induction j with
  | zero => simp [transferProd, transferMatrix]
  | succ j ih =>
    have hT : transferMatrix Δ m (fun t => W (t - Δ)) (j + 1 + 1) =
        transferMatrix Δ m W (j + 1) := by
      simp only [transferMatrix]
      rw [show ((j + 1 + 1 : ℕ) : ℝ) * Δ - Δ = ((j + 1 : ℕ) : ℝ) * Δ by push_cast; ring]
    rw [transferProd, ih, hT, transferProd, mul_assoc]

/-- **Cyclic shift of the potential.** For `W(nΔτ) = W(0)` the matrices sampling `W(τ − Δτ)` and
`W(τ)` have the same determinant. -/
theorem det_shift (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ)
    (hPer : W (((k : ℝ) + 3) * Δ) = W 0) :
    (periodicJacobiMatrix (k + 3) m Δ (fun t => W (t - Δ))).det =
      (periodicJacobiMatrix (k + 3) m Δ W).det := by
  have h1 := periodic_gelfand_yaglom_discrete m Δ (fun t => W (t - Δ)) hm hΔ k
  have h2 := periodic_gelfand_yaglom_discrete m Δ W hm hΔ k
  have hT : transferMatrix Δ m W (k + 2 + 1) = transferMatrix Δ m W 0 := by
    simp only [transferMatrix]
    rw [show ((k + 2 + 1 : ℕ) : ℝ) * Δ = ((k : ℝ) + 3) * Δ by push_cast; ring, hPer]
    simp
  have hTr : (transferProd Δ m (fun t => W (t - Δ)) (k + 3)).trace =
      (transferProd Δ m W (k + 3)).trace := by
    have hR : transferProd Δ m W (k + 2 + 1) =
        transferMatrix Δ m W (k + 2 + 1) * transferProd Δ m W (k + 2) := rfl
    rw [show k + 3 = k + 2 + 1 from rfl, transferProd_shift, hR, hT, Matrix.trace_mul_comm]
  rw [hTr] at h1
  have hc : (Δ ^ 2 / m) ^ (k + 3) ≠ 0 := pow_ne_zero _ (div_ne_zero (pow_ne_zero 2 hΔ) hm)
  exact mul_left_cancel₀ hc (h1.trans h2.symm)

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
  have hqC : Continuous q := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hWC : Continuous fun t => V2 (q t) := hV2.comp hqC
  obtain ⟨C, hC0, hC⟩ := discrete_primedDet_near_zero m P (fun t => V2 (q t)) hm hP hWC
  have hD := discreteTraceDeriv_tendsto m P (fun t => V2 (q t)) hm hP hWC uF u'F vF v'F hu hu'
    hu0 hu'0 hv hv' hv0 hv'0
  set ε₁ : ℝ := min 1 (min ε (ε / (2 * (C + 1)))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (lt_min hε (by positivity))
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁ε : ε₁ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hCε : C * ε₁ ≤ ε / 2 := by
    have h1 : ε₁ ≤ ε / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hDev := (Metric.tendsto_atTop.1 hD) (ε / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := hDev
  filter_upwards [sampled_bounce_small_eigenvalue m P q q' V1 V2 hm hP hq hq' hV1 hV2 hPer hMove
    ε₁ hε₁0, eventually_ge_atTop N0] with N hN hN0'
  obtain ⟨i, hi, hdet⟩ := hN
  refine ⟨i, hi.trans hε₁ε, hdet, ?_⟩
  have hΔ0 : P / ((N : ℝ) + 3) ≠ 0 := (div_pos hP (by positivity)).ne'
  have hBound := hC N _ (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
    (fun τ => V2 (q (τ - P / (N + 3))))) (fun ε' => by
      rw [← periodicJacobi_add_const]
      exact det_shift m (P / (N + 3)) (fun t => V2 (q t) + ε') hm.ne' hΔ0 N (by
        show V2 (q (((N : ℝ) + 3) * (P / (N + 3)))) + ε' = V2 (q 0) + ε'
        rw [show ((N : ℝ) + 3) * (P / (N + 3)) = 0 + P by field_simp; ring, hPer 0]))
    i (hi.trans hε₁1)
  have hDN := hN0 N hN0'
  rw [Real.dist_eq] at hDN
  have h1 : C * |(periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
      (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i| ≤ C * ε₁ :=
    mul_le_mul_of_nonneg_left hi hC0
  calc _ = |(((P / (N + 3)) ^ 2 / m) ^ (N + 3) *
          primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
            (fun τ => V2 (q (τ - P / (N + 3))))) i -
          discreteTraceDeriv m P (fun t => V2 (q t)) N) +
        (discreteTraceDeriv m P (fun t => V2 (q t)) N -
          monodromyTraceDeriv m P (uF 0) (u'F 0) (vF 0) (v'F 0))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ ε := by linarith

end Coelestis.RateTheory
