import Coelestis.QuantumFieldTheory.GellMannLowIncomingPropagator

/-!
# QF-31 · Gell-Mann–Low theorem: an existing adiabatic limit is an eigenvector

Theory (Gell-Mann and Low 1951; exact-identity route of Molinari 2007). Units with ħ = 1.
Let `H₀` and `V` be bounded operators on a complex Hilbert space `E` (finite-dimensional spaces
included), `H₀` self-adjoint, and `H₀ Φ₀ = E₀ Φ₀`. Switch the interaction on as
`g exp (-ε |t|) V` with `ε > 0`, and let `S_{ε,g} = U_{ε,g}(0, -∞)` be the incoming
propagator of QF-91. The overlap-normalized state is
`ψ_ε(g) = S_{ε,g} Φ₀ / ⟨Φ₀, S_{ε,g} Φ₀⟩`. The theorem says: if `ψ_ε(g)` has a limit `ψ(g)` as
`ε → 0`, then `ψ(g)` is an eigenvector of `H₀ + g V`.

Version (reading of "has a limit"): the limit exists uniformly in the coupling on a one-sided
interval `[g₀, g₀ + δ]`, `δ > 0`, and the overlap is nonzero there for all small `ε`. The
conclusion is drawn at `g₀`; unit coupling is `g₀ = 1`. The coupling derivative is not assumed
to be controlled: its vanishing in the limit is derived. Convergence at the single coupling
`g₀` alone is not enough for this argument, and no rigorous proof from pointwise convergence is
known to us; see the catalogue note.

Proof sketch.
* The exact identity of QF-91, `i ε g ∂_g (S_g Φ₀) = (H₀ + g V - E₀) S_g Φ₀`, and the quotient
  rule give `i ε ∂_g ψ_ε(g) = Q(g, ψ_ε(g))` with the residual
  `Q(g, x) = g⁻¹ ((H₀ + g V) x - ⟨Φ₀, (H₀ + g V) x⟩ x)` (the reference energy drops out).
* Uniform convergence makes `ψ` continuous on the interval, so `Q(g, ψ_ε(g))` stays within `θ`
  of `q = Q(g₀, ψ(g₀))` on a short interval `[g₀, g₀ + η]` for all small `ε`.
* The mean value inequality applied to `ψ_ε(g) - (g - g₀)(i ε)⁻¹ q` gives
  `η ‖q‖ ≤ ε ‖ψ_ε(g₀ + η) - ψ_ε(g₀)‖ + η θ`. The first term tends to zero with `ε`, so
  `‖q‖ ≤ θ` for every `θ > 0`, hence `q = 0`: `ψ(g₀)` is an eigenvector with eigenvalue
  `⟨Φ₀, (H₀ + g₀ V) ψ(g₀)⟩`.

Not covered: existence of the limit (it needs a gap condition; see the adiabatic results
QF-124, QF-125 and ES-08), identification of the limit with the ground state, unbounded
Hamiltonians and field-theoretic versions.

Catalogue: QF-31.1, using QF-91.3. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Quotient rule for the overlap-normalized state: from the exact switching identity at
coupling `g`, `i ε ∂_g ψ = g⁻¹ ((H₀ + g V) ψ - ⟨Φ₀, (H₀ + g V) ψ⟩ ψ)`. -/
private lemma normalized_hasDerivAt (H₀ V : E →L[ℂ] E) (Φ₀ : E) (E₀ : ℂ) {ε g : ℝ}
    (Sg : ℝ → E) (d : E) (hd : HasDerivAt Sg d g)
    (hid : (Complex.I * ((ε * g : ℝ) : ℂ)) • d = H₀ (Sg g) + (g : ℂ) • V (Sg g) - E₀ • Sg g)
    (hov : ⟪Φ₀, Sg g⟫_ℂ ≠ 0) (hε : ε ≠ 0) (hg : g ≠ 0) :
    HasDerivAt (fun g' => (⟪Φ₀, Sg g'⟫_ℂ)⁻¹ • Sg g')
      ((Complex.I * (ε : ℂ))⁻¹ • ((g : ℂ)⁻¹ •
        ((H₀ + (g : ℂ) • V) ((⟪Φ₀, Sg g⟫_ℂ)⁻¹ • Sg g) -
          ⟪Φ₀, (H₀ + (g : ℂ) • V) ((⟪Φ₀, Sg g⟫_ℂ)⁻¹ • Sg g)⟫_ℂ •
            ((⟪Φ₀, Sg g⟫_ℂ)⁻¹ • Sg g)))) g := by
  have hovd : HasDerivAt (fun g' => ⟪Φ₀, Sg g'⟫_ℂ) ⟪Φ₀, d⟫_ℂ g := by
    have := ((innerSL ℂ Φ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt g hd
    simpa [Function.comp_def] using this
  have hsm := (hovd.inv hov).smul hd
  have hc : Complex.I * ((ε * g : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero hε hg))
  have hdw : d = (Complex.I * ((ε * g : ℝ) : ℂ))⁻¹ •
      (H₀ (Sg g) + (g : ℂ) • V (Sg g) - E₀ • Sg g) := by
    rw [← hid, smul_smul, inv_mul_cancel₀ hc, one_smul]
  convert hsm using 1
  rw [hdw]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_smul,
    inner_add_right, inner_sub_right, inner_smul_right, smul_add, smul_sub, Complex.ofReal_mul,
    Pi.inv_apply]
  set a := ⟪Φ₀, H₀ (Sg g)⟫_ℂ
  set b := ⟪Φ₀, V (Sg g)⟫_ℂ
  set o := ⟪Φ₀, Sg g⟫_ℂ
  match_scalars <;> field_simp <;> ring

/-- **Gell-Mann–Low theorem (bounded or finite-dimensional form).** Build the incoming states
`S_{ε,g} Φ₀` from the `exp (-ε |t|)`-switched dynamics. If the overlap-normalized states converge
as `ε → 0`, uniformly for couplings in `[g₀, g₀ + δ]`, with nonzero overlap there for all small
`ε`, then the limit at `g₀` is a nonzero eigenvector of `H₀ + g₀ V` normalized by
`⟨Φ₀, ψ(g₀)⟩ = 1`. No control of the coupling derivative is assumed. -/
theorem gellMannLow_eigenvector_of_uniform_limit [Nontrivial E] (H₀ V : E →L[ℂ] E)
    (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℂ) (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀)
    (U : ℝ → ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ ε, 0 < ε → ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U ε g t t₀))
    (S : ℝ → ℝ → E →L[ℂ] E)
    (hS : ∀ ε, 0 < ε → ∀ g, 0 < g → Tendsto (fun t₀ => U ε g 0 t₀) atBot (𝓝 (S ε g)))
    {g₀ δ : ℝ} (hg₀ : 0 < g₀) (hδ : 0 < δ) (ψ : ℝ → E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ Icc g₀ (g₀ + δ), ⟪Φ₀, S ε g Φ₀⟫_ℂ ≠ 0)
    (hLimit : TendstoUniformlyOn (fun ε g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) ψ
      (𝓝[>] (0 : ℝ)) (Icc g₀ (g₀ + δ))) :
    ⟪Φ₀, ψ g₀⟫_ℂ = 1 ∧ ψ g₀ ≠ 0 ∧
      (H₀ + (g₀ : ℂ) • V) (ψ g₀) = ⟪Φ₀, (H₀ + (g₀ : ℂ) • V) (ψ g₀)⟫_ℂ • ψ g₀ := by
  set I := Icc g₀ (g₀ + δ) with hIdef
  set nm : ℝ → ℝ → E := fun ε g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀ with hnm
  set Q : ℝ → E → E := fun g x =>
    (g : ℂ)⁻¹ • ((H₀ + (g : ℂ) • V) x - ⟪Φ₀, (H₀ + (g : ℂ) • V) x⟫_ℂ • x) with hQdef
  have hg₀I : g₀ ∈ I := ⟨le_rfl, by linarith⟩
  -- derivative of the normalized state
  have hDeriv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      ∀ g ∈ I, HasDerivAt (nm ε) ((Complex.I * (ε : ℂ))⁻¹ • Q g (nm ε g)) g := by
    filter_upwards [self_mem_nhdsWithin, hOverlap] with ε (hε : 0 < ε) hov
    refine ⟨hε, fun g hg => ?_⟩
    have hgpos : 0 < g := lt_of_lt_of_le hg₀ hg.1
    obtain ⟨S', hS'lim, hS'd⟩ :=
      gellMannLow_incoming_identity H₀ V hH₀ Φ₀ E₀ hΦ₀ hε (U ε) (hU ε hε)
    have hSS : ∀ g', 0 < g' → S' g' = S ε g' := fun g' hg' =>
      tendsto_nhds_unique (hS'lim g' hg') (hS ε hε g' hg')
    obtain ⟨d, hd, hid⟩ := hS'd g hgpos
    have hd' : HasDerivAt (fun g' => S ε g' Φ₀) d g := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgpos] with g' hg'
      rw [hSS g' hg']
    rw [hSS g hgpos] at hid
    exact normalized_hasDerivAt H₀ V Φ₀ E₀ (fun g' => S ε g' Φ₀) d hd' hid (hov g hg)
      hε.ne' hgpos.ne'
  -- reference normalization and the limit at `g₀`
  have hUnit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪Φ₀, nm ε g₀⟫_ℂ = 1 := by
    filter_upwards [hOverlap] with ε hov
    simp only [hnm, inner_smul_right]
    exact inv_mul_cancel₀ (hov g₀ hg₀I)
  have hpt : ∀ g ∈ I, Tendsto (fun ε => nm ε g) (𝓝[>] (0 : ℝ)) (𝓝 (ψ g)) :=
    fun g hg => hLimit.tendsto_at hg
  have hRef : ⟪Φ₀, ψ g₀⟫_ℂ = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (hpt g₀ hg₀I))
      (tendsto_const_nhds.congr' (hUnit.mono fun _ h => h.symm))
  have hne : ψ g₀ ≠ 0 := fun h => by simp [h] at hRef
  -- continuity of the limit on the interval
  have hψc : ContinuousOn ψ I :=
    hLimit.continuousOn (hDeriv.mono fun _ h g hg =>
      (h.2 g hg).continuousAt.continuousWithinAt).frequently
  -- joint continuity of the residual at `(g₀, ψ g₀)`
  have hQc : ContinuousAt (fun p : ℝ × E => Q p.1 p.2) (g₀, ψ g₀) := by
    have h1 : Continuous (fun p : ℝ × E =>
        (H₀ + (p.1 : ℂ) • V) p.2 - ⟪Φ₀, (H₀ + (p.1 : ℂ) • V) p.2⟫_ℂ • p.2) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      fun_prop
    have h0 : ((g₀, ψ g₀).1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg₀.ne'
    exact ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.inv₀ h0).smul
      h1.continuousAt
  set q := Q g₀ (ψ g₀) with hq
  have hqzero : q = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun θ hθ => ?_)
    rw [zero_add]
    obtain ⟨r, hr, hQr⟩ := Metric.continuousAt_iff.mp hQc θ hθ
    obtain ⟨η₁, hη₁, hψr⟩ := Metric.continuousWithinAt_iff.mp (hψc g₀ hg₀I) (r / 2)
      (by positivity)
    set η := min δ (min (η₁ / 2) (r / 2)) with hηdef
    have hη : 0 < η := lt_min hδ (lt_min (by positivity) (by positivity))
    have hηδ : η ≤ δ := min_le_left _ _
    have hηη₁ : η < η₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
      (by linarith)
    have hηr : η < r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (by linarith)
    set g₁ := g₀ + η
    have hsub : Icc g₀ g₁ ⊆ I := Icc_subset_Icc le_rfl (by simp only [g₁]; linarith)
    have hg₁I : g₁ ∈ I := hsub ⟨by simp only [g₁]; linarith, le_rfl⟩
    -- the residual along the normalized states stays near `q` on `[g₀, g₁]`
    have hClose : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
        (∀ g ∈ I, HasDerivAt (nm ε) ((Complex.I * (ε : ℂ))⁻¹ • Q g (nm ε g)) g) ∧
        ∀ g ∈ Icc g₀ g₁, ‖Q g (nm ε g) - q‖ ≤ θ := by
      filter_upwards [hDeriv, Metric.tendstoUniformlyOn_iff.mp hLimit (r / 2) (by positivity)]
        with ε hε hunif
      refine ⟨hε.1, hε.2, fun g hg => ?_⟩
      have hgI := hsub hg
      have hdg : dist g g₀ < η₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hg.1])]
        linarith [hg.2]
      have hdg' : dist g g₀ < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hg.1])]
        linarith [hg.2]
      have h1 := hψr hgI hdg
      have h2 := hunif g hgI
      have hx : dist (nm ε g) (ψ g₀) < r := by
        calc dist (nm ε g) (ψ g₀) ≤ dist (nm ε g) (ψ g) + dist (ψ g) (ψ g₀) :=
              dist_triangle _ _ _
          _ < r / 2 + r / 2 := by rw [dist_comm] at h2; exact add_lt_add h2 h1
          _ = r := by ring
      have hp : dist (g, nm ε g) (g₀, ψ g₀) < r := by
        rw [Prod.dist_eq]
        exact max_lt hdg' hx
      have := hQr hp
      rw [dist_eq_norm] at this
      exact this.le
    -- mean value inequality for each good `ε`
    have hMV : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        η * ‖q‖ ≤ ε * ‖nm ε g₁ - nm ε g₀‖ + θ * η := by
      filter_upwards [hClose] with ε ⟨hε, hD, hB⟩
      set w : E := (Complex.I * (ε : ℂ))⁻¹ • q with hw
      have hnI : ‖(Complex.I * (ε : ℂ))⁻¹‖ = ε⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε]
      set F : ℝ → E := fun g => nm ε g - (g - g₀) • w
      have hF : ∀ g ∈ Icc g₀ g₁, HasDerivWithinAt F
          ((Complex.I * (ε : ℂ))⁻¹ • Q g (nm ε g) - (1 : ℝ) • w) (Icc g₀ g₁) g := fun g hg =>
        ((hD g (hsub hg)).sub (((hasDerivAt_id g).sub_const g₀).smul_const w)).hasDerivWithinAt
      have hFb : ∀ g ∈ Ico g₀ g₁,
          ‖(Complex.I * (ε : ℂ))⁻¹ • Q g (nm ε g) - (1 : ℝ) • w‖ ≤ ε⁻¹ * θ := by
        intro g hg
        rw [one_smul, hw, ← smul_sub, norm_smul, hnI]
        exact mul_le_mul_of_nonneg_left (hB g (Ico_subset_Icc_self hg)) (by positivity)
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hF hFb g₁
        ⟨by simp only [g₁]; linarith, le_rfl⟩
      have hFdiff : F g₁ - F g₀ = (nm ε g₁ - nm ε g₀) - η • w := by
        simp only [F, g₁, sub_self, zero_smul, sub_zero, add_sub_cancel_left]
        abel
      rw [hFdiff, show g₁ - g₀ = η by simp only [g₁]; ring] at hmv
      have hnw : ‖η • w‖ = η * (ε⁻¹ * ‖q‖) := by
        rw [norm_smul, hw, norm_smul, hnI, Real.norm_eq_abs, abs_of_pos hη]
      have htri : ‖η • w‖ ≤ ‖nm ε g₁ - nm ε g₀‖ + ε⁻¹ * θ * η := by
        calc ‖η • w‖ = ‖(nm ε g₁ - nm ε g₀) - ((nm ε g₁ - nm ε g₀) - η • w)‖ := by
              rw [sub_sub_cancel]
          _ ≤ ‖nm ε g₁ - nm ε g₀‖ + ‖(nm ε g₁ - nm ε g₀) - η • w‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      rw [hnw] at htri
      have hε0 : 0 < ε := hε
      have key := mul_le_mul_of_nonneg_left htri hε0.le
      have e1 : ε * (η * (ε⁻¹ * ‖q‖)) = η * ‖q‖ := by field_simp
      have e2 : ε * (‖nm ε g₁ - nm ε g₀‖ + ε⁻¹ * θ * η) =
          ε * ‖nm ε g₁ - nm ε g₀‖ + θ * η := by field_simp
      rw [e1, e2] at key
      exact key
    -- let `ε → 0`
    have hlim : Tendsto (fun ε : ℝ => ε * ‖nm ε g₁ - nm ε g₀‖ + θ * η) (𝓝[>] (0 : ℝ))
        (𝓝 (0 * ‖ψ g₁ - ψ g₀‖ + θ * η)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((hpt g₁ hg₁I).sub (hpt g₀ hg₀I)).norm).add tendsto_const_nhds
    rw [zero_mul, zero_add] at hlim
    have hfin := ge_of_tendsto hlim hMV
    nlinarith
  refine ⟨hRef, hne, ?_⟩
  have hg0 : (g₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg₀.ne'
  have h := hqzero
  simp only [hq, hQdef, smul_eq_zero, inv_eq_zero, hg0, false_or] at h
  exact sub_eq_zero.mp h

end Coelestis.QuantumFieldTheory
