import Coelestis.QuantumFieldTheory.WeinbergWittenDoublePacketParent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# QF-22 · Time independence of an integrated Ward commutator

A regular state-valued local continuity equation gives a balance on
finite Cartesian cubes. Uniform inverse-cubic decay of the normal flux
bounds the cube balance by a quantity vanishing as the cubes exhaust
space. The resulting conservation transports a separately normalized
Ward commutator to the observation time of a weak-vacuum cutoff.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Set Filter
open scoped BigOperators Topology InnerProductSpace

local notation "R3" => (Fin 3 → ℝ)

/-- A classical Hilbert-space-valued continuity equation with spatially
integrable endpoint densities and uniformly decaying normal flux
conserves the whole-space integral between the two endpoints. -/
theorem weinberg_witten_integral_commutator_time_independent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (d : ℝ → R3 → H) (F : ℝ → R3 → Fin 3 → H)
    (hd : ContDiff ℝ 1 (Function.uncurry d))
    (hF : ∀ τ, Differentiable ℝ (F τ))
    (hLocal : ∀ τ x, fderiv ℝ (fun v => d v x) τ 1 +
      (∑ j, fderiv ℝ (F τ) x (Pi.single j 1) j) = 0)
    (s t : ℝ) (hs : Integrable (d s)) (ht : Integrable (d t))
    (K : ℝ) (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| →
      ‖F τ x j‖ ≤ K / |x j| ^ 3) :
    (∫ x, d t x) = ∫ x, d s x := by
  let radius (n : ℕ) : ℝ := (n + 1 : ℕ)
  let cube (n : ℕ) : Set R3 := Icc (fun _ => -radius n) (fun _ => radius n)
  have hRadius (n : ℕ) : 1 ≤ radius n := by
    dsimp only [radius]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hMono : Monotone cube := by
    intro n m hnm
    have h : radius n ≤ radius m := by
      dsimp only [radius]
      exact_mod_cast Nat.succ_le_succ hnm
    exact Icc_subset_Icc (fun _ => neg_le_neg h) (fun _ => h)
  have hCover : (⋃ n, cube n) = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    have hn' : (n : ℝ) ≤ radius n := by
      dsimp only [radius]
      exact_mod_cast Nat.le_succ n
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change (∀ j, -radius n ≤ x j) ∧ (∀ j, x j ≤ radius n)
    have hc (j : Fin 3) : |x j| ≤ radius n :=
      (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans (hn.trans hn')
    exact ⟨fun j => (abs_le.mp (hc j)).1, fun j => (abs_le.mp (hc j)).2⟩
  have hLimit (τ : ℝ) (hτ : Integrable (d τ)) :
      Tendsto (fun n => ∫ x in cube n, d τ x) atTop (𝓝 (∫ x, d τ x)) := by
    have h := tendsto_setIntegral_of_monotone (μ := (volume : Measure R3))
      (s := cube) (fun _ => measurableSet_Icc) hMono hτ.integrableOn
    simpa [hCover] using h
  have hGap (n : ℕ) :
      ‖(∫ x in cube n, d t x) - (∫ x in cube n, d s x)‖ ≤
        24 * K * ‖t - s‖ / radius n := by
    let R := radius n
    let a : R3 := fun _ => -R
    let b : R3 := fun _ => R
    let face : Set (Fin 2 → ℝ) := Icc (fun _ => -R) (fun _ => R)
    have hR : 0 < R := zero_lt_one.trans_le (hRadius n)
    have hab : a ≤ b := fun _ => by change -R ≤ R; linarith
    have hArea : volume.real face = (2 * R) ^ 2 := by
      change (volume (Icc (fun _ : Fin 2 => -R) (fun _ => R))).toReal = _
      rw [Real.volume_Icc_pi_toReal
        (fun _ => by linarith : (fun _ : Fin 2 => -R) ≤ fun _ => R)]
      simp
      ring
    let flux (τ : ℝ) (j : Fin 3) (u : ℝ) :=
      ∫ y in face, F τ (j.insertNth u y) j
    let net (τ : ℝ) := ∑ j, (flux τ j R - flux τ j (-R))
    have hFace (τ : ℝ) (hτ : τ ∈ uIcc s t) (j : Fin 3) (u : ℝ) (hu : |u| = R) :
        ‖flux τ j u‖ ≤ (K / R ^ 3) * (2 * R) ^ 2 := by
      rw [← hArea]
      apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      intro y _
      have h := hDecay τ hτ (j.insertNth u y) j (by
        rw [Fin.insertNth_apply_same, hu]
        exact hRadius n)
      rwa [Fin.insertNth_apply_same, hu] at h
    have hNet (τ : ℝ) (hτ : τ ∈ uIcc s t) : ‖-net τ‖ ≤ 24 * K / R := by
      rw [norm_neg]
      calc
        ‖net τ‖ ≤ ∑ j, ‖flux τ j R - flux τ j (-R)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, 2 * ((K / R ^ 3) * (2 * R) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hPlus := hFace τ hτ j R (abs_of_pos hR)
          have hMinus := hFace τ hτ j (-R) (by rw [abs_neg, abs_of_pos hR])
          have hSub := norm_sub_le (flux τ j R) (flux τ j (-R))
          linarith
        _ = 24 * K / R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp [hR.ne']
          ring
    have hBox (τ : ℝ) :
        HasDerivAt (fun v => ∫ x in cube n, d v x) (-net τ) τ := by
      let Q := fun x => fderiv ℝ (fun v => d v x) τ
      have hDiff : HasFDerivAt (fun v => ∫ x in Icc a b, d v x)
          (∫ x in Icc a b, Q x) τ :=
        hasFDerivAt_integral_of_contDiffOn (u := univ) (by simp) isCompact_Icc
          isCompact_Icc.measure_lt_top.ne Subset.rfl hd.contDiffOn
      have hdOn : ContDiffOn ℝ (0 + 1) (Function.uncurry d) (univ ×ˢ Icc a b) :=
        hd.contDiffOn
      have hQ : ContinuousOn Q (Icc a b) :=
        ContinuousOn.uncurry_left (f := fun v x => fderiv ℝ (fun y => d y x) v)
          τ (mem_univ τ) (hdOn.fderiv_left isOpen_univ).continuousOn
      have hIntQ : IntegrableOn Q (Icc a b) := hQ.integrableOn_compact isCompact_Icc
      have hIntDiv :
          IntegrableOn (fun x => ∑ j, fderiv ℝ (F τ) x (Pi.single j 1) j) (Icc a b) := by
        apply ((ContinuousLinearMap.apply ℝ H 1).integrable_comp hIntQ).neg.congr
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
        exact (eq_neg_of_add_eq_zero_right (hLocal τ x)).symm
      have hGauss := integral_divergence_of_hasFDerivAt_off_countable a b hab (F τ)
        (fderiv ℝ (F τ)) ∅ countable_empty (hF τ).continuous.continuousOn
        (fun x _ => ((hF τ) x).hasFDerivAt) hIntDiv
      have hNetEq : (∫ x in Icc a b, ∑ j, fderiv ℝ (F τ) x (Pi.single j 1) j) = net τ :=
        hGauss
      apply hDiff.hasDerivAt.congr_deriv
      rw [ContinuousLinearMap.integral_apply hIntQ]
      change (∫ x in Icc a b, Q x 1) = -net τ
      rw [← hNetEq, ← integral_neg]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      exact eq_neg_of_add_eq_zero_left (hLocal τ x)
    have hM := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ => (hBox τ).hasDerivWithinAt) hNet (left_mem_uIcc) (right_mem_uIcc)
    convert hM using 1
    ring
  have hZero :
      Tendsto (fun n => ‖(∫ x in cube n, d t x) - (∫ x in cube n, d s x)‖)
        atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) hGap
    exact (tendsto_const_div_atTop_nhds_zero_nat (24 * K * ‖t - s‖)).comp
      (tendsto_add_atTop_nat 1)
  have hNorm := tendsto_nhds_unique (((hLimit t ht).sub (hLimit s hs)).norm) hZero
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

/-- The Ward normalization of a regular current commutator can be
specified at one reference time. Local continuity and vanishing spatial
boundary flux transport it to the time used for the cutoff readout. -/
theorem weinberg_witten_cutoff_of_conserved_ward_commutator
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (l : Filter I) [l.IsCountablyGenerated]
    (vacuum : H) (create : H →L[ℂ] H) (J : ℝ → R3 → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (F : ℝ → R3 → Fin 3 → H)
    (hSmooth : ContDiff ℝ 1 (fun y : ℝ × R3 =>
      J y.1 y.2 (create vacuum) - create (J y.1 y.2 vacuum)))
    (hF : ∀ τ, Differentiable ℝ (F τ))
    (hLocal : ∀ τ x, fderiv ℝ (fun v =>
      J v x (create vacuum) - create (J v x vacuum)) τ 1 +
      (∑ j, fderiv ℝ (F τ) x (Pi.single j 1) j) = 0)
    (s t : ℝ)
    (hs : Integrable (fun x => J s x (create vacuum) - create (J s x vacuum)))
    (ht : Integrable (fun x => J t x (create vacuum) - create (J t x vacuum)))
    (hReference : (∫ x, J s x (create vacuum) - create (J s x vacuum)) =
      Gen (create vacuum) - create (Gen vacuum))
    (K : ℝ) (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| →
      ‖F τ x j‖ ≤ K / |x j| ^ 3)
    (w : I → R3 → ℂ)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (w i) volume)
    (hBound : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖w i x‖ ≤ 1)
    (hPoint : ∀ᵐ x ∂volume, Tendsto (fun i => w i x) l (𝓝 1))
    (hIntegrable : ∀ᶠ i in l, Integrable (fun x => w i x • J t x (create vacuum)) ∧
      Integrable (fun x => w i x • J t x vacuum))
    (hWeak : Tendsto (fun i => ⟪create vacuum, create (∫ x, w i x • J t x vacuum)⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J t x (create vacuum)⟫_ℂ) l
      (𝓝 ⟪create vacuum, Gen (create vacuum)⟫_ℂ) := by
  have hConserved := weinberg_witten_integral_commutator_time_independent
    (fun τ x => J τ x (create vacuum) - create (J τ x vacuum))
    F hSmooth hF hLocal s t hs ht K hDecay
  exact weinberg_witten_cutoff_expectation_of_weak_vacuum volume l vacuum create
    (J t) Gen hVacuum ht (hConserved.trans hReference) w hMeas hBound hPoint hIntegrable hWeak

end Coelestis.QuantumFieldTheory
