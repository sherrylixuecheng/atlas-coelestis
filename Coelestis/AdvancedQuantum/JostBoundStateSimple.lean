import Coelestis.AdvancedQuantum.JostZeroFinite

/-!
# QA-07 · Zeros of the s-wave Jost function in the upper half-plane are simple

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a potential
supported in `[0, R]`, let `φ(k, r)` be the regular solution and `F(k) = W(φ, e^{ikr})(R)` the
Jost function of QA-43. The bound-state zeros of `F` in the open upper half-plane are simple:
`F'(iκ) ≠ 0`. This is the multiplicity input of Levinson's theorem: each bound state contributes
exactly one zero, hence exactly `π` to the phase count.

**Setting and assumptions.** As in `CompactSupportRegularSolution`: `0 ≤ R`, `V : ℝ → ℂ`
continuous on `[0, R]`. The energy Wronskian identity and the derivative formula hold for complex
`V` at every zero of `F`. Simplicity uses that `V` is real on `[0, R]` (`(V r).im = 0`).
Values of `V` outside `[0, R]` are not used.

**Proof sketch.**
* Energy Wronskian: for two regular solutions at momenta `k`, `q`,
  `(φ_k φ_q' - φ_k' φ_q)' = (k² - q²) φ_k φ_q` and the Wronskian vanishes at `r = 0`, so
  `φ_k(R) φ_q'(R) - φ_k'(R) φ_q(R) = (k² - q²) ∫₀ᴿ φ_k φ_q`.
* Differentiating in `k` at `k = q` (the slope `(k + q) ∫ φ_k φ_q` is continuous in `k`) gives
  `∂ₖφ(R) φ'(R) - ∂ₖφ'(R) φ(R) = 2q ∫₀ᴿ φ_q²`.
* At a zero, `φ'(R) = iq φ(R)` and `φ(R) ≠ 0`, so
  `F'(q) = e^{iqR} (i φ(R)² + 2q ∫₀ᴿ φ²) / φ(R)`.
* For `q = iκ` with `κ > 0` and real `V`, `φ(iκ, ·)` is real, so
  `i φ(R)² + 2q ∫ φ² = i (φ(R)² + 2κ ∫ φ²)` with `φ(R)² > 0`; hence `F'(iκ) ≠ 0`.
* By QA-44 every zero with `Im k > 0` has this form.

**Results.**
* `regularSolution_energy_wronskian`: the energy Wronskian identity at the edge.
* `jostFunction_zero_hasDerivAt`: the derivative of `F` at any zero (complex `V`).
* `jostFunction_bound_state_simple`: `F'(iκ) ≠ 0` at a zero with `κ > 0`, real `V`.
* `jostFunction_upper_zero_simple`: every zero of `F` with `Im k > 0` is simple, real `V`.

**Not covered.** The phase shift and the argument-principle / winding-number count that is
Levinson's theorem itself; large-`|k|` asymptotics of `F`; potentials that are not compactly
supported; higher partial waves. The threshold zero is QA-63; the derivative formula here
reduces to its value `i φ(0, R)` at `k = 0`.

Catalogue: partial QA-07, built on QA-43 and QA-44. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Helper lemmas -/

private lemma jbs_radialSystem_lipschitz {W : ℝ → ℂ} {B : ℝ} (hWb : ∀ s, ‖W s‖ ≤ B) (E : ℂ)
    (t : ℝ) : LipschitzWith (Real.toNNReal (1 + B + ‖E‖)) (radialSystem W E t) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hWb 0)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hsub : radialSystem W E t z - radialSystem W E t w = radialSystem W E t (z - w) := by
    ext
    · simp [radialSystem]
    · simp [radialSystem]; ring
  rw [dist_eq_norm, dist_eq_norm, hsub, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖(z - w).1‖ ≤ ‖z - w‖ := norm_fst_le _
  have h2 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le _
  have hz : 0 ≤ ‖z - w‖ := norm_nonneg _
  rw [radialSystem, norm_prod_le_iff]
  refine ⟨?_, ?_⟩
  · dsimp only
    nlinarith [norm_nonneg E]
  · dsimp only
    rw [norm_mul]
    have hWE : ‖W t - E‖ ≤ B + ‖E‖ := (norm_sub_le _ _).trans (by linarith [hWb t])
    calc ‖W t - E‖ * ‖(z - w).1‖ ≤ (B + ‖E‖) * ‖z - w‖ :=
          mul_le_mul hWE h1 (norm_nonneg _) (by linarith [norm_nonneg E])
      _ ≤ (1 + B + ‖E‖) * ‖z - w‖ := by nlinarith

/-- The edge data of the regular solution never vanish together. -/
private lemma jbs_edge_ne_zero {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) (h1 : regularSolution R V k R = 0) (h2 : regularSolutionDeriv R V k R = 0) :
    False := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hBc : ∀ s, ‖clampedPotential R V s‖ ≤ B := fun s => hB _ (clampedPotential_arg_mem hR s)
  let g : ℝ → ℂ × ℂ := fun t => (regularSolution R V k t, regularSolutionDeriv R V k t)
  have hg : ∀ t, HasDerivAt g (radialSystem (clampedPotential R V) (k ^ 2) t (g t)) t := by
    intro t
    have h := regularSolution_hasDerivAt R V hR hV k t
    exact h.1.prodMk h.2
  have hz : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℂ × ℂ))
      (radialSystem (clampedPotential R V) (k ^ 2) t 0) t := by
    intro t
    have h0 : radialSystem (clampedPotential R V) (k ^ 2) t 0 = 0 := by
      ext <;> simp [radialSystem]
    rw [h0]
    exact hasDerivAt_const t _
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := R)
    (fun t => (jbs_radialSystem_lipschitz hBc (k ^ 2) t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨hz t, trivial⟩) (by simp [g, h1, h2])
  have h0 := congrArg (fun f => (f 0).2) heq
  simp [g, (regularSolution_zero R V k).2] at h0

/-- At a zero of the Jost function the edge data satisfy `φ'(R) = ik φ(R)`. -/
private lemma jbs_edge_of_zero {R : ℝ} {V : ℝ → ℂ} {k : ℂ} (hF : jostFunction R V k = 0) :
    regularSolutionDeriv R V k R = I * k * regularSolution R V k R := by
  rw [jostFunction_eq_edge, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero]
    at hF
  rw [← hF]; ring

/-! ### The energy Wronskian -/

/-- Energy Wronskian identity at the edge:
`φ_k(R) φ_q'(R) - φ_k'(R) φ_q(R) = (k² - q²) ∫₀ᴿ φ_k φ_q`. -/
theorem regularSolution_energy_wronskian (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k q : ℂ) :
    regularSolution R V k R * regularSolutionDeriv R V q R -
        regularSolutionDeriv R V k R * regularSolution R V q R =
      (k ^ 2 - q ^ 2) * ∫ r in (0 : ℝ)..R, regularSolution R V k r * regularSolution R V q r := by
  have hW : ∀ r, HasDerivAt
      (fun r => regularSolution R V k r * regularSolutionDeriv R V q r -
        regularSolutionDeriv R V k r * regularSolution R V q r)
      ((k ^ 2 - q ^ 2) * (regularSolution R V k r * regularSolution R V q r)) r := by
    intro r
    obtain ⟨hk1, hk2⟩ := regularSolution_hasDerivAt R V hR hV k r
    obtain ⟨hq1, hq2⟩ := regularSolution_hasDerivAt R V hR hV q r
    convert (hk1.mul hq2).sub (hk2.mul hq1) using 1
    ring
  have hcont : Continuous fun r => regularSolution R V k r * regularSolution R V q r := by
    have hk : Continuous (regularSolution R V k) :=
      continuous_iff_continuousAt.mpr fun r =>
        (regularSolution_hasDerivAt R V hR hV k r).1.continuousAt
    have hq : Continuous (regularSolution R V q) :=
      continuous_iff_continuousAt.mpr fun r =>
        (regularSolution_hasDerivAt R V hR hV q r).1.continuousAt
    exact hk.mul hq
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun r _ => hW r) ((continuous_const.mul hcont).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_const_mul] at hint
  rw [hint]
  simp [(regularSolution_zero R V k).1, (regularSolution_zero R V q).1]

/-! ### The derivative of the Jost function at a zero -/

/-- At any zero `q` of the Jost function (complex potential),
`F'(q) = e^{iqR} (i φ(q, R)² + 2q ∫₀ᴿ φ(q, r)² dr) / φ(q, R)`. -/
theorem jostFunction_zero_hasDerivAt (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (q : ℂ) (hZero : jostFunction R V q = 0) :
    HasDerivAt (jostFunction R V)
      (exp (I * q * R) *
        (I * regularSolution R V q R ^ 2 +
          2 * q * ∫ r in (0 : ℝ)..R, regularSolution R V q r ^ 2) /
        regularSolution R V q R) q := by
  have hEdge : regularSolutionDeriv R V q R = I * q * regularSolution R V q R :=
    jbs_edge_of_zero hZero
  have hφ0ne : regularSolution R V q R ≠ 0 := fun h =>
    jbs_edge_ne_zero hR hV q h (by rw [hEdge, h, mul_zero])
  obtain ⟨hu, hs⟩ := regularSolution_differentiable R V hR hV R
  obtain ⟨dφ, hu0⟩ : ∃ d, HasDerivAt (fun k => regularSolution R V k R) d q :=
    ⟨_, (hu q).hasDerivAt⟩
  obtain ⟨dψ, hs0⟩ : ∃ d, HasDerivAt (fun k => regularSolutionDeriv R V k R) d q :=
    ⟨_, (hs q).hasDerivAt⟩
  -- The `k`-derivative of the energy Wronskian at `k = q`.
  let G : ℂ → ℂ := fun k => regularSolution R V k R * regularSolutionDeriv R V q R -
    regularSolutionDeriv R V k R * regularSolution R V q R
  have hG1 : HasDerivAt G
      (dφ * regularSolutionDeriv R V q R - dψ * regularSolution R V q R) q :=
    (hu0.mul_const _).sub (hs0.mul_const _)
  let J : ℂ → ℂ := fun k => ∫ r in (0 : ℝ)..R, regularSolution R V k r * regularSolution R V q r
  have hJ : Continuous J := by
    have hc := (regularSolution_continuous R V hR hV).1
    have hf : Continuous (Function.uncurry
        fun (k : ℂ) (r : ℝ) => regularSolution R V k r * regularSolution R V q r) := by
      have h2 := hc.comp (show Continuous fun p : ℂ × ℝ => ((q, p.2) : ℂ × ℝ) from
        continuous_const.prodMk continuous_snd)
      simp only [Function.comp_def] at h2
      show Continuous fun p : ℂ × ℝ => regularSolution R V p.1 p.2 * regularSolution R V q p.2
      exact hc.mul h2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 R
  have hGJ : ∀ k, G k = (k ^ 2 - q ^ 2) * J k := fun k =>
    regularSolution_energy_wronskian R V hR hV k q
  have hG2 : HasDerivAt G ((q + q) * J q) q := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun k => (k + q) * J k) (𝓝[≠] q) (𝓝 ((q + q) * J q)) :=
      (((continuous_id.add continuous_const).mul hJ).tendsto q).mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun k hk => ?_)
    have hk' : k - q ≠ 0 := sub_ne_zero.mpr hk
    rw [slope_def_field, hGJ k, hGJ q, sub_self, zero_mul, sub_zero]
    field_simp
    ring
  have hJq : J q = ∫ r in (0 : ℝ)..R, regularSolution R V q r ^ 2 := by
    simp only [J, sq]
  have hWr : dφ * regularSolutionDeriv R V q R - dψ * regularSolution R V q R =
      2 * q * ∫ r in (0 : ℝ)..R, regularSolution R V q r ^ 2 := by
    rw [← hG2.unique hG1, hJq]; ring
  -- The derivative of `F`.
  have hk := (hasDerivAt_id q).const_mul I
  have he := (hk.mul_const (R : ℂ)).cexp
  have hF : HasDerivAt (jostFunction R V) _ q := (hu0.mul (hk.mul he)).sub (hs0.mul he)
  refine hF.congr_deriv ?_
  simp only [id, mul_one, Pi.mul_apply]
  rw [eq_div_iff hφ0ne]
  linear_combination exp (I * q * R) * hWr -
    (exp (I * q * R) * dφ + regularSolution R V q R * exp (I * q * R) * I * R) * hEdge

/-! ### Simplicity of the bound-state zeros -/

/-- For a real potential, a zero of the Jost function at `k = iκ` with `κ > 0` is simple. -/
theorem jostFunction_bound_state_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (κ : ℝ)
    (hκ : 0 < κ) (hZero : jostFunction R V (I * κ) = 0) :
    deriv (jostFunction R V) (I * κ) ≠ 0 := by
  rw [(jostFunction_zero_hasDerivAt R V hR hV (I * κ) hZero).deriv]
  -- The regular solution at `k = iκ` is real.
  have hrealφ : ∀ r, regularSolution R V (I * κ) r =
      ((regularSolution R V (I * κ) r).re : ℂ) := by
    intro r
    have hc : conj (I * (κ : ℂ)) = -(I * κ) := by simp [map_mul, conj_ofReal]
    have h1 := (regularSolution_conj R V hR hV hReal (I * κ) r).1
    rw [hc, (regularSolution_neg R V (I * κ) r).1] at h1
    exact (Complex.conj_eq_iff_re.mp h1.symm).symm
  set f : ℝ → ℝ := fun r => (regularSolution R V (I * κ) r).re with hf
  have hφ0ne : regularSolution R V (I * κ) R ≠ 0 := by
    intro h
    have hEdge := jbs_edge_of_zero hZero
    exact jbs_edge_ne_zero hR hV (I * κ) h (by rw [hEdge, h, mul_zero])
  have hfR : f R ≠ 0 := by
    intro h; apply hφ0ne; rw [hrealφ R]; simp [hf] at h ⊢; exact h
  have hint : (∫ r in (0 : ℝ)..R, regularSolution R V (I * κ) r ^ 2) =
      ((∫ r in (0 : ℝ)..R, f r ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hf]
    rw [hrealφ r]; push_cast; simp
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..R, f r ^ 2 :=
    intervalIntegral.integral_nonneg hR fun r _ => sq_nonneg _
  have hpos : 0 < f R ^ 2 + 2 * κ * ∫ r in (0 : ℝ)..R, f r ^ 2 := by
    have := pow_pos (sq_pos_of_ne_zero hfR) 1
    positivity
  have hnum : I * regularSolution R V (I * κ) R ^ 2 +
      2 * (I * κ) * ∫ r in (0 : ℝ)..R, regularSolution R V (I * κ) r ^ 2 =
      I * ((f R ^ 2 + 2 * κ * ∫ r in (0 : ℝ)..R, f r ^ 2 : ℝ) : ℂ) := by
    rw [hint, hrealφ R]; push_cast; ring
  rw [hnum]
  refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero I_ne_zero ?_)) hφ0ne
  exact_mod_cast hpos.ne'

/-- For a real potential, every zero of the Jost function in the open upper half-plane is
simple. -/
theorem jostFunction_upper_zero_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hZero : jostFunction R V k = 0) :
    deriv (jostFunction R V) k ≠ 0 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hM : ∀ r ∈ Icc 0 R, -(V r).re ≤ B := fun r hr => by
    have h := Complex.re_le_norm (-V r)
    rw [norm_neg, Complex.neg_re] at h
    exact h.trans (hB r hr)
  obtain ⟨κ, hκ, -, rfl⟩ := jostFunction_upper_zero_eq R V hR hV hReal B hM k hk hZero
  exact jostFunction_bound_state_simple R V hR hV hReal κ hκ hZero

end Coelestis.AdvancedQuantum
