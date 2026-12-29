import Coelestis.AMOPhysics.FanoBandBoundary

/-!
# AM-28 · Fano line shape with several continua

Theory: Fano (1961), discrete state interacting with several continua. One discrete state of
energy `E` is coupled to `n` continuum channels `j` on the finite band `[a, b]` by continuous
real couplings `c j`. An optical drive reaches the discrete state with amplitude `d` and the
state of energy `u` in channel `j` with amplitude `τ j u`. The absorption at energy `x` is

  `σ_a (q + ε)² / (1 + ε²) + σ_b`,

with total width `Γ = π Σ_j c_j(x)²`, the principal-value shift `Δ` of `Σ_j c_j²`, reduced
energy `ε = (x − E − Δ)/Γ`, asymmetry parameter `q = (d + Δ_{cτ}) / (π K)` with
`K = Σ_j c_j(x) τ_j(x)` and `Δ_{cτ}` the principal-value shift of `Σ_j c_j τ_j`, modulated part
`σ_a = π K² / Σ_j c_j(x)²` and non-interfering background `σ_b = π (Σ_j τ_j(x)² − K²/Σ_j c_j(x)²)`.
Only the projection of the drive vector `τ(x)` on the coupling vector `c(x)` interferes with
the discrete state; `σ_b ≥ 0` by Cauchy–Schwarz (`fano_several_continua_background_nonneg`),
so `ρ² = σ_a/(σ_a + σ_b) ≤ 1`. One channel (`n = 1`) gives `σ_b = 0` and AM-28's general-drive
profile (FanoGeneralDrive).

Setting: for a regulator `r > 0` at `z = x + i r`, amplitudes `A` (discrete) and `ψ j`
(continuum channel `j`) solve the driven equations
`(z − E) A − Σ_j ∫ c_j ψ_j = d` and `(z − u) ψ_j(u) = c_j(u) A + τ_j(u)`; the absorption is
`−Im (d A + Σ_j ∫ τ_j ψ_j)`, and the line shape is its limit as `r → 0⁺`.

Assumptions (explicit hypotheses): every `c j`, `τ j` continuous; `a < x < b`;
`K = Σ_j c_j(x) τ_j(x) ≠ 0` (it implies `Γ > 0`); bounded secant slopes at `x` of the three
summed spectral functions `Σ c_j²`, `Σ c_j τ_j`, `Σ τ_j²`, which give their boundary values
(`fano_band_boundary`, AM-52).

Proof sketch: `ψ_j = (c_j A + τ_j)/(z − u)`, so the channel sums collapse to Cauchy integrals of
the summed spectral functions, and `d A + Σ ∫ τ ψ = (d + G_cτ)²/(z − E − G_cc) + G_ττ`. Pass to
the boundary values and take the imaginary part; the identity
`(κ X + Γ P)²/(Γ (X² + Γ²)) = (κ²/Γ)(q + ε)²/(1 + ε²)` splits off `σ_a`.

Not covered: complex couplings, several discrete states, spectral functions without a bounded
secant slope, the case `K = 0` (a pure Lorentzian on top of the background).

Catalogue: AM-28 (proposed AM-28.4–AM-28.7). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

/-- Channel sums of the driven amplitudes collapse to Cauchy integrals of summed spectral
functions (proof-only). -/
private theorem fsc_channel_sum {n : ℕ} (a b : ℝ) (c τ f : Fin n → ℝ → ℝ)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j)) (hf : ∀ j, Continuous (f j))
    (z : ℂ) (hn : ∀ u : ℝ, z - (u : ℂ) ≠ 0) (A : ℂ) (w : Fin n → ℝ → ℂ)
    (hw : ∀ j u, w j u = ((c j u : ℂ) * A + τ j u) / (z - (u : ℂ))) :
    (∑ j, ∫ u in a..b, (f j u : ℂ) * w j u) =
      A * (∫ u in a..b, ((∑ j, f j u * c j u : ℝ) : ℂ) / (z - (u : ℂ))) +
        ∫ u in a..b, ((∑ j, f j u * τ j u : ℝ) : ℂ) / (z - (u : ℂ)) := by
  have hDen : Continuous (fun u : ℝ => z - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  have hk (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable (fun u : ℝ => (g u : ℂ) / (z - (u : ℂ))) volume a b :=
    ((Complex.continuous_ofReal.comp hg).div hDen hn).intervalIntegrable a b
  have hstep (j : Fin n) : (∫ u in a..b, (f j u : ℂ) * w j u) =
      A * (∫ u in a..b, ((f j u * c j u : ℝ) : ℂ) / (z - (u : ℂ))) +
        ∫ u in a..b, ((f j u * τ j u : ℝ) : ℂ) / (z - (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hk (fun u => f j u * c j u) ((hf j).mul (hc j))).const_mul A)
      (hk (fun u => f j u * τ j u) ((hf j).mul (hτ j)))]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hw j u]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun j _ => hk (fun u => f j u * c j u) ((hf j).mul (hc j))),
    ← intervalIntegral.integral_finsetSum (fun j _ => hk (fun u => f j u * τ j u) ((hf j).mul (hτ j)))]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.ofReal_sum, Finset.sum_div]
  · refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.ofReal_sum, Finset.sum_div]

/-- The imaginary part of the boundary absorption amplitude, as a real identity
(proof-only). -/
private theorem fsc_profile_value (P κ X Γ T S : ℝ) (hΓ : 0 < Γ) (hκ : κ ≠ 0) :
    -((((P : ℂ) - (κ : ℂ) * I) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I) + ((T : ℂ) - (S : ℂ) * I)).im) =
      κ ^ 2 / Γ * ((P / κ + X / Γ) ^ 2 / (1 + (X / Γ) ^ 2)) + (S - κ ^ 2 / Γ) := by
  have hnorm : X ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  simp only [Complex.add_im, Complex.sub_im, Complex.div_im, Complex.normSq_apply, sq,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- **Non-interfering background is nonnegative.** By Cauchy–Schwarz,
`σ_b = π (Σ τ_j² − (Σ c_j τ_j)² / Σ c_j²) ≥ 0` for any coupling and drive vectors. -/
theorem fano_several_continua_background_nonneg {n : ℕ} (cx τx : Fin n → ℝ) :
    0 ≤ Real.pi * (∑ j, τx j ^ 2 - (∑ j, cx j * τx j) ^ 2 / ∑ j, cx j ^ 2) := by
  refine mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ?_)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ cx τx
  have hC : 0 ≤ ∑ j, cx j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rcases hC.lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos]
    linarith
  · rw [← hzero, div_zero]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

/-- Existence of the driven discrete–continuum amplitudes with several continuum channels. -/
theorem fano_several_continua_exists {n : ℕ} (a b E d : ℝ) (c τ : Fin n → ℝ → ℝ)
    (hab : a ≤ b) (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (z : ℂ) (hz : 0 < z.im) :
    ∃ (A : ℂ) (ψ : Fin n → ℝ → ℂ), (∀ j, Continuous (ψ j)) ∧
      (z - E) * A - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ j u) = d ∧
      ∀ j (u : ℝ), (z - (u : ℂ)) * ψ j u = (c j u : ℂ) * A + τ j u := by
  have hDiff (u : ℝ) : (z - (u : ℂ)).im = z.im := by simp
  have hn (u : ℝ) : z - (u : ℂ) ≠ 0 := by
    intro hu
    have him := hDiff u
    rw [hu, Complex.zero_im] at him
    exact hz.ne' him.symm
  have hDen : Continuous (fun u : ℝ => z - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  let gcc (u : ℝ) : ℝ := ∑ j, c j u * c j u
  let gct (u : ℝ) : ℝ := ∑ j, c j u * τ j u
  have hgcc : Continuous gcc := continuous_finsetSum _ (fun j _ => (hc j).mul (hc j))
  let kcc (u : ℝ) : ℂ := (gcc u : ℂ) / (z - (u : ℂ))
  have hkcc : Continuous kcc := (Complex.continuous_ofReal.comp hgcc).div hDen hn
  let S := ∫ u in a..b, kcc u
  let R := ∫ u in a..b, (gct u : ℂ) / (z - (u : ℂ))
  have hKernelIm (u : ℝ) : (kcc u).im ≤ 0 := by
    change ((gcc u : ℂ) / (z - ↑u)).im ≤ 0
    rw [Complex.div_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, hDiff, zero_mul, zero_div, zero_sub]
    have hg : 0 ≤ gcc u := Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hg hz.le) (Complex.normSq_nonneg _))
  have hS : S.im ≤ 0 := by
    change Complex.imCLM (∫ u in a..b, kcc u) ≤ 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hkcc.intervalIntegrable a b),
      intervalIntegral.integral_of_le hab]
    exact integral_nonpos hKernelIm
  have hDIm : 0 < (z - E - S).im := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      sub_pos.mpr (hS.trans_lt hz)
  have hD : z - E - S ≠ 0 := by
    intro hzero
    rw [hzero, Complex.zero_im] at hDIm
    exact lt_irrefl _ hDIm
  let A := ((d : ℂ) + R) / (z - E - S)
  let ψ (j : Fin n) (u : ℝ) : ℂ := ((c j u : ℂ) * A + τ j u) / (z - (u : ℂ))
  have hcψ : (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ j u) = A * S + R :=
    fsc_channel_sum a b c τ c hc hτ hc z hn A ψ (fun _ _ => rfl)
  refine ⟨A, ψ, fun j => ?_, ?_, ?_⟩
  · exact (((Complex.continuous_ofReal.comp (hc j)).mul continuous_const).add
      (Complex.continuous_ofReal.comp (hτ j))).div hDen hn
  · rw [hcψ]
    have hAD : A * (z - E - S) = d + R := div_mul_cancel₀ _ hD
    linear_combination hAD
  · intro j u
    simp only [ψ]
    rw [mul_div_cancel₀ _ (hn u)]

/-- **Fano profile with several continua.** For any solutions of the driven equations at
`x + i r`, the absorption tends as `r → 0⁺` to `σ_a (q + ε)² / (1 + ε²) + σ_b`. -/
theorem fano_several_continua_profile {n : ℕ} (a b E d x L : ℝ) (c τ : Fin n → ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u|)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ j (u : ℝ),
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
      (𝓝[>] 0) (𝓝 (σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb)) := by
  intro C2 K T2 Δ Γ ε q σa σb
  -- the summed spectral functions
  let gcc (u : ℝ) : ℝ := ∑ j, c j u ^ 2
  let gct (u : ℝ) : ℝ := ∑ j, c j u * τ j u
  let gtt (u : ℝ) : ℝ := ∑ j, τ j u ^ 2
  have hgcc : Continuous gcc := continuous_finsetSum _ (fun j _ => (hc j).pow 2)
  have hgct : Continuous gct := continuous_finsetSum _ (fun j _ => (hc j).mul (hτ j))
  have hgtt : Continuous gtt := continuous_finsetSum _ (fun j _ => (hτ j).pow 2)
  have hC2 : 0 < C2 := by
    rcases (Finset.sum_nonneg (fun j _ => sq_nonneg (c j x)) : (0 : ℝ) ≤ C2).lt_or_eq with
      h | h
    · exact h
    · exfalso
      apply hK
      have hz : ∀ j ∈ Finset.univ, c j x ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j x))).mp h.symm
      exact Finset.sum_eq_zero (fun j hj => by
        rw [pow_eq_zero_iff two_ne_zero |>.mp (hz j hj), zero_mul])
  have hn (r : ℝ) (hr : 0 < r) (u : ℝ) : (x : ℂ) + (r : ℂ) * I - (u : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr.ne' him
  have hψeq (r : ℝ) (hr : 0 < r) (j : Fin n) (u : ℝ) :
      ψ r j u = ((c j u : ℂ) * A r + τ j u) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [eq_div_iff (hn r hr u), mul_comm]
    exact hψ r hr j u
  let G (g : ℝ → ℝ) (r : ℝ) : ℂ := ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))
  have hsumc (r : ℝ) (hr : 0 < r) :
      (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = A r * G gcc r + G gct r := by
    rw [fsc_channel_sum a b c τ c hc hτ hc _ (hn r hr) (A r) (ψ r) (hψeq r hr)]
    simp only [G, gcc, gct, sq]
  have hsumt (r : ℝ) (hr : 0 < r) :
      (∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u) = A r * G gct r + G gtt r := by
    rw [fsc_channel_sum a b c τ τ hc hτ hτ _ (hn r hr) (A r) (ψ r) (hψeq r hr)]
    simp only [G, gct, gtt, sq, mul_comm (τ _ _) (c _ _)]
  have hGcc := fano_band_boundary a b x L gcc ha hb hgcc hL hscc
  have hGct := fano_band_boundary a b x L gct ha hb hgct hL hsct
  have hGtt := fano_band_boundary a b x L gtt ha hb hgtt hL hstt
  set Δct := fanoBandShift a b x gct with hΔct
  set Δtt := fanoBandShift a b x gtt with hΔtt
  have hz : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hcz : Continuous (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h := (hcz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  set den0 : ℂ := (x : ℂ) - E - ((Δ : ℂ) - ((Real.pi * gcc x : ℝ) : ℂ) * I) with hden0def
  set N0 : ℂ := (d : ℂ) + ((Δct : ℂ) - ((Real.pi * gct x : ℝ) : ℂ) * I) with hN0def
  set T0 : ℂ := (Δtt : ℂ) - ((Real.pi * gtt x : ℝ) : ℂ) * I with hT0def
  have hden : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I - E - G gcc r) (𝓝[>] 0)
      (𝓝 den0) := (hz.sub_const _).sub hGcc
  have hΓ : 0 < Γ := mul_pos Real.pi_pos hC2
  have hden0 : den0 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [hden0def, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
      Complex.zero_im] at him
    have : Γ = 0 := by simp only [Γ, C2]; linarith
    exact hΓ.ne' this
  have hN : Tendsto (fun r : ℝ => (d : ℂ) + G gct r) (𝓝[>] 0) (𝓝 N0) :=
    tendsto_const_nhds.add hGct
  have hF := ((hN.pow 2).div hden hden0).add hGtt
  have hEv : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
      ((d : ℂ) + G gct r) ^ 2 / ((x : ℂ) + (r : ℂ) * I - E - G gcc r) + G gtt r =
        (d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u := by
    filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hden0] with r (hr : 0 < r) hne
    have h1 := hd r hr
    rw [hsumc r hr] at h1
    rw [hsumt r hr]
    have hA : A r = ((d : ℂ) + G gct r) / ((x : ℂ) + (r : ℂ) * I - E - G gcc r) := by
      rw [eq_div_iff hne]
      linear_combination h1
    rw [hA]
    field_simp
    ring
  have hlim := hF.congr' hEv
  have hIm := ((Complex.continuous_im.tendsto _).comp hlim).neg
  have hval : -((N0 ^ 2 / den0 + T0).im) = σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb := by
    have hκ : Real.pi * K ≠ 0 := mul_ne_zero Real.pi_ne_zero hK
    have hform : N0 ^ 2 / den0 + T0 =
        (((d + Δct : ℝ) : ℂ) - ((Real.pi * K : ℝ) : ℂ) * I) ^ 2 /
            (((x - E - Δ : ℝ) : ℂ) + (Γ : ℂ) * I) +
          ((Δtt : ℂ) - ((Real.pi * T2 : ℝ) : ℂ) * I) := by
      simp only [hN0def, hden0def, hT0def, Γ, gcc, gct, gtt, C2, K, T2]
      push_cast
      ring_nf
    rw [hform, fsc_profile_value (d + Δct) (Real.pi * K) (x - E - Δ) Γ Δtt
      (Real.pi * T2) hΓ hκ]
    have hσa : (Real.pi * K) ^ 2 / Γ = σa := by
      simp only [σa, Γ]
      field_simp
    rw [hσa]
    simp only [σb, q, ε, σa]
    rw [show (Real.pi * T2 - Real.pi * K ^ 2 / C2) = Real.pi * (T2 - K ^ 2 / C2) by ring]
  rw [← hval]
  exact hIm

/-- Existence of the driven solutions together with their several-continua Fano limit. -/
theorem fano_several_continua_band_profile {n : ℕ} (a b E d x L : ℝ) (c τ : Fin n → ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u|) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb)) := by
  intro C2 K T2 Δ Γ ε q σa σb
  have hsolution (r : ℝ) (hr : 0 < r) := fano_several_continua_exists a b E d c τ
    (ha.trans hb).le hc hτ ((x : ℂ) + (r : ℂ) * I) (by simpa using hr)
  classical
  let A (r : ℝ) : ℂ := if hr : 0 < r then (hsolution r hr).choose else 0
  let ψ (r : ℝ) : Fin n → ℝ → ℂ :=
    if hr : 0 < r then (hsolution r hr).choose_spec.choose else 0
  have hspec (r : ℝ) (hr : 0 < r) : (∀ j, Continuous (ψ r j)) ∧
      ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
      ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u := by
    simp only [A, ψ, hr, ↓reduceDIte]
    exact (hsolution r hr).choose_spec.choose_spec
  refine ⟨A, ψ, hspec, ?_⟩
  exact fano_several_continua_profile a b E d x L c τ A ψ ha hb hc hτ hK hL hscc hsct hstt
    (fun r hr => (hspec r hr).2.1) (fun r hr => (hspec r hr).2.2)

end Coelestis.AMOPhysics
