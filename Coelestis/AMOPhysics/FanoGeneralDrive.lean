import Coelestis.AMOPhysics.FanoDrivenBand

/-!
# AM-28 · Fano line shape for a general optical drive

Theory: Fano (1961). One discrete state of energy `E` is coupled to a single continuum on the
finite band `[a, b]` by a continuous real coupling `c`. An optical drive reaches the discrete
state with amplitude `d` and the continuum state of energy `u` with amplitude `τ u`. The
absorption at energy `x` is the Fano profile

  `π τ(x)² · (q + ε)² / (1 + ε²)`,

with width `Γ = π c(x)²`, the principal-value shift `Δ` of `c²`, reduced energy
`ε = (x − E − Δ)/Γ` and the energy-dependent asymmetry parameter
`q = (d + Δ_{cτ}) / (π c(x) τ(x))`, where `Δ_{cτ}` is the principal-value shift of `c τ`.
For a single continuum the modulation is complete: the background `π τ(x)²` is the
absorption without the discrete state, and there is no non-interfering part. AM-45 is the
special case `τ = t c`, where `q = (d/t + Δ)/Γ`.

Setting: for a regulator `r > 0` at `z = x + i r`, amplitudes `A` (discrete) and `ψ`
(continuum) solve the driven equations
`(z − E) A − ∫ c ψ = d` and `(z − u) ψ(u) = c(u) A + τ(u)`; the absorption is
`−Im (d A + ∫ τ ψ)`, and the line shape is its limit as `r → 0⁺`.

Assumptions (explicit hypotheses): `c` and `τ` continuous; `a < x < b`; `c(x) ≠ 0` and
`τ(x) ≠ 0`; bounded secant slopes at `x` for the spectral functions `c²`, `c τ` and `τ²`
(`|f u − f x| ≤ L |x − u|` on `[a, b]`), which give the boundary values of the three
self-energy integrals (`fano_band_boundary`, AM-52).

Results: `fano_general_drive_exists` (a solution exists for every `z` in the upper half-plane),
`fano_general_drive_profile` (the absorption limit for any family of solutions) and
`fano_general_drive_band_profile` (both together).

Proof sketch: dividing the continuum equation gives `ψ = (c A + τ)/(z − u)`, so
`∫ c ψ = A G_cc + G_cτ` and `∫ τ ψ = A G_cτ + G_ττ` with `G_f = ∫ f /(z − u)`; hence
`d A + ∫ τ ψ = (d + G_cτ)²/(z − E − G_cc) + G_ττ` wherever the denominator is nonzero. Pass
to the boundary values `G_f → Δ_f − i π f(x)`; the denominator tends to `Γ (ε + i) ≠ 0`, and
the imaginary part of the limit is the stated profile.

Not covered: complex couplings, several discrete states or continuum channels (where a
non-interfering background appears), spectral functions without a bounded secant slope.

Catalogue: AM-28 (proposed AM-45.3–AM-45.5). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

/-- The imaginary part of the boundary absorption amplitude, as a real identity
(proof-only). -/
private theorem fgd_profile_value (P κ X Γ T2 s : ℝ) (hΓ : 0 < Γ) (hκ : κ ≠ 0)
    (hs : s * Γ = κ ^ 2) :
    -((((P : ℂ) - (κ : ℂ) * I) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I) + ((T2 : ℂ) - (s : ℂ) * I)).im) =
      s * ((P / κ + X / Γ) ^ 2 / (1 + (X / Γ) ^ 2)) := by
  have hs' : s = κ ^ 2 / Γ := by field_simp; linarith
  subst hs'
  have hnorm : X ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  simp only [Complex.add_im, Complex.sub_im, Complex.div_im, Complex.normSq_apply, sq,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- Existence of the driven discrete–continuum amplitudes for a general continuum drive. -/
theorem fano_general_drive_exists (a b E d : ℝ) (c τ : ℝ → ℝ)
    (hab : a ≤ b) (hc : Continuous c) (hτ : Continuous τ) (z : ℂ) (hz : 0 < z.im) :
    ∃ (A : ℂ) (ψ : ℝ → ℂ), Continuous ψ ∧
      (z - E) * A - (∫ u in a..b, (c u : ℂ) * ψ u) = d ∧
      ∀ u : ℝ, (z - (u : ℂ)) * ψ u = (c u : ℂ) * A + τ u := by
  have hDiff (u : ℝ) : (z - (u : ℂ)).im = z.im := by simp
  have hn (u : ℝ) : z - (u : ℂ) ≠ 0 := by
    intro hu
    have him := hDiff u
    rw [hu, Complex.zero_im] at him
    exact hz.ne' him.symm
  have hDen : Continuous (fun u : ℝ => z - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  let kcc (u : ℝ) : ℂ := ((c u ^ 2 : ℝ) : ℂ) / (z - (u : ℂ))
  let kct (u : ℝ) : ℂ := ((c u * τ u : ℝ) : ℂ) / (z - (u : ℂ))
  have hkcc : Continuous kcc := (Complex.continuous_ofReal.comp (hc.pow 2)).div hDen hn
  have hkct : Continuous kct := (Complex.continuous_ofReal.comp (hc.mul hτ)).div hDen hn
  let S := ∫ u in a..b, kcc u
  let R := ∫ u in a..b, kct u
  have hKernelIm (u : ℝ) : (kcc u).im ≤ 0 := by
    change (↑(c u ^ 2) / (z - ↑u) : ℂ).im ≤ 0
    rw [Complex.div_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, hDiff, zero_mul, zero_div, zero_sub]
    exact neg_nonpos.mpr
      (div_nonneg (mul_nonneg (sq_nonneg _) hz.le) (Complex.normSq_nonneg _))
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
  let ψ (u : ℝ) : ℂ := ((c u : ℂ) * A + τ u) / (z - (u : ℂ))
  have hcψ : (∫ u in a..b, (c u : ℂ) * ψ u) = A * S + R := by
    have h1 : (fun u => (c u : ℂ) * ψ u) = fun u => A * kcc u + kct u := by
      funext u
      simp only [ψ, kcc, kct]
      push_cast
      ring
    rw [h1, intervalIntegral.integral_add ((hkcc.intervalIntegrable a b).const_mul A)
      (hkct.intervalIntegrable a b), intervalIntegral.integral_const_mul]
  refine ⟨A, ψ, ?_, ?_, ?_⟩
  · exact (((Complex.continuous_ofReal.comp hc).mul continuous_const).add
      (Complex.continuous_ofReal.comp hτ)).div hDen hn
  · rw [hcψ]
    have hAD : A * (z - E - S) = d + R := div_mul_cancel₀ _ hD
    linear_combination hAD
  · intro u
    simp only [ψ]
    rw [mul_div_cancel₀ _ (hn u)]

/-- **Fano profile for a general drive.** For any solutions of the driven equations at
`x + i r`, the absorption tends as `r → 0⁺` to `π τ(x)² (q + ε)² / (1 + ε²)`. -/
theorem fano_general_drive_profile (a b E d x L : ℝ) (c τ : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |c u ^ 2 - c x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |c u * τ u - c x * τ x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |τ u ^ 2 - τ x ^ 2| ≤ L * |x - u|)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) :
    let Δ := fanoBandShift a b x (fun u => c u ^ 2)
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => c u * τ u)) / (Real.pi * c x * τ x)
    Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (Real.pi * τ x ^ 2 * ((q + ε) ^ 2 / (1 + ε ^ 2)))) := by
  intro Δ Γ ε q
  have hn (r : ℝ) (hr : 0 < r) (u : ℝ) : (x : ℂ) + (r : ℂ) * I - (u : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr.ne' him
  have hDen (r : ℝ) : Continuous (fun u : ℝ => (x : ℂ) + (r : ℂ) * I - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  have hk (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : 0 < r) :
      Continuous (fun u : ℝ => (f u : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) :=
    (Complex.continuous_ofReal.comp hf).div (hDen r) (hn r hr)
  have hψeq (r : ℝ) (hr : 0 < r) (u : ℝ) :
      ψ r u = ((c u : ℂ) * A r + τ u) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [eq_div_iff (hn r hr u), mul_comm]
    exact hψ r hr u
  have hcψ (r : ℝ) (hr : 0 < r) : (∫ u in a..b, (c u : ℂ) * ψ r u) =
      A r * (∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) +
        ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hk (fun u => c u ^ 2) (hc.pow 2) r hr).intervalIntegrable a b).const_mul (A r))
      ((hk (fun u => c u * τ u) (hc.mul hτ) r hr).intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hψeq r hr u]
    push_cast
    ring
  have hτψ (r : ℝ) (hr : 0 < r) : (∫ u in a..b, (τ u : ℂ) * ψ r u) =
      A r * (∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) +
        ∫ u in a..b, ((τ u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hk (fun u => c u * τ u) (hc.mul hτ) r hr).intervalIntegrable a b).const_mul (A r))
      ((hk (fun u => τ u ^ 2) (hτ.pow 2) r hr).intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hψeq r hr u]
    push_cast
    ring
  have hGcc := fano_band_boundary a b x L (fun u => c u ^ 2) ha hb (hc.pow 2) hL hscc
  have hGct := fano_band_boundary a b x L (fun u => c u * τ u) ha hb (hc.mul hτ) hL hsct
  have hGtt := fano_band_boundary a b x L (fun u => τ u ^ 2) ha hb (hτ.pow 2) hL hstt
  set Δct := fanoBandShift a b x (fun u => c u * τ u) with hΔct
  set Δtt := fanoBandShift a b x (fun u => τ u ^ 2) with hΔtt
  have hz : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hcz : Continuous (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h := (hcz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  set den0 : ℂ := (x : ℂ) - E - ((Δ : ℂ) - ((Real.pi * c x ^ 2 : ℝ) : ℂ) * I) with hden0def
  set N0 : ℂ := (d : ℂ) + ((Δct : ℂ) - ((Real.pi * (c x * τ x) : ℝ) : ℂ) * I) with hN0def
  set T0 : ℂ := (Δtt : ℂ) - ((Real.pi * τ x ^ 2 : ℝ) : ℂ) * I with hT0def
  have hden : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I - E -
      ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) (𝓝[>] 0)
      (𝓝 den0) := (hz.sub_const _).sub hGcc
  have hΓ : 0 < Γ := mul_pos Real.pi_pos (sq_pos_of_ne_zero hcx)
  have hden0 : den0 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [hden0def, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
      Complex.zero_im] at him
    have : Γ = 0 := by simp only [Γ]; linarith
    exact hΓ.ne' this
  have hN : Tendsto (fun r : ℝ => (d : ℂ) +
      ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) (𝓝[>] 0)
      (𝓝 N0) := tendsto_const_nhds.add hGct
  have hF := ((hN.pow 2).div hden hden0).add hGtt
  have hEv : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
      ((d : ℂ) + ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) ^ 2 /
          ((x : ℂ) + (r : ℂ) * I - E -
            ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) +
        (∫ u in a..b, ((τ u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) =
      (d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u := by
    filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hden0] with r (hr : 0 < r) hne
    have h1 := hd r hr
    rw [hcψ r hr] at h1
    rw [hτψ r hr]
    have hA : A r = ((d : ℂ) +
        ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) /
        ((x : ℂ) + (r : ℂ) * I - E -
          ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) := by
      rw [eq_div_iff hne]
      linear_combination h1
    rw [hA]
    field_simp
    ring
  have hlim := hF.congr' hEv
  have hIm := ((Complex.continuous_im.tendsto _).comp hlim).neg
  have hval : -((N0 ^ 2 / den0 + T0).im) =
      Real.pi * τ x ^ 2 * ((q + ε) ^ 2 / (1 + ε ^ 2)) := by
    have hκ : Real.pi * c x * τ x ≠ 0 :=
      mul_ne_zero (mul_ne_zero Real.pi_ne_zero hcx) hτx
    have hform : N0 ^ 2 / den0 + T0 =
        (((d + Δct : ℝ) : ℂ) - ((Real.pi * c x * τ x : ℝ) : ℂ) * I) ^ 2 /
            (((x - E - Δ : ℝ) : ℂ) + (Γ : ℂ) * I) +
          ((Δtt : ℂ) - ((Real.pi * τ x ^ 2 : ℝ) : ℂ) * I) := by
      simp only [hN0def, hden0def, hT0def, Γ]
      push_cast
      ring_nf
    rw [hform]
    exact fgd_profile_value (d + Δct) (Real.pi * c x * τ x) (x - E - Δ) Γ Δtt
      (Real.pi * τ x ^ 2) hΓ hκ (by simp only [Γ]; ring)
  rw [← hval]
  exact hIm

/-- Existence of the driven solutions together with their Fano absorption limit. -/
theorem fano_general_drive_band_profile (a b E d x L : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |c u ^ 2 - c x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |c u * τ u - c x * τ x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |τ u ^ 2 - τ x ^ 2| ≤ L * |x - u|) :
    let Δ := fanoBandShift a b x (fun u => c u ^ 2)
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => c u * τ u)) / (Real.pi * c x * τ x)
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
        (𝓝[>] 0) (𝓝 (Real.pi * τ x ^ 2 * ((q + ε) ^ 2 / (1 + ε ^ 2)))) := by
  intro Δ Γ ε q
  have hsolution (r : ℝ) (hr : 0 < r) := fano_general_drive_exists a b E d c τ (ha.trans hb).le
    hc hτ ((x : ℂ) + (r : ℂ) * I) (by simpa using hr)
  classical
  let A (r : ℝ) : ℂ := if hr : 0 < r then (hsolution r hr).choose else 0
  let ψ (r : ℝ) : ℝ → ℂ := if hr : 0 < r then (hsolution r hr).choose_spec.choose else 0
  have hspec (r : ℝ) (hr : 0 < r) : Continuous (ψ r) ∧
      ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
      ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u := by
    simp only [A, ψ, dif_pos hr]
    exact (hsolution r hr).choose_spec.choose_spec
  refine ⟨A, ψ, hspec, ?_⟩
  exact fano_general_drive_profile a b E d x L c τ A ψ ha hb hc hτ hcx hτx hL hscc hsct hstt
    (fun r hr => (hspec r hr).2.1) (fun r hr => (hspec r hr).2.2)

end Coelestis.AMOPhysics
