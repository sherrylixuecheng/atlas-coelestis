import Coelestis.Elasticity.PeierlsSampledMisfit

/-!
# EA-10 · Matched Peierls–Nabarro core and lattice stress

A sinusoidal misfit energy density of amplitude `K b² / (4πw)` has
traction amplitude `K b / (2w)`, which matches the principal-value
elastic traction on the arctangent core. Freezing that continuum core and
sampling the misfit at spacing `b` gives the lattice energy per unit
line length with quadrature weight `b`. Dividing its offset derivative by
the Burgers magnitude gives the holding stress. For `q = exp(-2πw/b) ≤ 1/2`,
the supremum of its magnitude lies between `π K q / 2` and `32π K q`.
The lower bound uses the stress at a quarter of the lattice period.

The elastic coefficient `K` multiplies `∫ (ρ(y) − ρ(x))/(x − y) dy` with no `1/(2π)`:
it absorbs the textbook factor, so `K = K_std/(2π)` (for an edge dislocation
`K = μ/(2π(1−ν))`, for a screw `K = μ/(2π)`). The width `w` is a free parameter, not
tied to the interplanar spacing. Read with `K_std`, the bounds are
`q K_std/4 ≤ σ_P ≤ 16 q K_std`.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- Amplitude of the sinusoidal potential of the matched continuum core. -/
noncomputable def pnMatchedAmplitude (b w K : ℝ) : ℝ :=
  K * b ^ 2 / (4 * Real.pi * w)

/-- The misfit potential before evaluation on a particular disregistry. -/
noncomputable def pnSinusoidalPotential (b U u : ℝ) : ℝ :=
  U * (1 - Real.cos (2 * Real.pi / b * u))

/-- Holding stress is the derivative of the weighted sampled energy divided
by the Burgers magnitude. -/
noncomputable def pnMatchedStress (b w K x : ℝ) : ℝ :=
  deriv (fun y => b * pnSampledMisfit b w (pnMatchedAmplitude b w K) y) x / b

/-- Maximum holding stress in the fixed-core sampling model. -/
noncomputable def pnPeierlsStress (b w K : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ => |pnMatchedStress b w K x|)

/-- The derivative of the same potential used for lattice sampling
balances the continuum elastic traction at the arctangent disregistry. -/
theorem pn_matched_continuum_balance (b w K x : ℝ) (hb : 0 < b) (hw : 0 < w) :
    Tendsto (fun R => K * pnCutoffTraction b w x R) atTop
      (𝓝 (-deriv (pnSinusoidalPotential b (pnMatchedAmplitude b w K))
        (pnDisregistry b w x))) := by
  let u := pnDisregistry b w x
  let k := 2 * Real.pi / b
  let U := pnMatchedAmplitude b w K
  have hd : HasDerivAt (pnSinusoidalPotential b U) (U * (k * Real.sin (k * u))) u := by
    unfold pnSinusoidalPotential
    have hc := ((hasDerivAt_id u).const_mul k).cos
    convert ((hc.const_sub 1).const_mul U) using 1 <;>
      simp only [id_eq, mul_one] <;> ring
  rw [hd.deriv]
  have hAmplitude : U * k = K * b / (2 * w) := by
    dsimp [U, k, pnMatchedAmplitude]
    field_simp [hb.ne', hw.ne', Real.pi_ne_zero] <;> ring
  have hPhase : k * u = 2 * Real.pi * pnDisregistry b w x / b := by
    dsimp [k, u]
    ring
  rw [← mul_assoc, hAmplitude, hPhase, ← neg_mul]
  exact pnArctan_force_balance b w K x hb hw

private theorem pn_matched_profile (b w K : ℝ) (hb : 0 < b) (hw : 0 < w) :
    pnSampledMisfit b w (pnMatchedAmplitude b w K) =
      fun x => (K * b / 2 * (1 - pnSamplingRatio b w ^ 2)) /
        pnSamplingDenom (pnSamplingRatio b w) (2 * Real.pi / b) x := by
  have hAmplitude : 2 * Real.pi * (w / b) * pnMatchedAmplitude b w K = K * b / 2 := by
    unfold pnMatchedAmplitude
    field_simp [hb.ne', hw.ne', Real.pi_ne_zero] <;> ring
  funext x
  rw [pn_sampled_misfit_profile b w _ x hb hw, hAmplitude]

/-- A nonzero stress of order `q` occurs already at quarter spacing,
and the stress at every offset is bounded by a multiple of `q`. -/
theorem pn_matched_stress_two_sided (b w K : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hK : 0 < K) (hq : pnSamplingRatio b w ≤ 1 / 2) :
    Real.pi * K * pnSamplingRatio b w / 2 ≤ |pnMatchedStress b w K (b / 4)| ∧
      ∀ x : ℝ, |pnMatchedStress b w K x| ≤ 32 * Real.pi * K * pnSamplingRatio b w := by
  let q := pnSamplingRatio b w
  let k := 2 * Real.pi / b
  let A := K * b / 2
  let f : ℝ → ℝ := fun x => A * (1 - q ^ 2) / pnSamplingDenom q k x
  have hf : pnSampledMisfit b w (pnMatchedAmplitude b w K) = f :=
    pn_matched_profile b w K hb hw
  have hStress (x σ : ℝ) (hd : HasDerivAt f σ x) : pnMatchedStress b w K x = σ := by
    unfold pnMatchedStress
    rw [hf, (hd.const_mul b).deriv]
    exact mul_div_cancel_left₀ σ hb.ne'
  constructor
  · let x := b / 4
    have hx : k * x = Real.pi / 2 := by
      dsimp [k, x]
      field_simp [hb.ne'] <;> ring
    have hden : pnSamplingDenom q k x = 1 + q ^ 2 := by
      simp [pnSamplingDenom, hx, Real.cos_pi_div_two]
    have hd : HasDerivAt (pnSamplingDenom q k) (2 * q * k) x := by
      unfold pnSamplingDenom
      have hc := ((hasDerivAt_id x).const_mul k).cos
      convert ((hc.const_mul (2 * q)).const_sub 1).add_const (q ^ 2) using 1 <;>
        simp only [id_eq, mul_one, hx, Real.sin_pi_div_two] <;> ring
    have hden0 : pnSamplingDenom q k x ≠ 0 := by rw [hden]; positivity
    let S := Real.pi * K * q
    have hd' : HasDerivAt f (-(2 * S * (1 - q ^ 2)) / (1 + q ^ 2) ^ 2) x := by
      convert (hasDerivAt_const x (A * (1 - q ^ 2))).div hd hden0 using 1
      rw [hden]
      dsimp [A, S, k]
      field_simp [hb.ne', show 1 + q ^ 2 ≠ 0 by positivity] <;> ring
    have hqpos : 0 < q := Real.exp_pos _
    have hhalf : q ≤ 1 / 2 := hq
    have hs : 0 < S := by dsimp [S]; positivity
    have hq2 : q ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ 1 / 2 + q by positivity)]
    have h1 : 0 ≤ 1 - q ^ 2 := by linarith
    change S / 2 ≤ |pnMatchedStress b w K x|
    rw [hStress x _ hd', abs_div, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 * S * (1 - q ^ 2)),
      abs_of_nonneg (sq_nonneg (1 + q ^ 2))]
    apply (le_div_iff₀ (by positivity : 0 < (1 + q ^ 2) ^ 2)).mpr
    have hsq : (1 + q ^ 2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      S / 2 * (1 + q ^ 2) ^ 2 ≤ S / 2 * (5 / 4 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ 2 * S * (1 - q ^ 2) := by
        nlinarith [mul_nonneg hs.le (show 0 ≤ 1 / 4 - q ^ 2 by linarith)]
  · intro x
    obtain ⟨σ, hd, hσ⟩ := pn_sampled_stress_bound b w A x hb hq
    rw [hStress x σ hd]
    rw [abs_of_pos (show 0 < A by dsimp [A]; positivity)] at hσ
    have hCoeff : 32 * A * k * q = 32 * Real.pi * K * q := by
      dsimp [A, k]
      field_simp [hb.ne'] <;> ring
    exact hσ.trans_eq hCoeff

/-- The fixed-core Peierls stress has the exponential scale of the
first reciprocal-lattice harmonic. -/
theorem pn_peierls_stress_exponential (b w K : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hK : 0 < K) (hq : pnSamplingRatio b w ≤ 1 / 2) :
    Real.pi * K * pnSamplingRatio b w / 2 ≤ pnPeierlsStress b w K ∧
      pnPeierlsStress b w K ≤ 32 * Real.pi * K * pnSamplingRatio b w := by
  obtain ⟨hQuarter, hBound⟩ := pn_matched_stress_two_sided b w K hb hw hK hq
  have hbdd : BddAbove (Set.range fun x : ℝ => |pnMatchedStress b w K x|) := by
    exact ⟨_, by rintro _ ⟨x, rfl⟩; exact hBound x⟩
  unfold pnPeierlsStress
  refine ⟨hQuarter.trans (le_csSup hbdd ⟨b / 4, rfl⟩), ?_⟩
  exact csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hBound x)

end Coelestis.Elasticity
