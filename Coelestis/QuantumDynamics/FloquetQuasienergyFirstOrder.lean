import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# QD-40 · First-order perturbation of a Floquet quasienergy (Hellmann–Feynman form)

Theory. For a Hamiltonian `H(t) + g V(t)` with period `T`, a Floquet solution has the form
`ψ_g(t) = exp(-i ε_g t) u_g(t)` with a `T`-periodic Floquet mode `u_g` and real quasienergy
`ε_g` (units with ℏ = 1). Equivalently `u_g` solves the quasienergy eigenvalue equation
`(H(t) + g V(t) - i ∂ₜ) u_g = ε_g u_g` with `u_g(T) = u_g(0)`, so `ψ_g(0)` is an eigenvector of
the one-period propagator with eigenvalue `exp(-i ε_g T)`. The first-order result is the
Hellmann–Feynman theorem for quasienergies: the derivative of the quasienergy at `g = 0` is
the time average over one period of the expectation of `V(t)` in the unperturbed mode,
`dε/dg (0) = T⁻¹ ∫₀ᵀ ⟨u₀(t), V(t) u₀(t)⟩ dt`.

Setting and assumptions, each an explicit hypothesis of `floquet_quasienergy_hasDerivAt`:
* a complex inner-product space `E` and bounded operators `H t, V t : E →L[ℂ] E`
  (the intended case is a finite-dimensional state space; finite dimension is not used);
* `hT`: the period `T` is positive;
* `hVcont`: `t ↦ V t` is continuous in operator norm;
* `hHerm`: every unperturbed `H t` is Hermitian (symmetric);
* `hCont`: the family of modes `(g, t) ↦ u g t` is jointly continuous;
* `hBranch`: for every coupling `g` near `0`, `u g` solves the Floquet-mode equation
  `u_g'(t) = -i (H(t) u_g(t) + g V(t) u_g(t) - ε_g u_g(t))` for all `t` and is periodic,
  `u g T = u g 0`; the quasienergies `ε g` are real;
* `hNorm`: the unperturbed mode is normalized, `‖u 0 t‖ = 1` for all `t`.

Only the one-period boundary condition `u g T = u g 0` is used, so periodicity of `H` and `V`
is not imposed as a hypothesis; in the Floquet setting `H(t + T) = H(t)` and `V(t + T) = V(t)`.
Hermiticity of `V` is not needed: the quasienergies are assumed real, and the formula takes the
real part of the time-averaged expectation, which equals it when `V` is Hermitian.

Version: exact finite-difference (Güttinger-style) proof of the first-order formula. The
existence and continuity of the quasienergy branch are inputs, as in the time-independent
Hellmann–Feynman theorem; differentiability of the mode in `g` is not assumed.

Proof sketch. Integrating `d/dt ⟨u₀, u_g⟩` over one period and using periodicity and the
symmetry of `H(t)` gives the exact identity
`g ∫₀ᵀ ⟨u₀, V u_g⟩ = (ε_g - ε₀) ∫₀ᵀ ⟨u₀, u_g⟩`. Joint continuity makes both integrals
continuous in `g`; the second tends to `T ≠ 0`. Dividing by `g` and letting `g → 0` gives the
slope limit.

Not covered: existence of a quasienergy branch (for example from a nondegenerate Floquet
multiplier), degenerate quasienergies, the Floquet theorem itself, second- and higher-order
corrections including the `2n + 1` rule, the infinite-dimensional Sambe-space formulation,
unbounded Hamiltonians, and the relation to the propagator of QD-01 (the hypotheses are stated
on Floquet modes, not on the propagator).

Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open Filter Topology

/-- Exact overlap identity between an unperturbed Floquet mode `v` (quasienergy `ε₀`) and a
perturbed one `w` (coupling `g`, quasienergy `ε₁`): integrating `d/dt ⟨v, w⟩` over one
period gives `g ∫ ⟨v, V w⟩ = (ε₁ - ε₀) ∫ ⟨v, w⟩`. -/
private lemma floquet_mode_overlap_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} {H V : ℝ → E →L[ℂ] E} (hVcont : Continuous V)
    (hHerm : ∀ t, (H t).toLinearMap.IsSymmetric)
    {v w : ℝ → E} {ε₀ ε₁ g : ℝ}
    (hv : ∀ t, HasDerivAt v (-(Complex.I • (H t (v t) - (ε₀ : ℂ) • v t))) t)
    (hw : ∀ t, HasDerivAt w
      (-(Complex.I • (H t (w t) + (g : ℂ) • V t (w t) - (ε₁ : ℂ) • w t))) t)
    (hvT : v T = v 0) (hwT : w T = w 0) :
    (g : ℂ) * (∫ t in (0 : ℝ)..T, inner ℂ (v t) (V t (w t))) =
      ((ε₁ : ℂ) - ε₀) * ∫ t in (0 : ℝ)..T, inner ℂ (v t) (w t) := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have h1 : Continuous fun t => inner ℂ (v t) (V t (w t)) :=
    Continuous.inner (𝕜 := ℂ) hvc (hVcont.clm_apply hwc)
  have h2 : Continuous fun t => inner ℂ (v t) (w t) :=
    Continuous.inner (𝕜 := ℂ) hvc hwc
  have hderiv : ∀ t, HasDerivAt (fun s => inner ℂ (v s) (w s))
      (-Complex.I * ((g : ℂ) * inner ℂ (v t) (V t (w t)) -
        ((ε₁ : ℂ) - ε₀) * inner ℂ (v t) (w t))) t := by
    intro t
    refine ((hv t).inner ℂ (hw t)).congr_deriv ?_
    have hsym : inner ℂ (H t (v t)) (w t) = inner ℂ (v t) (H t (w t)) :=
      hHerm t (v t) (w t)
    simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
      inner_add_right, inner_sub_left, inner_sub_right, Complex.conj_I, Complex.conj_ofReal,
      hsym]
    ring
  have hint : IntervalIntegrable (fun t => -Complex.I * ((g : ℂ) * inner ℂ (v t) (V t (w t)) -
      ((ε₁ : ℂ) - ε₀) * inner ℂ (v t) (w t))) MeasureTheory.volume 0 T :=
    (continuous_const.mul ((continuous_const.mul h1).sub (continuous_const.mul h2))).intervalIntegrable
      0 T
  have hi1 : IntervalIntegrable (fun t => (g : ℂ) * inner ℂ (v t) (V t (w t)))
      MeasureTheory.volume 0 T :=
    (continuous_const.mul h1).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun t => ((ε₁ : ℂ) - ε₀) * inner ℂ (v t) (w t))
      MeasureTheory.volume 0 T :=
    (continuous_const.mul h2).intervalIntegrable 0 T
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint
  have hFTC : (∫ t in (0 : ℝ)..T, -Complex.I * ((g : ℂ) * inner ℂ (v t) (V t (w t)) -
      ((ε₁ : ℂ) - ε₀) * inner ℂ (v t) (w t))) =
      inner ℂ (v T) (w T) - inner ℂ (v 0) (w 0) := h
  rw [hvT, hwT, sub_self, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hFTC
  have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFTC).resolve_left hI)

/-- **Hellmann–Feynman theorem for Floquet quasienergies.** For a continuous branch of
normalized Floquet modes `u g` with real quasienergies `ε g` of `H(t) + g V(t)`, the
quasienergy is differentiable at `g = 0` with derivative equal to the one-period time average
of `⟨u₀(t), V(t) u₀(t)⟩`. -/
theorem floquet_quasienergy_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} (hT : 0 < T)
    (H V : ℝ → E →L[ℂ] E) (hVcont : Continuous V)
    (hHerm : ∀ t, (H t).toLinearMap.IsSymmetric)
    (ε : ℝ → ℝ) (u : ℝ → ℝ → E) (hCont : Continuous (Function.uncurry u))
    (hBranch : ∀ᶠ g in 𝓝 (0 : ℝ),
      (∀ t, HasDerivAt (u g)
        (-(Complex.I • (H t (u g t) + (g : ℂ) • V t (u g t) - (ε g : ℂ) • u g t))) t) ∧
      u g T = u g 0)
    (hNorm : ∀ t, ‖u 0 t‖ = 1) :
    HasDerivAt ε
      (T⁻¹ * (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u 0 t))).re) 0 := by
  obtain ⟨hMode0, hPer0⟩ := hBranch.self_of_nhds
  have hv : ∀ t, HasDerivAt (u 0) (-(Complex.I • (H t (u 0 t) - (ε 0 : ℂ) • u 0 t))) t := by
    intro t
    refine (hMode0 t).congr_deriv ?_
    rw [Complex.ofReal_zero, zero_smul, add_zero]
  have hKey : ∀ᶠ g : ℝ in 𝓝 (0 : ℝ),
      (g : ℂ) * (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t))) =
        ((ε g : ℂ) - ε 0) * ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t) :=
    hBranch.mono fun g hg => floquet_mode_overlap_identity hVcont hHerm hv hg.1 hPer0 hg.2
  -- Continuity in the coupling of the two overlap integrals.
  have hvc : Continuous (u 0) := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hu2 : Continuous fun p : ℝ × ℝ => u p.1 p.2 := hCont
  have hu0 : Continuous fun p : ℝ × ℝ => u 0 p.2 := by
    have h := hvc.comp (continuous_snd (X := ℝ) (Y := ℝ))
    exact h
  have hAc : Continuous fun g : ℝ => ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t) := by
    have hF : Continuous fun p : ℝ × ℝ => inner ℂ (u 0 p.2) (u p.1 p.2) :=
      Continuous.inner (𝕜 := ℂ) hu0 hu2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (f := fun g t => inner ℂ (u 0 t) (u g t)) hF 0 T
  have hBc : Continuous fun g : ℝ => ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t)) := by
    have hVs := hVcont.comp (continuous_snd (X := ℝ) (Y := ℝ))
    have hF : Continuous fun p : ℝ × ℝ => inner ℂ (u 0 p.2) (V p.2 (u p.1 p.2)) :=
      Continuous.inner (𝕜 := ℂ) hu0 (hVs.clm_apply hu2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (f := fun g t => inner ℂ (u 0 t) (V t (u g t))) hF 0 T
  -- The unperturbed overlap integral equals the period.
  have hA0 : (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u 0 t)) = (T : ℂ) := by
    have h1 : ∀ t, inner ℂ (u 0 t) (u 0 t) = (1 : ℂ) := by
      intro t
      rw [inner_self_eq_norm_sq_to_K, hNorm t]
      norm_num
    simp only [h1]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hA0ne : (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u 0 t)) ≠ 0 := by
    rw [hA0]
    exact hTne
  have hA : Tendsto (fun g : ℝ => ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t)) (𝓝 0)
      (𝓝 (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u 0 t))) := hAc.tendsto 0
  rw [hA0] at hA
  have hB : Tendsto (fun g : ℝ => ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t))) (𝓝 0)
      (𝓝 (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u 0 t)))) := hBc.tendsto 0
  have hRe : Tendsto (fun g : ℝ => ((∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t))) /
      ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t)).re) (𝓝 0)
      (𝓝 ((∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u 0 t))) / (T : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp (hB.div hA hTne)
  have hval : ((∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u 0 t))) / (T : ℂ)).re =
      T⁻¹ * (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u 0 t))).re := by
    rw [Complex.div_ofReal_re, inv_mul_eq_div]
  rw [hval] at hRe
  -- Away from `g = 0` the slope equals the ratio of the two overlap integrals.
  have hAne : ∀ᶠ g in 𝓝 (0 : ℝ), (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t)) ≠ 0 :=
    hAc.continuousAt.eventually_ne hA0ne
  have hEq : ∀ᶠ g in 𝓝[≠] (0 : ℝ),
      ((∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t))) /
        ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t)).re = slope ε 0 g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hAne.and hKey),
      self_mem_nhdsWithin] with g hg hg0
    obtain ⟨hAg, hK⟩ := hg
    have hg0' : g ≠ 0 := Set.mem_compl_singleton_iff.mp hg0
    have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0'
    have hdiv : (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t))) /
        (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t)) = (((ε g - ε 0) / g : ℝ) : ℂ) := by
      rw [div_eq_iff hAg]
      calc (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t)))
          = (g : ℂ)⁻¹ * ((g : ℂ) * ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u g t))) :=
            (inv_mul_cancel_left₀ hgC _).symm
        _ = (g : ℂ)⁻¹ * (((ε g : ℂ) - ε 0) * ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t)) := by
            rw [hK]
        _ = (((ε g - ε 0) / g : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (u g t) := by
            push_cast
            ring
    rw [hdiv, Complex.ofReal_re, slope_def_field, sub_zero]
  rw [hasDerivAt_iff_tendsto_slope]
  exact Tendsto.congr' hEq (hRe.mono_left nhdsWithin_le_nhds)

end Coelestis.QuantumDynamics
