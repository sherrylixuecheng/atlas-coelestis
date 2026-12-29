import Coelestis.SolidElectronic.QuantumStress
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# BS-19 · Overlap derivative in generalized-eigenpair strain stress

A moving nonorthogonal coefficient basis gives the generalized pencil
`H(t) ψ(t) = E(t) S(t) ψ(t)`. Comparing its moving and reference equations
against the reference eigenvector gives the derivative of the real energy
with the correction `−E(t) S'(t)`. The hypothesis is a continuous supplied
eigenvector branch and unit overlap norm at the reference point. Applying
the result to a line in strain space gives the correction in `nmStress`.

This formalizes the overlap component of Pulay stress for a supplied
Hamiltonian and overlap. Construction of a branch, derivatives of
microscopic basis functions and total many-electron stress are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

set_option maxHeartbeats 500000 in
/-- The generalized Hellmann–Feynman derivative with overlap correction, assuming a
continuous branch and normalization in the reference overlap metric. -/
theorem nm_generalized_hellmann_feynman
    (H S : ℝ → E →L[ℂ] E) (Ev : ℝ → ℝ) (ψ : ℝ → E)
    (t : ℝ) (H' S' : E →L[ℂ] E)
    (hH : HasDerivAt H H' t) (hS : HasDerivAt S S' t) (hψ : ContinuousAt ψ t)
    (hSymH : (H t : E →ₗ[ℂ] E).IsSymmetric) (hSymS : (S t : E →ₗ[ℂ] E).IsSymmetric)
    (hNorm : ⟪ψ t, S t (ψ t)⟫_ℂ = 1)
    (hEig : ∀ᶠ s in 𝓝 t, H s (ψ s) = (Ev s : ℂ) • S s (ψ s)) :
    HasDerivAt Ev (⟪ψ t, (H' - (Ev t : ℂ) • S') (ψ t)⟫_ℂ).re t := by
  let D (s : ℝ) := ⟪ψ t, S s (ψ s)⟫_ℂ
  let Q (s : ℝ) := ⟪ψ t, (slope H t s - (Ev t : ℂ) • slope S t s) (ψ s)⟫_ℂ
  have hDen : Tendsto D (𝓝[≠] t) (𝓝 (1 : ℂ)) := by
    have h : ContinuousAt D t :=
      (continuousAt_const (x := t) (y := ψ t)).inner (𝕜 := ℂ) (hS.continuousAt.clm_apply hψ)
    simpa only [D, hNorm] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hψLim : Tendsto ψ (𝓝[≠] t) (𝓝 (ψ t)) := hψ.tendsto.mono_left nhdsWithin_le_nhds
  have hOpLim : Tendsto (fun s => slope H t s - (Ev t : ℂ) • slope S t s) (𝓝[≠] t)
      (𝓝 (H' - (Ev t : ℂ) • S')) :=
    hH.tendsto_slope.sub (tendsto_const_nhds.smul hS.tendsto_slope)
  have hVecLim : Tendsto (fun s => (slope H t s - (Ev t : ℂ) • slope S t s) (ψ s))
      (𝓝[≠] t) (𝓝 ((H' - (Ev t : ℂ) • S') (ψ t))) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).continuous.tendsto _ |>.comp
      (hOpLim.prodMk_nhds hψLim)
  have hNum : Tendsto Q (𝓝[≠] t) (𝓝 ⟪ψ t, (H' - (Ev t : ℂ) • S') (ψ t)⟫_ℂ) :=
    tendsto_const_nhds.inner (𝕜 := ℂ) hVecLim
  have hQuot : Tendsto (fun s => (Q s / D s).re) (𝓝[≠] t)
      (𝓝 (⟪ψ t, (H' - (Ev t : ℂ) • S') (ψ t)⟫_ℂ).re) := by
    have hDiv : Tendsto (fun s => Q s / D s) (𝓝[≠] t)
        (𝓝 (⟪ψ t, (H' - (Ev t : ℂ) • S') (ψ t)⟫_ℂ / 1)) :=
      hNum.div hDen one_ne_zero
    have hRe := (Complex.continuous_re.tendsto _).comp hDiv
    rw [div_one] at hRe
    exact hRe
  refine hasDerivAt_iff_tendsto_slope.mpr (hQuot.congr' ?_)
  filter_upwards [hEig.filter_mono nhdsWithin_le_nhds, hDen.eventually_ne one_ne_zero]
    with s hs hd
  have hHT : ⟪H t (ψ t), ψ s⟫_ℂ = ⟪ψ t, H t (ψ s)⟫_ℂ := hSymH (ψ t) (ψ s)
  have hST : ⟪S t (ψ t), ψ s⟫_ℂ = ⟪ψ t, S t (ψ s)⟫_ℂ := hSymS (ψ t) (ψ s)
  have hRef : ⟪ψ t, H t (ψ s)⟫_ℂ = (Ev t : ℂ) * ⟪ψ t, S t (ψ s)⟫_ℂ := by
    rw [← hHT, hEig.self_of_nhds, inner_smul_left, Complex.conj_ofReal, hST]
  have hNow : ⟪ψ t, H s (ψ s)⟫_ℂ = (Ev s : ℂ) * D s := by
    rw [hs, inner_smul_right]
  have hCross : ⟪ψ t, H s (ψ s) - H t (ψ s) -
      (Ev t : ℂ) • (S s (ψ s) - S t (ψ s))⟫_ℂ = ((Ev s : ℂ) - (Ev t : ℂ)) * D s := by
    simp only [inner_sub_right, inner_smul_right, hNow, hRef]
    dsimp [D]
    ring
  have hAction : (slope H t s - (Ev t : ℂ) • slope S t s) (ψ s) =
      (s - t)⁻¹ • (H s (ψ s) - H t (ψ s) -
        (Ev t : ℂ) • (S s (ψ s) - S t (ψ s))) := by
    simp only [slope_def_module, sub_apply, smul_apply, smul_sub]
    rw [smul_comm (Ev t : ℂ) ((s - t)⁻¹ : ℝ), smul_comm (Ev t : ℂ) ((s - t)⁻¹ : ℝ)]
  have hQ : Q s = (slope Ev t s : ℂ) * D s := by
    dsimp only [Q]
    rw [hAction, ← algebraMap_smul ℂ ((s - t)⁻¹) _, inner_smul_right, hCross]
    have hInv : algebraMap ℝ ℂ ((s - t)⁻¹) = ((s : ℂ) - (t : ℂ))⁻¹ := by
      change (((s - t)⁻¹ : ℝ) : ℂ) = _
      rw [Complex.ofReal_inv, Complex.ofReal_sub]
    rw [hInv]
    simp only [slope_def_field, Complex.ofReal_div, Complex.ofReal_sub]
    ring
  rw [(div_eq_iff hd).2 hQ, Complex.ofReal_re]

/-- The supplied generalized eigenbranch gives the overlapping-basis stress
contracted with an arbitrary strain direction. -/
theorem nm_generalized_pulay_stress
    (H S : NMStrain → E →L[ℂ] E) (Ev : NMStrain → ℝ) (ψ : NMStrain → E)
    (DH DS : NMStrain →L[ℝ] E →L[ℂ] E)
    (hH : HasFDerivAt H DH 0) (hS : HasFDerivAt S DS 0) (hψ : ContinuousAt ψ 0)
    (hSymH : (H 0 : E →ₗ[ℂ] E).IsSymmetric) (hSymS : (S 0 : E →ₗ[ℂ] E).IsSymmetric)
    (hNorm : ⟪ψ 0, S 0 (ψ 0)⟫_ℂ = 1)
    (hEig : ∀ᶠ ε in 𝓝 0, H ε (ψ ε) = (Ev ε : ℂ) • S ε (ψ ε))
    (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω Ev Δ =
      (⟪ψ 0, (DH Δ - (Ev 0 : ℂ) • DS Δ) (ψ 0)⟫_ℂ).re / Ω := by
  have hLine : HasDerivAt (fun t : ℝ => t • Δ) Δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Δ
  have hHD : HasDerivAt (fun t : ℝ => H (t • Δ)) (DH Δ) 0 :=
    hH.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hSD : HasDerivAt (fun t : ℝ => S (t • Δ)) (DS Δ) 0 :=
    hS.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hLineLim : Tendsto (fun t : ℝ => t • Δ) (𝓝 0) (𝓝 0) := by
    simpa using hLine.continuousAt.tendsto
  have hDeriv := nm_generalized_hellmann_feynman (fun t => H (t • Δ)) (fun t => S (t • Δ))
    (fun t : ℝ => Ev (t • Δ)) (fun t : ℝ => ψ (t • Δ)) 0 (DH Δ) (DS Δ) hHD hSD
    (hψ.comp_of_eq hLine.continuousAt (by simp)) (by simpa using hSymH) (by simpa using hSymS)
    (by simpa using hNorm) (hLineLim.eventually hEig)
  simpa only [nmStress, zero_smul] using congrArg (fun r : ℝ => r / Ω) hDeriv.deriv

end Coelestis.SolidElectronic
