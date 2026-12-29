import Coelestis.Plasma.LandauCutoffEstimate

import LandauDamping.Limit.Existence.Barrier.Gronwall

/-!
# Cutoff exhaustion and Grönwall for the periodic Vlasov difference (PL-16)

The nonlinear difference estimate is integrated in time for each compactly supported
velocity cutoff. Dominated convergence removes the cutoff before applying integral
Grönwall to the weighted phase-space difference. The force and velocity-slice inputs
are squared norm bounds, with no assumed derivative inequality for the difference.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter
open scoped Topology

/-- Under uniform force and velocity-slice estimates, two classical periodic
Vlasov solutions obey the weighted squared-difference stability bound
on the comparison horizon. -/
theorem landauDifference_energy_le {d : ℕ}
    (f g : ℝ → VlasovPhaseSpace d → ℝ)
    (E F : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (w : ℕ → (Fin d → ℝ) → ℝ) (omega : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hE : ∀ s, Continuous (E s)) (hF : ∀ s, Continuous (F s))
    (hw : ∀ n, ContDiff ℝ 1 (w n))
    (hOmega : Continuous omega) (hOmegaNonneg : ∀ v, 0 ≤ omega v)
    (hPerF : ∀ s x v i, f s (x + Pi.single i 1, v) = f s (x, v))
    (hPerG : ∀ s x v i, g s (x + Pi.single i 1, v) = g s (x, v))
    (hSupp : ∀ n, ∃ R : ℝ, ∀ v, R < ‖v‖ → w n v = 0)
    (hCut : ∀ n v, 0 ≤ w n v ∧ w n v ≤ omega v ^ 2)
    (hCutLimit : ∀ v, Tendsto (fun n => w n v) atTop (𝓝 (omega v ^ 2)))
    {T A B D : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hPdeF : ∀ t ∈ Set.Ioo 0 T, ∀ z,
      fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hPdeG : ∀ t ∈ Set.Ioo 0 T, ∀ z,
      fderiv ℝ (Function.uncurry g) (t, z) (1, (z.2, F t z.1)) = 0)
    (hCutDeriv : ∀ n t, t ∈ Set.Ioo 0 T → ∀ x v,
      ‖fderiv ℝ (w n) v (E t x)‖ ≤ A * omega v ^ 2) :
    let Y (t : ℝ) := ∫ z, (omega z.2 * |g t z - f t z|) ^ 2 ∂(vlasovTorusMeasure d)
    (∀ t ∈ Set.Icc 0 T, Integrable (fun z => (omega z.2 * |g t z - f t z|) ^ 2)
      (vlasovTorusMeasure d)) →
    ContinuousOn Y (Set.Icc 0 T) →
    (∀ t ∈ Set.Ioo 0 T, (∫ x in vlasovCell d, ‖E t x - F t x‖ ^ 2) ≤ B * Y t) →
    (∀ t ∈ Set.Ioo 0 T, ∀ x,
      Integrable (fun v => (omega v * ‖fderiv ℝ (fun v' => g t (x, v')) v‖) ^ 2) volume ∧
      (∫ v, (omega v * ‖fderiv ℝ (fun v' => g t (x, v')) v‖) ^ 2) ≤ D) →
    ∀ t ∈ Set.Icc 0 T, Y t ≤ Y 0 * Real.exp ((A + 2 * Real.sqrt (D * B)) * T) := by
  intro Y hYInt hYC hField hSlice
  let mu := vlasovTorusMeasure d
  let Q (n : ℕ) (t : ℝ) (z : VlasovPhaseSpace d) := w n z.2 * (g t z - f t z) ^ 2
  let Ycut (n : ℕ) (t : ℝ) := ∫ z, Q n t z ∂mu
  let C := A + 2 * Real.sqrt (D * B)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hYnonneg (t : ℝ) : 0 ≤ Y t := integral_nonneg fun _ => sq_nonneg _
  have hQDiff (n : ℕ) : ContDiff ℝ 1 (Function.uncurry (Q n)) :=
    ((hw n).comp (contDiff_snd.comp contDiff_snd)).mul ((hg.sub hf).pow 2)
  have hQBound (n : ℕ) (t : ℝ) (z : VlasovPhaseSpace d) :
      ‖Q n t z‖ ≤ (omega z.2 * |g t z - f t z|) ^ 2 := by
    rw [Real.norm_of_nonneg (mul_nonneg (hCut n z.2).1 (sq_nonneg _))]
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (hCut n z.2).2 (sq_nonneg _)
  have hInitialLe (n : ℕ) : Ycut n 0 ≤ Y 0 := by
    have hI := hYInt 0 ⟨le_rfl, hT⟩
    have hQc0 := ((hQDiff n).continuous.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
      (μ := mu)
    exact integral_mono (hI.mono' hQc0 (ae_of_all _ (hQBound n 0))) hI
      (fun z => (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hQBound n 0 z)))
  have hQc (n : ℕ) : Continuous (Ycut n) := by
    apply continuous_iff_continuousAt.2
    intro s
    refine (vlasov_torus_integral_hasDerivAt (Q n) E (hQDiff n) hE
      (fun t x v i => by simp only [Q, hPerF, hPerG]) ?_ s).continuousAt
    intro t₀
    obtain ⟨R, hR⟩ := hSupp n
    exact ⟨R, fun t _ x v hv => by simp [Q, hR v hv]⟩
  let clamp (t : ℝ) := max 0 (min T t)
  have hClampC : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hClampIn (t : ℝ) : clamp t ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hClampEq (t : ℝ) (ht : t ∈ Set.Icc 0 T) : clamp t = t := by
    change max 0 (min T t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let y (t : ℝ) := C * Y (clamp t)
  have hyC : Continuous y := continuous_const.mul (hYC.comp_continuous hClampC hClampIn)
  let P (t : ℝ) := ∫ s in (0 : ℝ)..t, y s
  have hPderiv (t : ℝ) : HasDerivAt P (y t) t :=
    intervalIntegral.integral_hasDerivAt_right (hyC.intervalIntegrable 0 t)
      hyC.stronglyMeasurable.stronglyMeasurableAtFilter hyC.continuousAt
  have hPC : Continuous P := continuous_iff_continuousAt.2 fun t => (hPderiv t).continuousAt
  have hPzero : P 0 = 0 := by simp [P]
  have hCutDer (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      ∃ Dcut, HasDerivAt (Ycut n) Dcut t ∧ Dcut ≤ C * Y t :=
    landauCutoffDifference_derivative_le f g E F (w n) omega hf hg hE (hw n)
      hOmega hOmegaNonneg hPerF hPerG (hSupp n) t (hPdeF t ht) (hPdeG t ht)
      hA hB hD (hCut n) (hCutDeriv n t ht) (hF t)
      (hYInt t ⟨ht.1.le, ht.2.le⟩) (hField t ht) (hSlice t ht)
  have hAnti (n : ℕ) : AntitoneOn (fun t => Ycut n t - P t) (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact ((hQc n).sub hPC).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨Dcut, hDer, _⟩ := hCutDer n t ht
      exact (hDer.sub (hPderiv t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨Dcut, hDer, hBound⟩ := hCutDer n t ht
      change deriv (Ycut n - P) t ≤ 0
      rw [(hDer.sub (hPderiv t)).deriv]
      change Dcut - C * Y (clamp t) ≤ 0
      rw [hClampEq t ⟨ht.1.le, ht.2.le⟩]
      exact sub_nonpos.mpr hBound
  have hCutLe (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Ycut n t ≤ Y 0 + P t := by
    have h := hAnti n ⟨le_rfl, hT⟩ ht ht.1
    change Ycut n t - P t ≤ Ycut n 0 - P 0 at h
    rw [hPzero, sub_zero] at h
    linarith [hInitialLe n]
  have hTendsto (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Tendsto (fun n => Ycut n t) atTop (𝓝 (Y t)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => (omega z.2 * |g t z - f t z|) ^ 2)
    · intro n
      exact ((hQDiff n).continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    · exact hYInt t ht
    · intro n
      exact ae_of_all _ (hQBound n t)
    · refine ae_of_all _ fun z => ?_
      have hLim := (hCutLimit z.2).mul (tendsto_const_nhds (x := (g t z - f t z) ^ 2))
      simpa only [Q, mul_pow, sq_abs] using hLim
  have hYle (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Y t ≤ Y 0 + ∫ s in (0 : ℝ)..t, (0 + C * Y s) := by
    have hL := le_of_tendsto (hTendsto t ht) (Eventually.of_forall fun n => hCutLe n t ht)
    refine hL.trans_eq ?_
    simp only [P, y, zero_add]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [hClampEq s (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT) ht hs)]
  intro t ht
  have hG := LandauDamping.Limit.le_mul_exp_of_integral_le (le_refl (0 : ℝ)) hC (hYnonneg 0) hT hYC
    (fun s _ => hYnonneg s) hYle t ht
  simpa only [zero_mul, add_zero, C] using hG

end Coelestis.Plasma
