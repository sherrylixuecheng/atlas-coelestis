import Coelestis.Plasma.LandauCutoffGronwall
import Coelestis.Plasma.LandauTimeLocalization

/-!
# Closing the Vlasov cutoff energy at the time endpoints (PL-16)

The physical solutions are jointly classical on the open time interval.
Localize smoothly on each interior compact interval, translate its left
endpoint to zero, and apply the derived cutoff energy estimate.
Continuity of the original energy passes the result to the original
initial and terminal times.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter
open scoped Topology

/-- The interior Vlasov equations and a continuous zero-initial weighted energy
give equality of the two solutions in weighted phase-space energy. -/
theorem landauInteriorDifference_energy_zero {d : ℕ}
    (f g : ℝ → VlasovPhaseSpace d → ℝ)
    (E F : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (w : ℕ → (Fin d → ℝ) → ℝ) (omega : (Fin d → ℝ) → ℝ)
    {T A B D : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (VlasovPhaseSpace d))))
    (hg : ContDiffOn ℝ 1 (Function.uncurry g)
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (VlasovPhaseSpace d))))
    (hE : ∀ s, Continuous (E s)) (hF : ∀ s, Continuous (F s))
    (hw : ∀ n, ContDiff ℝ 1 (w n))
    (hOmega : Continuous omega) (hOmegaNonneg : ∀ v, 0 ≤ omega v)
    (hPerF : ∀ s x v i, f s (x + Pi.single i 1, v) = f s (x, v))
    (hPerG : ∀ s x v i, g s (x + Pi.single i 1, v) = g s (x, v))
    (hSupp : ∀ n, ∃ R : ℝ, ∀ v, R < ‖v‖ → w n v = 0)
    (hCut : ∀ n v, 0 ≤ w n v ∧ w n v ≤ omega v ^ 2)
    (hCutLimit : ∀ v, Tendsto (fun n => w n v) atTop (𝓝 (omega v ^ 2)))
    (hPdeF : ∀ t ∈ Set.Ioo 0 T, ∀ z,
      fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hPdeG : ∀ t ∈ Set.Ioo 0 T, ∀ z,
      fderiv ℝ (Function.uncurry g) (t, z) (1, (z.2, F t z.1)) = 0)
    (hCutDeriv : ∀ n t, t ∈ Set.Ioo 0 T → ∀ x v,
      ‖fderiv ℝ (w n) v (E t x)‖ ≤ A * omega v ^ 2) :
    let Y (t : ℝ) := ∫ z, (omega z.2 * |g t z - f t z|) ^ 2 ∂(vlasovTorusMeasure d)
    (∀ t ∈ Set.Icc 0 T, Integrable (fun z => (omega z.2 * |g t z - f t z|) ^ 2)
      (vlasovTorusMeasure d)) →
    ContinuousOn Y (Set.Icc 0 T) → Y 0 = 0 →
    (∀ t ∈ Set.Ioo 0 T, (∫ x in vlasovCell d, ‖E t x - F t x‖ ^ 2) ≤ B * Y t) →
    (∀ t ∈ Set.Ioo 0 T, ∀ x,
      Integrable (fun v => (omega v * ‖fderiv ℝ (fun v' => g t (x, v')) v‖) ^ 2) volume ∧
      (∫ v, (omega v * ‖fderiv ℝ (fun v' => g t (x, v')) v‖) ^ 2) ≤ D) →
    ∀ t ∈ Set.Icc 0 T, Y t = 0 := by
  intro Y hYInt hYC hY0 hField hSlice
  rcases hT.eq_or_lt with hZero | hPos
  · have hT0 : T = 0 := hZero.symm
    subst T
    intro t ht
    simpa [le_antisymm ht.2 ht.1] using hY0
  let C := A + 2 * Real.sqrt (D * B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hYnn (t : ℝ) : 0 ≤ Y t := integral_nonneg fun _ => sq_nonneg _
  have hGrowth (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
      Y b ≤ Y a * Real.exp (C * T) := by
    obtain ⟨f₀, hf₀C, hf₀, hPerf₀⟩ := landauTime_localize ha hab hb f hf hPerF
    obtain ⟨g₀, hg₀C, hg₀, hPerg₀⟩ := landauTime_localize ha hab hb g hg hPerG
    let P : ℝ × VlasovPhaseSpace d → ℝ × VlasovPhaseSpace d := fun p => (p.1 + a, p.2)
    have hP (p : ℝ × VlasovPhaseSpace d) :
        HasFDerivAt P (ContinuousLinearMap.id ℝ (ℝ × VlasovPhaseSpace d)) p := by
      have heq : P = fun q => q + (a, 0) := by
        funext q
        rcases q with ⟨q₁, q₂⟩
        change (q₁ + a, q₂) = (q₁ + a, q₂ + 0)
        rw [add_zero]
      rw [heq]
      exact (hasFDerivAt_id p).add_const _
    have hPC : ContDiff ℝ 1 P := by
      dsimp only [P]
      fun_prop
    let f₁ (t : ℝ) (z : VlasovPhaseSpace d) := f₀ (t + a) z
    let g₁ (t : ℝ) (z : VlasovPhaseSpace d) := g₀ (t + a) z
    let E₁ (t : ℝ) := E (t + a)
    let F₁ (t : ℝ) := F (t + a)
    have hf₁C : ContDiff ℝ 1 (Function.uncurry f₁) := hf₀C.comp hPC
    have hg₁C : ContDiff ℝ 1 (Function.uncurry g₁) := hg₀C.comp hPC
    have hShift (t : ℝ) (ht : t ∈ Set.Icc 0 (b - a)) : t + a ∈ Set.Icc a b :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hShift' (t : ℝ) (ht : t ∈ Set.Ioo 0 (b - a)) : t + a ∈ Set.Ioo 0 T :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hPdeShift (u u₀ : ℝ → VlasovPhaseSpace d → ℝ)
        (hu₀C : ContDiff ℝ 1 (Function.uncurry u₀))
        (hu₀ : ∀ r ∈ Set.Icc a b, ∀ z, Function.uncurry u₀ =ᶠ[𝓝 (r, z)] Function.uncurry u)
        (Q : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
        (hQ : ∀ t ∈ Set.Ioo 0 T, ∀ z,
          fderiv ℝ (Function.uncurry u) (t, z) (1, (z.2, Q t z.1)) = 0)
        (t : ℝ) (ht : t ∈ Set.Ioo 0 (b - a)) (z : VlasovPhaseSpace d) :
        fderiv ℝ (Function.uncurry (fun s z => u₀ (s + a) z)) (t, z)
          (1, (z.2, Q (t + a) z.1)) = 0 := by
      have hder := ((hu₀C.differentiable one_ne_zero) (P (t, z))).hasFDerivAt.comp
        (t, z) (hP (t, z))
      change fderiv ℝ (Function.uncurry u₀ ∘ P) (t, z) _ = _
      rw [hder.fderiv, ContinuousLinearMap.comp_id]
      change fderiv ℝ (Function.uncurry u₀) (t + a, z) _ = _
      rw [(hu₀ (t + a) (hShift t ⟨ht.1.le, ht.2.le⟩) z).fderiv_eq]
      exact hQ (t + a) (hShift' t ht) z
    have hValues (t : ℝ) (ht : t ∈ Set.Icc 0 (b - a)) :
        f₁ t = f (t + a) ∧ g₁ t = g (t + a) :=
      ⟨funext fun z => (hf₀ (t + a) (hShift t ht) z).eq_of_nhds,
        funext fun z => (hg₀ (t + a) (hShift t ht) z).eq_of_nhds⟩
    have hInput (t : ℝ) (ht : t ∈ Set.Icc 0 (b - a)) : t + a ∈ Set.Icc 0 T :=
      ⟨ha.le.trans (hShift t ht).1, (hShift t ht).2.trans hb.le⟩
    let Y₁ (t : ℝ) :=
      ∫ z, (omega z.2 * |g₁ t z - f₁ t z|) ^ 2 ∂(vlasovTorusMeasure d)
    have hY₁ (t : ℝ) (ht : t ∈ Set.Icc 0 (b - a)) : Y₁ t = Y (t + a) := by
      simp only [Y₁, Y, (hValues t ht).1, (hValues t ht).2]
    have hY₁C : ContinuousOn Y₁ (Set.Icc 0 (b - a)) :=
      (hYC.comp (continuous_id.add continuous_const).continuousOn
        (fun t ht => hInput t ht)).congr (fun t ht => hY₁ t ht)
    have hBdiff : 0 ≤ b - a := sub_nonneg.mpr hab
    have hcmp := landauDifference_energy_le f₁ g₁ E₁ F₁ w omega hf₁C hg₁C
      (fun t => hE (t + a)) (fun t => hF (t + a)) hw hOmega hOmegaNonneg
      (fun t => hPerf₀ (t + a)) (fun t => hPerg₀ (t + a)) hSupp hCut hCutLimit
      hBdiff hA hB hD (hPdeShift f f₀ hf₀C hf₀ E hPdeF) (hPdeShift g g₀ hg₀C hg₀ F hPdeG)
      (fun n t ht => hCutDeriv n (t + a) (hShift' t ht))
      (fun t ht => by
        rw [(hValues t ht).1, (hValues t ht).2]
        exact hYInt (t + a) (hInput t ht))
      hY₁C
      (fun t ht => by
        change (∫ x in vlasovCell d, ‖E (t + a) x - F (t + a) x‖ ^ 2) ≤ B * Y₁ t
        rw [hY₁ t ⟨ht.1.le, ht.2.le⟩]
        exact hField (t + a) (hShift' t ht))
      (fun t ht => by
        rw [(hValues t ⟨ht.1.le, ht.2.le⟩).2]
        exact hSlice (t + a) (hShift' t ht))
      (b - a) ⟨hBdiff, le_rfl⟩
    change Y₁ (b - a) ≤ Y₁ 0 * Real.exp (C * (b - a)) at hcmp
    rw [hY₁ _ ⟨hBdiff, le_rfl⟩, hY₁ _ ⟨le_rfl, hBdiff⟩, sub_add_cancel, zero_add] at hcmp
    exact hcmp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) hC)) (hYnn a))
  have hInt : Set.EqOn Y 0 (Set.Ioo 0 T) := by
    intro b hb
    have hClose : (0 : ℝ) ∈ closure (Set.Ioo 0 b) := by
      rw [closure_Ioo hb.1.ne]
      exact ⟨le_rfl, hb.1.le⟩
    haveI : NeBot (𝓝[Set.Ioo 0 b] (0 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hClose
    have hS : Set.Ioo 0 b ⊆ Set.Icc 0 T := fun _ ha => ⟨ha.1.le, ha.2.le.trans hb.2.le⟩
    have hLim := ((hYC 0 ⟨le_rfl, hT⟩).mono hS).mul_const (Real.exp (C * T))
    have hUpper : Y b ≤ Y 0 * Real.exp (C * T) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by
        filter_upwards [self_mem_nhdsWithin] with a ha using hGrowth a b ha.1 ha.2.le hb.2)
    rw [hY0, zero_mul] at hUpper
    exact hUpper.antisymm (hYnn b)
  exact hInt.of_subset_closure hYC continuousOn_const Set.Ioo_subset_Icc_self (by
    rw [closure_Ioo hPos.ne])

end Coelestis.Plasma
