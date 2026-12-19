import Lightlike.Spacetime.RiccatiFocusing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Area comparison for a regular future-complete null congruence (GR-48)

Along a generator with positive screen dimension `m`, a regular expansion
defined for every future affine parameter and obeying θ′ ≤ −θ²/m is nonnegative:
a negative value would contradict the Riccati focusing bound. Between two
smooth cuts with the same generator labels, a nonnegative pulled-back area
density obeying J′ = θ J is therefore nondecreasing along each generator.
Integrating the two densities against a common reference measure compares the
areas; the later cut may be at a different affine parameter on each generator.

The scalar Raychaudhuri inequality, regularity on the whole future ray and the
area transport law are hypotheses. The construction of event horizons, the
causal argument from asymptotic predictability, and cuts with new generators
or nonsmooth points lie beyond this comparison.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.GeneralRelativity

/-- A regular future-complete generator obeying the null focusing inequality has nonnegative expansion. -/
theorem null_expansion_nonneg_of_future_regular
    (θ θ' : ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (hExpansion : ∀ s ≥ 0, HasDerivAt θ (θ' s) s)
    (hRaychaudhuri : ∀ s ≥ 0, θ' s ≤ -(θ s ^ 2) / m)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ θ t := by
  by_contra! hNegative
  let L : ℝ := m / |θ t| + 1
  have hShift (s : ℝ) (hs : s ∈ Ico 0 L) : 0 ≤ s + t := add_nonneg hs.1 ht
  have hBound := Lightlike.focusing (L := L)
    (Θ := fun s => θ (s + t)) (Θ' := fun s => θ' (s + t)) hm
    (fun s hs => by
      simpa [Function.comp_def] using
        (hExpansion (s + t) (hShift s hs)).comp s ((hasDerivAt_id s).add_const t))
    (fun s hs => hRaychaudhuri (s + t) (hShift s hs))
    (by simpa using hNegative)
  simp only [zero_add, L] at hBound
  linarith

/-- Integrable area densities on two ordered cuts of the same regular generator family compare by area. -/
theorem null_cut_area_le_of_future_regular
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J θ θ' : X → ℝ → ℝ) (t : X → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x, 0 ≤ t x)
    (hExpansion : ∀ x s, 0 ≤ s → HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x s, 0 ≤ s → θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x s, s ∈ Ioo 0 (t x) → 0 ≤ J x s)
    (hTransport : ∀ x s, s ∈ Ioo 0 (t x) → HasDerivAt (J x) (θ x s * J x s) s)
    (hFirstArea : Integrable (fun x => J x 0) μ)
    (hLaterArea : Integrable (fun x => J x (t x)) μ) :
    (∫ x, J x 0 ∂μ) ≤ ∫ x, J x (t x) ∂μ := by
  apply integral_mono hFirstArea hLaterArea
  intro x
  have hMono : MonotoneOn (J x) (Icc 0 (t x)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (t x)) (hDensity x)
    · rw [interior_Icc]
      exact fun s hs => (hTransport x s hs).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      exact mul_nonneg
        (null_expansion_nonneg_of_future_regular (θ x) (θ' x) hm
          (hExpansion x) (hRaychaudhuri x) hs.1.le)
        (hNonnegative x s hs)
  exact hMono ⟨le_rfl, hLater x⟩ ⟨hLater x, le_rfl⟩ (hLater x)

end Coelestis.GeneralRelativity
