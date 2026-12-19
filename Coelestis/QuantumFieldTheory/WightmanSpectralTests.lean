import Mathlib
import Coelestis.QuantumFieldTheory.WightmanSpectralSupport

/-!
# QF-09 · From smooth momentum tests to the Wightman spectral projection

If the diagonal Fourier distributions on a dense generating family agree
with the scalar measures of a supplied translation PVM on compactly
supported smooth tests, their vanishing on tests in the forbidden open
region forces the entire spectral projection there to vanish. Positivity
of the scalar measures and local smooth bump functions supply the link
from test functions to pointwise spectral support. Construction of the
joint PVM and its Fourier representation are separate inputs.
-/

set_option autoImplicit false

open MeasureTheory Set Hilbert6.Spectral Hilbert6.Spectral.Unbounded
open scoped ContDiff Topology

namespace Coelestis.QuantumFieldTheory

/-- Compactly supported smooth tests confined to an open region detect
its mass for a positive finite measure. -/
theorem wightman_smooth_tests_measure_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (U : Set E) (hU : IsOpen U)
    (hTest : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ p, f p ∂μ) = 0) :
    μ U = 0 := by
  have hOutside : U ⊆ μ.supportᶜ := by
    intro p hp
    change p ∉ μ.support
    obtain ⟨f, hs, hc, hf, hRange, hpone⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hp)
    have hInt : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hc
    have hPos : 0 ≤ f := fun x => (hRange ⟨x, rfl⟩).1
    have hZero : μ (Function.support f) = 0 := by
      have hn : ¬ 0 < μ (Function.support f) := by
        rw [← integral_pos_iff_support_of_nonneg hPos hInt, hTest f hf hc hs]
        exact lt_irrefl _
      exact le_antisymm (le_of_not_gt hn) bot_le
    have hMem : p ∈ Function.support f := by simp [Function.mem_support, hpone]
    have hOpen : IsOpen (Function.support f) := by
      have hClosed : IsClosed (f ⁻¹' ({0} : Set ℝ)) :=
        isClosed_singleton.preimage hf.continuous
      exact hClosed.isOpen_compl
    exact Measure.notMem_support_iff_exists.mpr ⟨_, hOpen.mem_nhds hMem, hZero⟩
  exact le_antisymm ((measure_mono hOutside).trans_eq Measure.measure_compl_support) bot_le

/-- The distributional vanishing tests imply forward-cone support for the
whole representation under the stated diagonal Fourier identification. -/
theorem wightman_forward_cone_of_distribution_tests
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjectionValuedMeasure (ℝ × E) H)
    (vectors : Set H) (hDense : Dense (Submodule.span ℂ vectors : Set H))
    (D : H → ((ℝ × E) → ℝ) → ℝ)
    (hFourier : ∀ v ∈ vectors, ∀ f : (ℝ × E) → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f → D v f = ∫ p, f p ∂(P.assoc v))
    (hVanishing : ∀ v ∈ vectors, ∀ f : (ℝ × E) → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ ({p : ℝ × E | ‖p.2‖ ≤ p.1}ᶜ) → D v f = 0) :
    P ({p : ℝ × E | ‖p.2‖ ≤ p.1}ᶜ) = 0 := by
  apply (wightman_forward_cone_iff P vectors hDense).mpr
  intro v hv
  have hOpen : IsOpen ({p : ℝ × E | ‖p.2‖ ≤ p.1}ᶜ) :=
    (isClosed_le continuous_snd.norm continuous_fst).isOpen_compl
  apply wightman_smooth_tests_measure_zero _ _ hOpen
  intro f hf hc hs
  exact (hFourier v hv f hf hc).symm.trans (hVanishing v hv f hf hc hs)

end Coelestis.QuantumFieldTheory
