import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Fixed frequencies under coupled action-only perturbations (CM-14 supplement)

For an integrable Hamiltonian whose frequency map depends on all actions,
a full invertible derivative with respect to the action variables suffices
to continue a fixed frequency under a smooth action-only perturbation.
The parameter implicit function theorem works directly on the coupled vector
map. The resulting invariant tori carry the unchanged angle translations in
the action-angle equations. General angle-dependent perturbations and small
divisors remain open.
-/

open Filter
open scoped Topology

namespace Coelestis.ClassicalMechanics

set_option autoImplicit false


/-- A coupled smooth frequency map with invertible action derivative admits
a nearby branch with the original frequencies. -/
theorem coupled_frequency_continuation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (frequency : ℝ × E → E) (a : E)
    (hSmooth : ContDiffAt ℝ 1 frequency (0, a))
    (hTwist : (fderiv ℝ frequency (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible) :
    ∃ act : ℝ → E, act 0 = a ∧ ContinuousAt act 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), frequency (ε, act ε) = frequency (0, a) := by
  let act := hSmooth.implicitFunction (by norm_num) hTwist
  exact ⟨act, hSmooth.implicitFunction_apply_self _ hTwist,
    (hSmooth.contDiffAt_implicitFunction _ hTwist).continuousAt,
    hSmooth.eventually_apply_implicitFunction (by norm_num) hTwist⟩

/-- For actions in an open set, a coupled fixed-frequency branch remains in that
set and carries the original angle velocity for every initial angle. -/
theorem coupled_action_tori_persist {n : ℕ}
    (frequency : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (a : Fin n → ℝ) {valid : Set (Fin n → ℝ)} (hValid : IsOpen valid) (ha : a ∈ valid)
    (hSmooth : ContDiffAt ℝ 1 frequency (0, a))
    (hTwist : (fderiv ℝ frequency (0, a) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)).IsInvertible) :
    ∃ act : ℝ → (Fin n → ℝ), act 0 = a ∧ ContinuousAt act 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), act ε ∈ valid ∧
        ∀ θ : Fin n → ℝ, ∀ i t,
          HasDerivAt (fun s : ℝ => θ i + s * frequency (0, a) i)
            (frequency (ε, act ε) i) t := by
  obtain ⟨act, hact, hCont, hFreq⟩ := coupled_frequency_continuation frequency a hSmooth hTwist
  refine ⟨act, hact, hCont, ?_⟩
  have hNear : ∀ᶠ ε in 𝓝 (0 : ℝ), act ε ∈ valid :=
    hCont.eventually (hValid.mem_nhds (by rwa [hact]))
  filter_upwards [hNear, hFreq] with ε hε hFreqε
  refine ⟨hε, fun θ i t => ?_⟩
  rw [hFreqε]
  simpa only [id_eq, one_mul] using
    ((hasDerivAt_id t).mul_const (frequency (0, a) i)).const_add (θ i)
end Coelestis.ClassicalMechanics
