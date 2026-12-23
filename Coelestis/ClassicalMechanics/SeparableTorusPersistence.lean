import Coelestis.ClassicalMechanics.LiouvilleArnoldRadial
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# CM-37 · Fixed-frequency tori under separable action perturbations

This integrable special case of torus persistence concerns the perturbed radial
Hamiltonian with summands `K i (Iᵢ) + ε * P i (Iᵢ)`, where `Iᵢ = (qᵢ² + pᵢ²) / 2`.
At a positive joint action, assume the frequency profiles `Kᵢ'` and `Pᵢ'` are
locally C¹ and each unperturbed frequency derivative is nonzero. The scalar
implicit function theorem in each mode continues the joint action while keeping
the frequencies exactly fixed. The radial action-angle map gives the continued
tori and their Hamiltonian trajectories. The frequencies may in particular
be Diophantine. General angle-dependent KAM perturbations remain open (CM-14).
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter
open scoped Topology

private theorem scalar_frequency_continuation (k p : ℝ → ℝ) (a : ℝ)
    (hk : ContDiffAt ℝ 1 k a) (hp : ContDiffAt ℝ 1 p a) (ht : deriv k a ≠ 0) :
    ∃ A : ℝ → ℝ, A 0 = a ∧ Tendsto A (𝓝 0) (𝓝 a) ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), k (A ε) + ε * p (A ε) = k a := by
  let F := fun x : ℝ × ℝ => k x.2 + x.1 * p x.2
  have hF : ContDiffAt ℝ 1 F (0, a) :=
    (hk.comp (0, a) contDiffAt_snd).add (contDiffAt_fst.mul (hp.comp (0, a) contDiffAt_snd))
  let j := fun x : ℝ => ((0 : ℝ), x)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ ℝ) a :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  have hd := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp a hj
  have hpartial : fderiv ℝ F (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ (deriv k a) := by
    have hk' := ((hk.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt
    have heq : F ∘ j = k := by funext x; simp [F, j]
    exact hd.fderiv.symm.trans (heq.symm ▸ hk'.fderiv)
  have hinv : (fderiv ℝ F (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hpartial]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ ht), rfl⟩
  let A := hF.implicitFunction (by norm_num) hinv
  have hA₀ : A 0 = a := hF.implicitFunction_apply_self _ hinv
  have hA : Tendsto A (𝓝 0) (𝓝 a) := by
    rw [← hA₀]
    exact (hF.contDiffAt_implicitFunction _ hinv).continuousAt
  exact ⟨A, hA₀, hA, by
    simpa [F, A] using hF.eventually_apply_implicitFunction (by norm_num) hinv⟩

/-- Nearby positive radial actions carry the same frequency under small separable perturbations. -/
theorem radial_separableTori_persist {n : ℕ}
    (K P : Fin n → ℝ → ℝ) (action : Fin n → ℝ)
    (hAction : ∀ i, 0 < action i)
    (hK : ∀ i, ∀ᶠ a in 𝓝 (action i), DifferentiableAt ℝ (K i) a)
    (hP : ∀ i, ∀ᶠ a in 𝓝 (action i), DifferentiableAt ℝ (P i) a)
    (hFreqK : ∀ i, ContDiffAt ℝ 1 (deriv (K i)) (action i))
    (hFreqP : ∀ i, ContDiffAt ℝ 1 (deriv (P i)) (action i))
    (hTwist : ∀ i, deriv (deriv (K i)) (action i) ≠ 0) :
    ∃ A : ℝ → Fin n → ℝ, A 0 = action ∧ ContinuousAt A 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ i, 0 < A ε i) ∧
        ∀ i, HasDerivAt (fun a => K i a + ε * P i a)
          (deriv (K i) (action i)) (A ε i) := by
  have hmode (i : Fin n) := scalar_frequency_continuation (deriv (K i)) (deriv (P i))
    (action i) (hFreqK i) (hFreqP i) (hTwist i)
  choose A hA₀ hA hEq using hmode
  refine ⟨fun ε i => A i ε, funext hA₀, ?_, ?_⟩
  · apply continuousAt_pi.mpr
    intro i
    change Tendsto (A i) (𝓝 0) (𝓝 (A i 0))
    rw [hA₀ i]
    exact hA i
  · have hLocal : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, 0 < A i ε ∧
        HasDerivAt (fun a => K i a + ε * P i a) (deriv (K i) (action i)) (A i ε) := by
      rw [eventually_all]
      intro i
      have hPositive := (hA i).eventually (eventually_gt_nhds (hAction i))
      filter_upwards [hPositive, (hA i).eventually (hK i),
        (hA i).eventually (hP i), hEq i] with ε hpos hk hp heq
      refine ⟨hpos, ?_⟩
      rw [← heq]
      exact hk.hasDerivAt.add (hp.hasDerivAt.const_mul ε)
    exact hLocal.mono (fun _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)

/-- At each continued action, the perturbed Hamiltonian has the original angle translations. -/
theorem radial_separableTori_hamiltonian_flow {n : ℕ}
    (K P : Fin n → ℝ → ℝ) (action initial : Fin n → ℝ) (ε : ℝ)
    (hAction : ∀ i, 0 < action i)
    (hFreq : ∀ i, HasDerivAt (fun a => K i a + ε * P i a)
      (deriv (K i) (initial i)) (action i)) :
    Nonempty ((Fin n → Real.Angle) ≃ₜ
      {x : Fin n → ℝ × ℝ // ∀ i, radialAction (x i) = action i}) ∧
    ∀ θ : Fin n → ℝ,
      let x := fun (t : ℝ) i => radialToPhase (action i)
        ((↑(θ i) : Real.Angle) + ↑(t * deriv (K i) (initial i)))
      let H := fun i y => K i (radialAction y) + ε * P i (radialAction y)
      ∀ t i, radialAction (x t i) = action i ∧ HasDerivAt (fun s => x s i)
        (deriv (fun p => H i ((x t i).1, p)) (x t i).2,
          -deriv (fun q => H i (q, (x t i).2)) (x t i).1) t := by
  refine ⟨radial_jointLevel_homeomorphic action hAction, fun θ => ?_⟩
  exact radial_actionAngle_hamiltonian_flow action θ (fun i => deriv (K i) (initial i))
    (fun i a => K i a + ε * P i a) hAction hFreq

end Coelestis.ClassicalMechanics
