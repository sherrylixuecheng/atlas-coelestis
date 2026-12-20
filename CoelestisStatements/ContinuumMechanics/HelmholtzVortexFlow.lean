import CoelestisStatements.ContinuumMechanics.ReynoldsFlowMap
import CoelestisStatements.ContinuumMechanics.VortexLinePushforward
import Mathlib.Analysis.ODE.ExistUnique

/-!
# FL-07 · Vorticity pushforward and material vortex lines

Along the same smooth material flow, vorticity and the pushforward of
initial vorticity solve the same linear stretching equation. The spatial
velocity derivative is bounded on each compact time interval along a
trajectory, allowing linear ODE uniqueness. This derives the Cauchy
pushforward and transports initially parametrized vortex lines. For
incompressible velocity the same deformation has unit determinant.
Existence of the smooth flow and the Eulerian stretching law are inputs.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The deformation starts at the identity when the initial material map
identifies labels with their spatial positions. -/
theorem material_deformation_initial (X : ℝ × E → E) (hX : ContDiff ℝ 2 X)
    (hzero : ∀ a, X (0, a) = a) (a : E) :
    materialDeformation X 0 a = ContinuousLinearMap.id ℝ E := by
  have heq : (fun b => X (0, b)) = id := funext hzero
  rw [← (material_deformation_hasFDerivAt X hX 0 a).fderiv, heq,
    (hasFDerivAt_id a).fderiv]

/-- The material stretching equation derives the vorticity Cauchy formula
by comparison with the variational equation of the very same flow. -/
theorem helmholtz_vorticity_cauchy_of_flow
    (X V ω : ℝ × E → E)
    (hX : ContDiff ℝ 2 X) (hV : ContDiff ℝ 1 V)
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ s a, fderiv ℝ X (s, a) (1, 0) = V (s, X (s, a)))
    (hω : ∀ s a, HasDerivAt (fun u => ω (u, X (u, a)))
      (materialDeformation V s (X (s, a)) (ω (s, X (s, a)))) s)
    (t : ℝ) (a : E) :
    materialDeformation X t a (ω (0, a)) = ω (t, X (t, a)) := by
  let A := fun s => materialDeformation V s (X (s, a))
  let f := fun s => materialDeformation X s a (ω (0, a))
  let g := fun s => ω (s, X (s, a))
  have hv (s : ℝ) : Differentiable ℝ (fun x => V (s, x)) :=
    fun x => (((hV.differentiable (by norm_num)) (s, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x)).differentiableAt
  have hag (s : ℝ) : HasDerivAt g (A s (g s)) s := hω s a
  have haf (s : ℝ) : HasDerivAt f (A s (f s)) s := by
    have hVspace : fderiv ℝ (fun x => V (s, x)) (X (s, a)) = A s :=
      (((hV.differentiable (by norm_num)) (s, X (s, a))).hasFDerivAt.comp (X (s, a))
        (hasFDerivAt_prodMk_right s (X (s, a)))).fderiv
    simpa only [hVspace] using
      material_deformation_hasDerivAt X (fun s x => V (s, x)) hX hv hflow s a (ω (0, a))
  have hA : Continuous A := by
    have hXcurve : Continuous (fun s => (s, X (s, a))) :=
      continuous_id.prodMk (hX.continuous.comp (continuous_id.prodMk continuous_const))
    have hD : Continuous (fun s => fderiv ℝ V (s, X (s, a))) :=
      (hV.continuous_fderiv (by norm_num)).comp hXcurve
    unfold A materialDeformation
    exact hD.clm_comp continuous_const
  let l := min 0 t - 1
  let r := max 0 t + 1
  have hl0 : l < 0 := by dsimp [l]; linarith [min_le_left (0 : ℝ) t]
  have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) t]
  have hlt : l < t := by dsimp [l]; linarith [min_le_right (0 : ℝ) t]
  have hrt : t < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) t]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image
    (f := fun s => ‖A s‖₊) hA.nnnorm.continuousOn
  have hLip (s : ℝ) (hs : s ∈ Ioo l r) : LipschitzOnWith K (A s) univ := by
    apply ((A s).lipschitzWith.lipschitzOnWith).weaken
    exact hK (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)
  have hz : f 0 = g 0 := by
    simp [f, g, hzero, material_deformation_initial X hX hzero]
  exact ODE_solution_unique_of_mem_Ioo hLip ⟨hl0, hr0⟩
    (fun s _ => ⟨haf s, trivial⟩) (fun s _ => ⟨hag s, trivial⟩) hz ⟨hlt, hrt⟩

/-- Integral curves of the initial vorticity are carried to vortex lines. -/
theorem helmholtz_vortex_line_of_flow
    (X V ω : ℝ × E → E)
    (hX : ContDiff ℝ 2 X) (hV : ContDiff ℝ 1 V)
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ s a, fderiv ℝ X (s, a) (1, 0) = V (s, X (s, a)))
    (hω : ∀ s a, HasDerivAt (fun u => ω (u, X (u, a)))
      (materialDeformation V s (X (s, a)) (ω (s, X (s, a)))) s)
    (γ : ℝ → E) (ρ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (ρ s • ω (0, γ s)) s) (t s : ℝ) :
    HasDerivAt (fun y => X (t, γ y)) (ρ s • ω (t, X (t, γ s))) s := by
  exact vortex_line_pushforward (fun a => X (t, a)) (materialDeformation X t)
    (fun a => ω (0, a)) (fun x => ω (t, x))
    (material_deformation_hasFDerivAt X hX t)
    (helmholtz_vorticity_cauchy_of_flow X V ω hX hV hzero hflow hω t)
    γ ρ hγ s

/-- The material deformation is volume preserving for an incompressible flow. -/
theorem helmholtz_material_volume_preservation
    {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 2 X) (hv : ∀ t, Differentiable ℝ (v t))
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (hDiv : ∀ t x, materialFlowDivergence b v t x = 0) (t : ℝ) (a : E) :
    (materialDeformation X t a).det = 1 := by
  have hJ (s : ℝ) : HasDerivAt (fun u => (materialDeformation X u a).det) 0 s := by
    simpa [hDiv] using material_flow_jacobian_hasDerivAt b X v hX hv hflow s a
  have hc := is_const_of_deriv_eq_zero (fun s => (hJ s).differentiableAt)
    (fun s => (hJ s).deriv) t 0
  calc
    _ = (materialDeformation X 0 a).det := hc
    _ = (ContinuousLinearMap.id ℝ E).det := by rw [material_deformation_initial X hX hzero]
    _ = 1 := LinearMap.det_id

end Coelestis.ContinuumMechanics
