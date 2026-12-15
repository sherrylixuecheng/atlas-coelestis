import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Action-angle coordinates for separable radial Hamiltonians (CM-10)

On a product of finitely many punctured canonical planes with coordinates (q, p),
the action in each plane is (q² + p²) / 2 > 0. The angle is taken modulo 2π
with q = √(2I) cos θ and p = -√(2I) sin θ. Complex polar coordinates give
the inverse, and differentiation of the real angle lift proves preservation of
the canonical symplectic pairing. If each Hamiltonian summand is a differentiable
function of its own action, angular translation at its derivative gives a
Hamiltonian trajectory on every joint action torus.

This is an explicit radial model of the Liouville–Arnold normal form. The general
existence theorem near an arbitrary compact connected regular common fibre is open here.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

noncomputable section

open scoped BigOperators

/-- Canonical action in a plane with position and momentum coordinates (q, p). -/
def radialAction (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + x.2 ^ 2) / 2

/-- Inverse action-angle map in one mode, with a genuine circle-valued angle. -/
def radialToPhase (action : ℝ) (angle : Real.Angle) : ℝ × ℝ :=
  (√(2 * action) * angle.cos, -(√(2 * action) * angle.sin))

private theorem radialAction_toPhase (action : ℝ) (hAction : 0 ≤ action)
    (angle : Real.Angle) : radialAction (radialToPhase action angle) = action := by
  have hr := Real.sq_sqrt (show 0 ≤ 2 * action by positivity)
  have htrig : angle.sin ^ 2 + angle.cos ^ 2 = 1 := by
    rw [← Real.Angle.coe_toReal angle]
    exact Real.sin_sq_add_cos_sq _
  simp only [radialAction, radialToPhase, neg_sq]
  calc
    _ = (√(2 * action)) ^ 2 * (angle.sin ^ 2 + angle.cos ^ 2) / 2 := by ring
    _ = action := by rw [hr, htrig]; ring

private theorem radialToPhase_injective (action : ℝ) (hAction : 0 < action) :
    Function.Injective (radialToPhase action) := by
  intro α β h
  have hr : 0 < √(2 * action) := Real.sqrt_pos.2 (by positivity)
  have hcos : α.cos = β.cos := mul_left_cancel₀ hr.ne' (congrArg Prod.fst h)
  have hsin : α.sin = β.sin :=
    mul_left_cancel₀ hr.ne' (neg_injective (congrArg Prod.snd h))
  rw [← Real.Angle.coe_toReal α, ← Real.Angle.coe_toReal β] at hcos hsin ⊢
  exact Real.Angle.cos_sin_inj (by simpa using hcos) (by simpa using hsin)

private theorem radialToPhase_exists (x : ℝ × ℝ) :
    ∃ angle : Real.Angle, radialToPhase (radialAction x) angle = x := by
  let z : ℂ := ⟨x.1, -x.2⟩
  have hr : √(2 * radialAction x) = ‖z‖ := by
    rw [Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, z, radialAction]
    ring
  refine ⟨(z.arg : Real.Angle), Prod.ext ?_ ?_⟩
  · simp [radialToPhase, hr, z]
  · simp [radialToPhase, hr, z]

/-- A positive joint action level has a unique angle vector for each point in the level. -/
theorem radial_jointLevel_unique_angles {n : ℕ} (action : Fin n → ℝ)
    (hAction : ∀ i, 0 < action i) (x : Fin n → ℝ × ℝ) :
    (∀ i, radialAction (x i) = action i) ↔
      ∃! angle : Fin n → Real.Angle, ∀ i, radialToPhase (action i) (angle i) = x i := by
  constructor
  · intro hx
    have hex : ∀ i, ∃ angle, radialToPhase (action i) angle = x i := by
      intro i
      rw [← hx i]
      exact radialToPhase_exists (x i)
    choose angle hangle using hex
    refine ⟨angle, hangle, fun other hother => funext fun i => ?_⟩
    exact radialToPhase_injective (action i) (hAction i) ((hother i).trans (hangle i).symm)
  · rintro ⟨angle, hangle, _⟩ i
    rw [← hangle i, radialAction_toPhase _ (hAction i).le]

/-- The explicit angle parametrization gives a homeomorphism with the joint action torus. -/
theorem radial_jointLevel_homeomorphic {n : ℕ} (action : Fin n → ℝ)
    (hAction : ∀ i, 0 < action i) :
    Nonempty ((Fin n → Real.Angle) ≃ₜ {x : Fin n → ℝ × ℝ // ∀ i, radialAction (x i) = action i}) := by
  let toLevel (angle : Fin n → Real.Angle) :
      {x : Fin n → ℝ × ℝ // ∀ i, radialAction (x i) = action i} :=
    ⟨fun i => radialToPhase (action i) (angle i),
      fun i => radialAction_toPhase _ (hAction i).le _⟩
  have hbij : Function.Bijective toLevel := by
    constructor
    · intro α β h
      exact funext fun i => radialToPhase_injective _ (hAction i)
        (congrArg (fun x => x.val i) h)
    · intro x
      obtain ⟨angle, hangle, _⟩ := (radial_jointLevel_unique_angles action hAction x.val).mp x.prop
      exact ⟨angle, Subtype.ext (funext hangle)⟩
  have hcont : Continuous toLevel := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have heval : Continuous (fun θ : Fin n → Real.Angle => θ i) := continuous_apply i
    have hcos := Real.Angle.continuous_cos.comp heval
    have hsin := Real.Angle.continuous_sin.comp heval
    exact (continuous_const.mul hcos).prodMk (continuous_const.mul hsin).neg
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  let _ : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let equiv := Equiv.ofBijective toLevel hbij
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := equiv) hcont⟩

/-- The directional derivative of the real lift of the action-angle map in one mode. -/
private theorem radialToPhase_hasDerivAt (action angle a b : ℝ) (hAction : 0 < action) :
    HasDerivAt (fun t : ℝ => radialToPhase (action + t * a) (↑(angle + t * b)))
      (a / √(2 * action) * Real.cos angle - √(2 * action) * (b * Real.sin angle),
        -(a / √(2 * action) * Real.sin angle + √(2 * action) * (b * Real.cos angle))) 0 := by
  have hlin (c d : ℝ) : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hR₀ := ((hlin action a).const_mul 2).sqrt (by simp; positivity)
  have hR : HasDerivAt (fun t : ℝ => √(2 * (action + t * a))) (a / √(2 * action)) 0 := by
    convert hR₀ using 1
    simp
    have hr : √(2 * action) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  have hcos := hR.mul ((hlin angle b).cos)
  have hsin := (hR.mul ((hlin angle b).sin)).neg
  have hvel :
      (a / √(2 * action) * Real.cos angle - √(2 * action) * (b * Real.sin angle),
        -(a / √(2 * action) * Real.sin angle + √(2 * action) * (b * Real.cos angle))) =
      (a / √(2 * action) * Real.cos angle + √(2 * action) * (-Real.sin angle * b),
        -(a / √(2 * action) * Real.sin angle + √(2 * action) * (Real.cos angle * b))) := by
    exact Prod.ext (by ring) (by ring)
  rw [hvel]
  simpa only [radialToPhase, Real.Angle.sin_coe, Real.Angle.cos_coe, zero_mul, add_zero, Pi.mul_apply, Pi.neg_apply]
    using HasDerivAt.prodMk hcos hsin

/-- The real lift pulls back the sum of the canonical pairings dq ∧ dp to dθ ∧ dI. -/
theorem radial_actionAngle_preserves_form {n : ℕ}
    (action angle a b c d : Fin n → ℝ) (hAction : ∀ i, 0 < action i) :
    let u := fun i => deriv (fun t : ℝ =>
      radialToPhase (action i + t * a i) (↑(angle i + t * b i))) 0
    let v := fun i => deriv (fun t : ℝ =>
      radialToPhase (action i + t * c i) (↑(angle i + t * d i))) 0
    ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1) =
      ∑ i, (b i * c i - a i * d i) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [(radialToPhase_hasDerivAt _ _ _ _ (hAction i)).deriv,
    (radialToPhase_hasDerivAt _ _ _ _ (hAction i)).deriv]
  dsimp only
  have hr : √(2 * action i) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (by norm_num) (hAction i))).ne'
  calc
    _ = (b i * c i - a i * d i) * (Real.sin (angle i) ^ 2 + Real.cos (angle i) ^ 2) := by
      field_simp
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem radialFlow_deriv (action initial frequency t : ℝ) (hAction : 0 < action) :
    let x := fun s : ℝ => radialToPhase action (↑(initial + s * frequency))
    radialAction (x t) = action ∧
      HasDerivAt x (frequency * (x t).2, -frequency * (x t).1) t := by
  dsimp only
  refine ⟨radialAction_toPhase _ hAction.le _, ?_⟩
  have hphase : HasDerivAt (fun s : ℝ => initial + s * frequency) frequency t := by
    simpa using ((hasDerivAt_id t).mul_const frequency).const_add initial
  have hpos := hphase.cos.const_mul (√(2 * action))
  have hmom := (hphase.sin.const_mul (√(2 * action))).neg
  have hvel :
      (frequency * -(√(2 * action) * Real.sin (initial + t * frequency)),
        -frequency * (√(2 * action) * Real.cos (initial + t * frequency))) =
      (√(2 * action) * (-Real.sin (initial + t * frequency) * frequency),
        -(√(2 * action) * (Real.cos (initial + t * frequency) * frequency))) := by
    exact Prod.ext (by ring) (by ring)
  simp only [radialToPhase, Real.Angle.cos_coe, Real.Angle.sin_coe, hvel]
  exact HasDerivAt.prodMk hpos hmom

set_option maxHeartbeats 700000 in
private theorem radialHamiltonian_derivs (K : ℝ → ℝ) (q p frequency : ℝ)
    (hK : HasDerivAt K frequency (radialAction (q, p))) :
    deriv (fun v => K (radialAction (q, v))) p = frequency * p ∧
    deriv (fun v => K (radialAction (v, p))) q = frequency * q := by
  have hsquare (y : ℝ) : HasDerivAt (fun v : ℝ => v ^ 2) (2 * y) y := by
    simpa using HasDerivAt.fun_pow (hasDerivAt_id y) 2
  have hhalf (y : ℝ) : (2 * y) / 2 = y := by ring
  have hp : HasDerivAt (fun v : ℝ => radialAction (q, v)) p p := by
    simpa only [radialAction, hhalf] using ((hsquare p).const_add (q ^ 2)).div_const 2
  have hq : HasDerivAt (fun v : ℝ => radialAction (v, p)) q q := by
    simpa only [radialAction, hhalf] using ((hsquare q).add_const (p ^ 2)).div_const 2
  exact ⟨(hK.comp p hp).deriv, (hK.comp q hq).deriv⟩

/-- Linear angle translation solves Hamilton's equations mode by mode on a fixed action torus.
The single-mode Hamiltonians are K i ∘ radialAction and may be nonlinear in their actions. -/
theorem radial_actionAngle_hamiltonian_flow {n : ℕ}
    (action initial frequency : Fin n → ℝ) (K : Fin n → ℝ → ℝ)
    (hAction : ∀ i, 0 < action i) (hK : ∀ i, HasDerivAt (K i) (frequency i) (action i)) :
    let angle := fun (t : ℝ) i => (↑(initial i) : Real.Angle) + ↑(t * frequency i)
    let x := fun t i => radialToPhase (action i) (angle t i)
    ∀ t i, radialAction (x t i) = action i ∧
      HasDerivAt (fun s => x s i)
        (deriv (fun p => K i (radialAction ((x t i).1, p))) (x t i).2,
          -deriv (fun q => K i (radialAction (q, (x t i).2))) (x t i).1) t := by
  dsimp only
  intro t i
  simp only [← Real.Angle.coe_add]
  let x := fun s : ℝ => radialToPhase (action i) (↑(initial i + s * frequency i))
  obtain ⟨hI, htraj⟩ := radialFlow_deriv (action i) (initial i) (frequency i) t (hAction i)
  have hKi : HasDerivAt (K i) (frequency i) (radialAction (x t)) := hI.symm ▸ hK i
  obtain ⟨hp, hq⟩ := radialHamiltonian_derivs (K i) (x t).1 (x t).2 (frequency i) hKi
  change _ ∧ HasDerivAt x (deriv _ (x t).2, -deriv _ (x t).1) t
  rw [hp, hq]
  exact ⟨hI, by simpa only [neg_mul] using htraj⟩

end

end Coelestis.ClassicalMechanics
