import Coelestis.Nonequilibrium.HomogeneousGasEntropy

set_option autoImplicit false

open Coelestis.Nonequilibrium BoltzmannGaussian MeasureTheory

/-! Tests for NE-19. A concrete `GasEvolution` (a Gaussian solution with all integrability and
domination fields) is not constructed here, so the H-theorem is applied to an abstract
evolution only (partial coverage). -/

/-- Known answer: the uniform unit density has `f log f = 0`, so `H = 0`. -/
example (t : ℝ) : gasH (fun _ _ => 1) t = 0 := by simp [gasH]

/-- Known answer: `H` only sees the snapshot at time `t`; a density that is `1` at `t = 0`
has `H(0) = 0` whatever it does later. -/
example : gasH (fun r _ => if r = 0 then 1 else 2) 0 = 0 := by simp [gasH]

/-- The H-theorem on the whole line, read between the times `0` and `1`. -/
example {μ : Measure GasCollision} [μ.IsOpenPosMeasure]
    {K : GasCollision → ℝ} {f df : ℝ → Velocity3 → ℝ}
    (A : GasEvolution μ K Set.univ f df) :
    gasH f 1 ≤ gasH f 0 :=
  (homogeneous_gas_H_theorem A isOpen_univ convex_univ).1
    (Set.mem_univ 0) (Set.mem_univ 1) zero_le_one

/-- Constant entropy on the whole line forces a Maxwellian snapshot at `t = 0`. -/
example {μ : Measure GasCollision} [μ.IsOpenPosMeasure]
    {K : GasCollision → ℝ} {f df : ℝ → Velocity3 → ℝ}
    (A : GasEvolution μ K Set.univ f df) (hConst : ∀ t u : ℝ, gasH f t = gasH f u) :
    GasMaxwellian (f 0) :=
  (homogeneous_gas_H_theorem A isOpen_univ convex_univ).2.mp
    (fun t _ u _ => hConst t u) 0 (Set.mem_univ 0)

/-! A complete nondegenerate `GasEvolution` needs measure-preserving swap and reversal maps on
`ℝ³ × ℝ³ × S²` and integrability of the tagged and dissipation densities against an infinite
collision measure; none of this is available in a short test. The tests below check the
definitions the theorem speaks about at concrete densities, and the `regular` field for a
Gaussian. -/

private noncomputable def gauss (v : Velocity3) : ℝ := Real.exp (-‖v‖ ^ 2)

private theorem gasVelocity_zero (x y z : ℝ) : gasVelocity x y z 0 = x := rfl
private theorem gasVelocity_one (x y z : ℝ) : gasVelocity x y z 1 = y := rfl
private theorem gasVelocity_two (x y z : ℝ) : gasVelocity x y z 2 = z := rfl

/-- Known answer: the standard Gaussian is a Maxwellian (`a = b = c = d = 0`, `β = 1`). -/
example : GasMaxwellian gauss :=
  ⟨0, 0, 0, 0, 1, one_pos, fun v ↦ by unfold gauss; congr 1; ring⟩

/-- Known answer: a uniform density is not a Maxwellian, since `β > 0` forces decay. -/
example : ¬ GasMaxwellian (fun _ ↦ 1) := by
  rintro ⟨a, b, c, d, β, hβ, h⟩
  have key : ∀ x : ℝ, a + b * x - β * x ^ 2 = 0 := fun x ↦ by
    have hx := h (gasVelocity x 0 0)
    rw [gas_velocity_energy, gasVelocity_zero, gasVelocity_one, gasVelocity_two] at hx
    have h0 := (Real.exp_eq_one_iff (x := _)).1 hx.symm
    linear_combination h0
  have h0 := key 0
  have h1 := key 1
  have h2 := key (-1)
  norm_num at h0 h1 h2
  linarith

/-- Witness for the `regular` field of `GasEvolution`: the Gaussian snapshot. -/
example : GasRegular gauss where
  pos _ := Real.exp_pos _
  cont := by unfold gauss; fun_prop
  smooth u hu := by
    have hline : (fun x ↦ Real.log (gauss (u x))) = fun x ↦ -x ^ 2 := by
      funext x
      unfold gauss
      rw [Real.log_exp]
      rcases hu with rfl | rfl | rfl <;> simp only [gas_velocity_energy] <;> ring
    rw [hline]
    exact ⟨by fun_prop, ContDiff.differentiable_deriv_two (by fun_prop)⟩
  tail := ⟨1, by
    unfold gauss
    rw [gas_velocity_energy, gas_velocity_energy]
    exact Real.exp_lt_exp.2 (by norm_num), by
    unfold gauss
    rw [gas_velocity_energy, gas_velocity_energy]
    exact Real.exp_lt_exp.2 (by norm_num)⟩
