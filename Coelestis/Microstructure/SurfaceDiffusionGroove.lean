import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# MK-22 · Mullins similarity reduction for linear surface diffusion

Use the small-slope equation `h_t = -B h_xxxx` on a flat half-line, `B > 0`.
An ansatz `h(x,t) = λ(t) F(x/λ(t))` with `λ(t)=(Bt)^(1/4)` preserves the
root slope. The chain rule reduces the PDE to `4 F'''' + F - η F' = 0`.
The profile and its regularity are inputs. The statement does not establish
existence or uniqueness of a decaying profile for the junction conditions.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Width and depth scale for a surface-diffusion groove. -/
noncomputable def grooveScale (B t : ℝ) : ℝ := (B * t) ^ (1 / 4 : ℝ)

/-- The ansatz solves the linear surface-diffusion PDE exactly when the profile
satisfies the reduced ODE at the corresponding similarity coordinate. -/
theorem surface_diffusion_groove_similarity (F : ℝ → ℝ) (B t x : ℝ)
    (hB : 0 < B) (ht : 0 < t) (hF : ContDiff ℝ 4 F) :
    let length := grooveScale B t
    let η := x / length
    (deriv (fun s => grooveScale B s * F (x / grooveScale B s)) t =
      -B * iteratedDeriv 4 (fun y => length * F (y / length)) x) ↔
      4 * iteratedDeriv 4 F η + F η - η * deriv F η = 0 := by
  dsimp only
  let l := grooveScale B t
  have hBt := mul_pos hB ht
  have hl : 0 < l := Real.rpow_pos_of_pos hBt _
  have hl4 : l ^ 4 = B * t := by
    unfold l grooveScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBt.le]
    norm_num
  have hscale : HasDerivAt (grooveScale B) (l / (4 * t)) t := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hBt.ne')).comp t
      ((hasDerivAt_id t).const_mul B)
    have heq : (1 / 4 : ℝ) * (B * t) ^ (1 / 4 - 1 : ℝ) * (B * 1) = l / (4 * t) := by
      rw [Real.rpow_sub hBt, Real.rpow_one]
      field_simp [hB.ne', ht.ne']
      rfl
    rw [heq] at h
    convert h using 1
    rfl
  have hη : HasDerivAt (fun s => x / grooveScale B s)
      ((0 * l - x * (l / (4 * t))) / l ^ 2) t :=
    (hasDerivAt_const t x).div hscale hl.ne'
  have hFdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have htime : deriv (fun s => grooveScale B s * F (x / grooveScale B s)) t =
      l / (4 * t) * (F (x / l) - x / l * deriv F (x / l)) := by
    have h := (hscale.mul ((hFdiff (x / l)).hasDerivAt.comp t hη)).deriv
    simp only [Pi.mul_def, Function.comp_def] at h
    rw [h]
    change l / (4 * t) * F (x / l) + l * _ = _
    field_simp [hl.ne', ht.ne']; ring
  have hspatial :
      iteratedDeriv 4 (fun y => l * F (y / l)) x =
        l * (l⁻¹ ^ 4 * iteratedDeriv 4 F (x / l)) := by
    simp_rw [div_eq_inv_mul]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hF]
  change (deriv (fun s => grooveScale B s * F (x / grooveScale B s)) t =
      -B * iteratedDeriv 4 (fun y => l * F (y / l)) x) ↔
      4 * iteratedDeriv 4 F (x / l) + F (x / l) - x / l * deriv F (x / l) = 0
  rw [htime, hspatial, inv_pow, hl4]
  have hrhs : -B * (l * ((B * t)⁻¹ * iteratedDeriv 4 F (x / l))) =
      (l / (4 * t)) * (-4 * iteratedDeriv 4 F (x / l)) := by
    field_simp [hB.ne', ht.ne']
  rw [hrhs, mul_right_inj' (div_ne_zero hl.ne' (mul_ne_zero (by norm_num) ht.ne'))]
  constructor <;> intro h <;> linarith

open Filter Topology

/-- Small-slope half-line problem with a C⁴ spatial extension at positive
times, flat initial surface, prescribed root slope and zero root flux. -/
def GrooveSolution (B slope : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ContDiff ℝ 4 (h t)) ∧
  (∀ x ≥ 0, Tendsto (fun t => h t x) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ t > 0, Tendsto (h t) atTop (𝓝 0)) ∧
  (∀ t > 0, deriv (h t) 0 = slope ∧ iteratedDeriv 3 (h t) 0 = 0) ∧
  (∀ t > 0, ∀ x > 0, HasDerivAt (fun s => h s x) (-B * iteratedDeriv 4 (h t) x) t)

/-- Scaling is forced by the half-line PDE and uniqueness, without assuming
a similarity ansatz. -/
theorem groove_scaling (B slope : ℝ) (h : ℝ → ℝ → ℝ) (hh : GrooveSolution B slope h)
    (hu : ∀ g, GrooveSolution B slope g → ∀ t > 0, ∀ x ≥ 0, g t x = h t x)
    (c t x : ℝ) (hc : 0 < c) (ht : 0 < t) (hx : 0 ≤ x) :
    h (c^4 * t) (c * x) = c * h t x := by
  let g := fun s y => c⁻¹ * h (c^4*s) (c*y)
  have hg : GrooveSolution B slope g := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro s hs
      have hd := hh.1 (c^4*s) (by positivity)
      exact contDiff_const.mul (hd.comp (contDiff_const.mul contDiff_id))
    · intro y hy
      have hl : Tendsto (fun s : ℝ => c^4*s) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
            (show Tendsto (fun s : ℝ => c^4*s) (𝓝 0) (𝓝 (c^4*0)) from
              (continuous_const.mul continuous_id).tendsto 0) (s := Set.Ioi 0))
        · filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin] with s hs
          exact mul_pos (pow_pos hc 4) hs
      simpa [g,Function.comp_def] using ((hh.2.1 _ (mul_nonneg hc.le hy)).comp hl).const_mul c⁻¹
    · intro s hs
      simpa [g,Function.comp_def] using
        ((hh.2.2.1 (c^4*s) (by positivity)).comp (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    · intro s hs
      have hd := hh.1 (c^4*s) (by positivity)
      obtain ⟨h1,h3⟩ := hh.2.2.2.1 (c^4*s) (by positivity)
      constructor
      · unfold g
        rw [← iteratedDeriv_one, iteratedDeriv_const_mul_field,
          iteratedDeriv_comp_const_mul (hd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))]
        simp [iteratedDeriv_one,h1,hc.ne']
      · unfold g
        rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_comp_const_mul (hd.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))]
        simp [h3]
    · intro s hs y hy
      have hd := hh.1 (c^4*s) (by positivity)
      have hp := hh.2.2.2.2 (c^4*s) (by positivity) (c*y) (by positivity)
      unfold g
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hd]
      apply ((hp.comp s (hasDerivAt_const_mul (c^4))).const_mul c⁻¹).congr_deriv
      ring
  have eq := hu g hg t ht x hx
  change c⁻¹ * h (c^4*t) (c*x) = h t x at eq
  rw [← eq, mul_inv_cancel_left₀ hc.ne']

end Coelestis.Microstructure
