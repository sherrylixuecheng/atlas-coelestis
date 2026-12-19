import ContinuumMechanics.Elastostatics.Variational
import Mathlib.Tactic

/-!
# Charge continuity from macroscopic Maxwell equations (EL-51)

For differentiable macroscopic electric displacement D, magnetic intensity H,
and free current J, use the equations div D = ρ and curl H − ∂ₜ D = J.
Commuting space-time derivatives cancels the displacement divergence and
commuting the spatial derivatives cancels div curl. This derivation requires
no constitutive relation for the medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset
open scoped ContDiff

/-- Macroscopic Gauss and Ampère–Maxwell equations imply free-charge continuity. -/
theorem macroscopic_maxwell_free_charge_continuity
    (D H J : Fin 3 → (Fin 4 → ℝ) → ℝ) (ρ : (Fin 4 → ℝ) → ℝ)
    (hD : ∀ i, ContDiff ℝ 2 (D i)) (hH : ∀ i, ContDiff ℝ 2 (H i))
    (hGauss : ρ = fun x => ∑ i : Fin 3, pd (D i) i.succ x)
    (hAmpere : ∀ i : Fin 3, J i =
      pd (H (i + 2)) (i + 1).succ - pd (H (i + 1)) (i + 2).succ - pd (D i) 0) :
    ∀ x, pd ρ 0 x + (∑ i : Fin 3, pd (J i) i.succ x) = 0 := by
  have hPD {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 4) :
      Differentiable ℝ (pd f i) := (contDiff_pd hf i).differentiable one_ne_zero
  have hSub {f g : (Fin 4 → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
      (i : Fin 4) (x : Fin 4 → ℝ) : pd (f - g) i x = pd f i x - pd g i x := by
    simp [pd, fderiv_sub (hf x) (hg x)]
  intro x
  rw [hGauss, pd_sum _ (fun i => hPD (hD i) i.succ)]
  simp only [Fin.sum_univ_three]
  simp only [hAmpere, hSub ((hPD (hH _) _).sub (hPD (hH _) _)) (hPD (hD _) _),
    hSub (hPD (hH _) _) (hPD (hH _) _)]
  norm_num
  have hDcomm (i : Fin 3) := congrFun (pd_pd_comm (hD i) i.succ 0) x
  have hHcomm (i : Fin 3) :=
    congrFun (pd_pd_comm (hH i) (i + 1).succ (i + 2).succ) x
  have h₀ := hHcomm 0
  have h₁ := hHcomm 1
  have h₂ := hHcomm 2
  have d₀ := hDcomm 0
  have d₁ := hDcomm 1
  have d₂ := hDcomm 2
  norm_num at h₀ h₁ h₂ d₀ d₁ d₂
  rw [h₀, h₁, h₂, d₀, d₁, d₂]
  ring

end Coelestis.Electromagnetism
