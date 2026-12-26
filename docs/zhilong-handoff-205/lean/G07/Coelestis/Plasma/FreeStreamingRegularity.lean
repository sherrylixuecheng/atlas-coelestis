import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Free-streaming decay is as fast as the initial velocity regularity (PL-16)

For the free Vlasov flow on the torus the Fourier coefficients satisfy
`f̂(t, k, η) = ĥ(k, η + k t)`, so the density mode is `ρ̂_k(t) = ĥ(k, k t)`. A Gevrey weight on the
data gives the matching stretched-exponential decay. The converse direction is sharp: for
`0 < σ < s` the profile `exp (-|η|^σ)` has a density mode that no bound
`C exp (-λ t^s)`, `λ > 0`, controls. Hence in the free case the regularity index of the data cannot
be lowered in a Landau-damping statement with a fixed decay index.

Setting: one Fourier mode with real frequencies; the transport formula is the definition.
Proof sketch: evaluate at `η = k t`; compare the powers `t^σ` and `t^s`.
Not covered: the interaction term and any part of the nonlinear theorem.
Catalogue id: PL-16. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter

namespace Coelestis.Plasma

/-- Density mode `k` of the free flow with initial Fourier coefficients `h`. -/
def freeDensityMode (h : ℝ → ℝ → ℂ) (k t : ℝ) : ℂ := h k (k * t)

/-- Gevrey decay of the data in frequency gives decay of the density mode in time. -/
theorem freeDensityMode_decay {h : ℝ → ℝ → ℂ} {C lam s k : ℝ}
    (hGevrey : ∀ η, ‖h k η‖ ≤ C * Real.exp (-lam * |η| ^ s)) (t : ℝ) :
    ‖freeDensityMode h k t‖ ≤ C * Real.exp (-lam * |k * t| ^ s) :=
  hGevrey (k * t)

/-- Data of lower Gevrey index produce a density mode without the faster decay. -/
theorem freeDensityMode_no_faster_decay {σ s lam k : ℝ} (hσ : 0 < σ) (hs : σ < s)
    (hlam : 0 < lam) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖freeDensityMode (fun _ η => ((Real.exp (-|η| ^ σ) : ℝ) : ℂ)) k t‖ ≤
        C * Real.exp (-lam * t ^ s) := by
  rintro ⟨C, hC⟩
  have hBound (t : ℝ) (ht : 0 ≤ t) : Real.exp (lam * t ^ s - |k * t| ^ σ) ≤ C := by
    have h := hC t ht
    unfold freeDensityMode at h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    have hScaled := mul_le_mul_of_nonneg_right h (Real.exp_pos (lam * t ^ s)).le
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add] at hScaled
    have hCancel : -lam * t ^ s + lam * t ^ s = 0 := by ring
    rw [hCancel, Real.exp_zero, mul_one] at hScaled
    rwa [show lam * t ^ s - |k * t| ^ σ = -|k * t| ^ σ + lam * t ^ s by ring]
  have hCPos : 0 < C := (Real.exp_pos _).trans_le (hBound 0 le_rfl)
  obtain ⟨t, hLarge, hOne⟩ :=
    (((tendsto_rpow_atTop (sub_pos.mpr hs)).eventually_ge_atTop ((C + |k| ^ σ) / lam)).and
      (eventually_ge_atTop (1 : ℝ))).exists
  have ht : 0 < t := one_pos.trans_le hOne
  rw [div_le_iff₀ hlam] at hLarge
  have hSplit : t ^ s = t ^ σ * t ^ (s - σ) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hProduct : |k * t| ^ σ = |k| ^ σ * t ^ σ := by
    rw [abs_mul, abs_of_pos ht, Real.mul_rpow (abs_nonneg k) ht.le]
  have hPower : 1 ≤ t ^ σ := Real.one_le_rpow hOne hσ.le
  have hExponent : C ≤ lam * t ^ s - |k * t| ^ σ := by
    rw [hSplit, hProduct]
    have h₁ : C ≤ t ^ (s - σ) * lam - |k| ^ σ := by linarith
    calc C = 1 * C := (one_mul C).symm
      _ ≤ t ^ σ * (t ^ (s - σ) * lam - |k| ^ σ) :=
        mul_le_mul hPower h₁ hCPos.le (zero_le_one.trans hPower)
      _ = lam * (t ^ σ * t ^ (s - σ)) - |k| ^ σ * t ^ σ := by ring
  have hExp := Real.add_one_le_exp (lam * t ^ s - |k * t| ^ σ)
  linarith [hBound t ht.le]

end Coelestis.Plasma
