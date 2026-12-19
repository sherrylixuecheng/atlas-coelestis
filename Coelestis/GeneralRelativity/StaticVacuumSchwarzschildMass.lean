import GRLab.SSRicci
import GRLab.Birkhoff
import Mathlib.Tactic

/-!
# Static areal vacuum has a unique Schwarzschild mass (GR-41)

The coordinate Ricci tensor computation of GRLab gives the radial vacuum
equation throughout a static areal chart. Applying its interval theorem to
that equation produces the Schwarzschild lapse, with the mass uniquely fixed
by its value at any radius in the interval.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GRLab Set Filter
open scoped Topology

/-- The Ricci-flat static areal chart on a nonempty radial interval has a unique Schwarzschild mass. -/
theorem static_areal_ricci_flat_schwarzschild
    {f f₁ f₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD : ∀ r ∈ Ioo a b, HasDerivAt f (f₁ r) r)
    (hD₂ : ∀ r ∈ Ioo a b, HasDerivAt f₁ (f₂ r) r)
    (hF : ∀ r ∈ Ioo a b, f r ≠ 0) (hR : ∀ r ∈ Ioo a b, r ≠ 0)
    (hVac : ∀ x : Fin 4 → ℝ, x 1 ∈ Ioo a b → Real.sin (x 2) ≠ 0 →
      RicciFlatAt (ssMetric f) x) :
    ∃! M : ℝ, ∀ r ∈ Ioo a b, f r = 1 - 2 * M / r := by
  have hEq (r : ℝ) (hr : r ∈ Ioo a b) : 1 - f r - r * f₁ r = 0 := by
    let x : Fin 4 → ℝ := ![0, r, Real.pi / 2, 0]
    have hxr : x 1 = r := rfl
    have hSin : Real.sin (x 2) ≠ 0 := by simp [x]
    have hMem : x 1 ∈ Ioo a b := by rwa [hxr]
    have hN : ∀ᶠ s in 𝓝 (x 1), s ∈ Ioo a b := isOpen_Ioo.mem_nhds hMem
    have h := ricciFlatAt_ss_iff (x := x) (f₂ := f₂)
      (hN.mono hD) (hN.mono hF) (hN.mono hR) (hD₂ _ hMem) hSin
    simpa only [hxr] using (h.mp (hVac x hMem hSin)).2
  obtain ⟨M, hM⟩ := exists_mass_of_areal_vacuum hab hD hEq hR
  refine ⟨M, hM, ?_⟩
  intro M' hM'
  obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hab
  have h := (hM' r hr).symm.trans (hM r hr)
  field_simp [hR r hr] at h
  linarith

end Coelestis.GeneralRelativity
