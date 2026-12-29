import CoelestisStatements.Plasma.WoltjerLevelSetCurl
import CoelestisStatements.Plasma.WoltjerTimeDifferentiation

/-!
# PL-12 · Classical induction on a regular defining-function domain

For smooth ideal fields tangent to a regular compact boundary, the
electromotive field is normal. The quantitative collar of the defining
function makes its curl admissible and gives the weak zero-extension law.
The strong (L²) magnetic evolution stays in the admissible curl space
when the initial field is in it, and conserves helicity. At nonzero initial
helicity the attained minimum bounds the squared norm of the trajectory.

A potential with exact tangential trace gives an explicit admissible
initial field. The geometric characterization of the flux sector by
cut fluxes is separate. Every nonzero signed helicity has an attained
minimum with the weak Beltrami identity.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Metric Set Space
open scoped ContDiff RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

/-- A smooth tangent ideal trajectory with an admissible initial field
conserves its helicity and has an attained fixed-helicity energy minimum.
At zero helicity, the zero field realizes the minimum. -/
theorem woltjer_classical_regular_level_induction_energy_all_helicities (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (v B : ℝ → Field)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Point => v p.1 p.2))
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Point => B p.1 p.2))
    (hTangent : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      ⟪Space.grad ρ x, v t x⟫ = 0 ∧ ⟪Space.grad ρ x, B t x⟫ = 0)
    (hInduction : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x},
      HasDerivAt (fun u => B u x) (Space.curl (fun y => v t y ⨯ₑ₃ B t y) x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (U₀ : WoltjerDomainL2 {x | 0 < ρ x})
    (hInitial : (U₀ : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B t₀)
    (hB₀Mem : U₀ ∈ woltjerDomainCurlSpace {x | 0 < ρ x}) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
        ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
          (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
          ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  sorry

/-- A smooth tangent ideal trajectory with initial field in the admissible
curl space conserves its nonzero initial helicity and has an attained energy
lower bound on a regular bounded defining-function domain. -/
theorem woltjer_classical_regular_level_induction_energy (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (v B : ℝ → Field)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Point => v p.1 p.2))
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Point => B p.1 p.2))
    (hTangent : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      ⟪Space.grad ρ x, v t x⟫ = 0 ∧ ⟪Space.grad ρ x, B t x⟫ = 0)
    (hInduction : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x},
      HasDerivAt (fun u => B u x) (Space.curl (fun y => v t y ⨯ₑ₃ B t y) x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (U₀ : WoltjerDomainL2 {x | 0 < ρ x})
    (hInitial : (U₀ : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B t₀)
    (hB₀Mem : U₀ ∈ woltjerDomainCurlSpace {x | 0 < ρ x})
    (hNonzero : woltjerBoundedHelicity {x | 0 < ρ x} U₀ ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
        ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
          (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
          ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  sorry

/-- The initial curl-space condition follows when the classical initial
field has a smooth potential with exact tangential trace on the boundary. -/
theorem woltjer_classical_regular_level_induction_energy_of_exact_trace (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (v B : ℝ → Field)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Point => v p.1 p.2))
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Point => B p.1 p.2))
    (hTangent : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      ⟪Space.grad ρ x, v t x⟫ = 0 ∧ ⟪Space.grad ρ x, B t x⟫ = 0)
    (hInduction : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x},
      HasDerivAt (fun u => B u x) (Space.curl (fun y => v t y ⨯ₑ₃ B t y) x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (U₀ : WoltjerDomainL2 {x | 0 < ρ x})
    (hInitial : (U₀ : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B t₀)
    (P : Field) (χ : Point → ℝ)
    (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hTrace : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      Space.grad ρ x ⨯ₑ₃ P x = Space.grad ρ x ⨯ₑ₃ Space.grad χ x)
    (hCurlInitial : ∀ x, 0 < ρ x → Space.curl P x = B t₀ x)
    (hNonzero : woltjerBoundedHelicity {x | 0 < ρ x} U₀ ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
        ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
          (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
          ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  sorry

/-- Every nonzero signed helicity on a nonempty regular defining-function
domain has an attained energy minimum. All minimizers satisfy the weak
Beltrami equation. -/
theorem woltjer_regular_level_weak_minimum (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hNonempty : {x | 0 < ρ x}.Nonempty) (h : ℝ) (hh : h ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let IsMinimum := fun B : woltjerDomainCurlSpace Ω =>
      woltjerBoundedHelicity Ω B = h ∧
        ∀ C : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω C = h → ‖B‖ ^ 2 ≤ ‖C‖ ^ 2
    (∃ B, IsMinimum B) ∧
      ∀ B, IsMinimum B → ∀ φ : WoltjerDomainTest Ω,
        (∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫) =
          (‖B‖ ^ 2 / h) * ∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, (φ : Field) x⟫ := by
  sorry

end Coelestis.Plasma
