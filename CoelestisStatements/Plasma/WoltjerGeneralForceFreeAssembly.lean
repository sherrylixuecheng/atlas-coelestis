import CoelestisStatements.Plasma.WoltjerGeneralGaugeFlowAssembly

/-!
# PL-12 · Classical helicity and sharp weak force-free minima

On a nonempty bounded regular defining-function domain, a nonzero signed
helicity has an attained squared-field minimum. Among fields with that
helicity, minimizers are precisely the weak curl eigenfields at the
optimal signed coefficient. Smooth ideal induction with an initially
gauge-independent helicity preserves that helicity in every weak gauge.

The variational and ideal-invariance setting follows Woltjer
(DOI 10.1073/pnas.44.6.489). It does not model Taylor's resistive
relaxation or the separately constrained nonzero-flux sector.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Metric Set Space
open scoped ContDiff RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

/-- The eigenvalue is the signed ratio of the attained squared-field
minimum to the prescribed helicity. A different curl eigenvalue at the
same helicity need not describe a minimum. -/
theorem woltjer_regular_level_force_free_minimizer_iff (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hNonempty : {x | 0 < ρ x}.Nonempty) (h : ℝ) (hh : h ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    ∃ m : ℝ, 0 < m ∧
      (∃ A : S, woltjerBoundedHelicity Ω A = h ∧ ‖A‖ ^ 2 = m) ∧
      ∀ C : S, woltjerBoundedHelicity Ω C = h → m ≤ ‖C‖ ^ 2 ∧
        (‖C‖ ^ 2 = m ↔ ∀ φ : WoltjerDomainTest Ω,
          (∫ x in Ω, ⟪(C : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫) =
            (m / h) * ∫ x in Ω, ⟪(C : WoltjerDomainL2 Ω) x, (φ : Field) x⟫) := by
  sorry

/-- One classical-domain statement joins conservation in every weak
gauge to attained energy and the optimal weak force-free equation. -/
theorem woltjer_classical_regular_level_helicity_and_force_free_minimum
    (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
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
    (hDiv₀ : ∀ x, 0 < ρ x → Space.div (B t₀) x = 0)
    (hGauge₀ : ∀ A P : WoltjerDomainL2 {x | 0 < ρ x},
      WoltjerWeakVectorPotential {x | 0 < ρ x} A U₀ →
      WoltjerWeakVectorPotential {x | 0 < ρ x} P U₀ → ⟪A, U₀⟫ = ⟪P, U₀⟫)
    (hNonzero : woltjerBoundedHelicity {x | 0 < ρ x} U₀ ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
      (∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h) ∧
      (∀ t ∈ I, ∃ P : WoltjerDomainL2 Ω, WoltjerWeakVectorPotential Ω P (A t) ∧
        ∀ Q : WoltjerDomainL2 Ω, WoltjerWeakVectorPotential Ω Q (A t) →
          ⟪Q, (A t : WoltjerDomainL2 Ω)⟫ = h) ∧
      ∃ m : ℝ, 0 < m ∧
        (∃ M : S, woltjerBoundedHelicity Ω M = h ∧ ‖M‖ ^ 2 = m) ∧
        (∀ t ∈ I, m ≤ ‖A t‖ ^ 2) ∧
        ∀ C : S, woltjerBoundedHelicity Ω C = h → m ≤ ‖C‖ ^ 2 ∧
          (‖C‖ ^ 2 = m ↔ ∀ φ : WoltjerDomainTest Ω,
            (∫ x in Ω, ⟪(C : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫) =
              (m / h) * ∫ x in Ω, ⟪(C : WoltjerDomainL2 Ω) x, (φ : Field) x⟫) := by
  sorry

end Coelestis.Plasma
