import CoelestisStatements.Plasma.WoltjerBoundedDomainMinimumAssembly

/-!
# PL-12 · Weak zero-extension induction on a bounded domain

The magnetic field is a differentiable curve in the closed span of
interior test curls. The electromotive field is `v × B` almost
everywhere. The induction law is posed against globally (C^1) test
fields, with both integrals over the domain. This expresses that the
curl of the zero extension of the electromotive field has no boundary
term and equals the zero-extended magnetic time derivative.

Symmetry and the classical Biot–Savart inverse on interior test
currents give the projected induction law. Pointwise orthogonality
then conserves the Biot–Savart helicity. At nonzero initial helicity,
the conserved level has an attaining squared-field minimum.

The zero-extension boundary condition is explicit. Its derivation
from classical tangency on general smooth boundaries is separate.
References: Woltjer, PNAS 44, 489–491 (1958), doi:10.1073/pnas.44.6.489;
Faraco and Lindberg, Commun. Math. Phys. 373, 707–738 (2020),
doi:10.1007/s00220-019-03422-7, §1 for the distinction from weak resistive limits.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open Matrix MeasureTheory Metric Set Space
open scoped RealInnerProductSpace NNReal

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

/-- Zero-extension curl induction, tested by all globally (C^1) fields. -/
def WoltjerZeroExtensionCurl (Ω : Set Point) (G D : WoltjerDomainL2 Ω) : Prop :=
  ∀ a : Field, ContDiff ℝ 1 a →
    (∫ x in Ω, ⟪Space.curl a x, G x⟫) = ∫ x in Ω, ⟪a x, D x⟫

/-- The compressed inverse takes a zero-extension curl to the orthogonal
projection of its potential. -/
theorem woltjer_projected_zero_extension_curl (Ω : Set Point)
    (hCompact : IsCompact (closure Ω))
    (T : WoltjerDomainL2 Ω →L[ℝ] WoltjerDomainL2 Ω)
    (hSym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hRealizes : ∀ f : WoltjerDomainL2 Ω, (T f : Field) =ᵐ[volume.restrict Ω]
      fun x => Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Field) x)
    (G : WoltjerDomainL2 Ω) (D : woltjerDomainCurlSpace Ω)
    (hCurl : WoltjerZeroExtensionCurl Ω G D) :
    woltjerDomainCompression Ω T D = (woltjerDomainCurlSpace Ω).orthogonalProjectionOnto G := by
  sorry

/-- Biot–Savart helicity is constant along weak zero-extension ideal
induction on the admissible subspace. -/
theorem woltjer_bounded_domain_induction_helicity (Ω : Set Point) (hΩ : IsOpen Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (B D : ℝ → woltjerDomainCurlSpace Ω) (G : ℝ → WoltjerDomainL2 Ω)
    (v : ℝ → Field)
    (hDeriv : ∀ t ∈ I, HasDerivAt B (D t) t)
    (hInduction : ∀ t ∈ I, WoltjerZeroExtensionCurl Ω (G t) (D t))
    (hCross : ∀ t ∈ I, (G t : Field) =ᵐ[volume.restrict Ω]
      fun x => v t x ⨯ₑ₃ (B t : WoltjerDomainL2 Ω) x)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    woltjerBoundedHelicity Ω (B t₁) = woltjerBoundedHelicity Ω (B t₀) := by
  sorry

/-- The conserved nonzero helicity level has an attaining squared-field
minimum, which bounds the squared field at every time of the trajectory. -/
theorem woltjer_bounded_domain_induction_energy (Ω : Set Point) (hΩ : IsOpen Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (B D : ℝ → woltjerDomainCurlSpace Ω) (G : ℝ → WoltjerDomainL2 Ω)
    (v : ℝ → Field)
    (hDeriv : ∀ t ∈ I, HasDerivAt B (D t) t)
    (hInduction : ∀ t ∈ I, WoltjerZeroExtensionCurl Ω (G t) (D t))
    (hCross : ∀ t ∈ I, (G t : Field) =ᵐ[volume.restrict Ω]
      fun x => v t x ⨯ₑ₃ (B t : WoltjerDomainL2 Ω) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hNonzero : woltjerBoundedHelicity Ω (B t₀) ≠ 0) :
    let h := woltjerBoundedHelicity Ω (B t₀)
    ∃ M : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω M = h ∧
      (∀ C : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
      ∀ t ∈ I, woltjerBoundedHelicity Ω (B t) = h ∧ ‖M‖ ^ 2 ≤ ‖B t‖ ^ 2 := by
  sorry

end Coelestis.Plasma
