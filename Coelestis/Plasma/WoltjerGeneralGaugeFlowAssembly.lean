import Coelestis.Plasma.WoltjerEnclosingBallGauge
import Coelestis.Plasma.WoltjerClassicalLevelSetFlowAssembly

/-!
# PL-12 · Classical induction and ordinary helicity in every weak gauge

On an arbitrary bounded regular level domain, an initially solenoidal
tangent field has a weak vector potential. Independence of its ordinary
helicity pairing from the weak potential supplies the curl-space
membership needed for ideal induction. The theorem then gives a
strong magnetic trajectory, conservation in every weak gauge, and
attainment of the fixed-helicity energy minimum.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set Space
open scoped ContDiff RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

theorem woltjer_classical_regular_level_induction_energy_of_gauge_independent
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
      WoltjerWeakVectorPotential {x | 0 < ρ x} P U₀ → ⟪A, U₀⟫ = ⟪P, U₀⟫) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
      (∀ t ∈ I, ∃ P : WoltjerDomainL2 Ω, WoltjerWeakVectorPotential Ω P (A t) ∧
        ∀ Q : WoltjerDomainL2 Ω, WoltjerWeakVectorPotential Ω Q (A t) →
          ⟪Q, (A t : WoltjerDomainL2 Ω)⟫ = h) ∧
      ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
        (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
        ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  let Ω : Set Point := {x | 0 < ρ x}
  have hOpen : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  have hSlice : ContDiff ℝ 1 (B t₀) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hMem := (woltjer_regular_level_admissible_iff_gauge_independent ρ hρ hK hReg
    (B t₀) hSlice hDiv₀ (fun x hx h0 => (hTangent t₀ ht₀ x hx h0).2) U₀ hInitial).mpr hGauge₀
  obtain ⟨A, D, hA₀, hA, hD, M, hM, hMin, hE⟩ :=
    woltjer_classical_regular_level_induction_energy_all_helicities ρ hρ hK hReg I hI hConnected
      v B hv hB hTangent hInduction ht₀ U₀ hInitial hMem
  refine ⟨A, D, hA₀, hA, hD, ?_, M, hM, hMin, hE⟩
  intro t ht
  obtain ⟨P, hP, hGauge⟩ := woltjer_biotSavart_ordinary_weak_helicity Ω hOpen hK (A t)
  exact ⟨P, hP, fun Q hQ => (hGauge Q hQ).trans (hE t ht).1⟩

end Coelestis.Plasma
