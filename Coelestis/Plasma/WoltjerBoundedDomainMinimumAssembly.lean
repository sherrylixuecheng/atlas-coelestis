import Coelestis.Plasma.WoltjerBiotSavartL2
import Coelestis.Plasma.WoltjerBoundedDomainBiotSavart
import Coelestis.Plasma.WoltjerSignedCompactMinimum

/-!
# PL-12 · Bounded-domain fixed-helicity weak minima

On a bounded open set, use the closed (L^2) span of curls of smooth
interior test potentials. The helicity is the pairing with the
unit-permeability Biot–Savart field. At any feasible nonzero signed
helicity, the squared (L^2) norm attains its minimum. Every minimizing
field is weakly Beltrami with constant squared norm divided by helicity.
The compact symmetric Biot–Savart realization and its exact weak
inverse after compression feed the signed spectral variational theorem.

The identification of this closed space by boundary traces and
topological cut fluxes, and ideal-evolution helicity conservation on a
bounded domain, are separate.

References: Woltjer, PNAS 44, 489–491 (1958), doi:10.1073/pnas.44.6.489;
Cantarella et al., J. Math. Phys. 41, 5615–5641 (2000), doi:10.1063/1.533429.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Coelestis.Electromagnetism Filter MeasureTheory Metric Set Space
open scoped RealInnerProductSpace NNReal

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

/-- Helicity given by the unit-permeability Biot–Savart pairing. -/
noncomputable def woltjerBoundedHelicity (Ω : Set Point) (B : WoltjerDomainL2 Ω) : ℝ :=
  ∫ x in Ω, ⟪Coelestis.Electromagnetism.biotSavartField 1 Ω (B : Field) x, B x⟫

/-- Attainment at feasible nonzero helicity, and the weak Beltrami identity
for every minimizer in the closed span of interior test curls. -/
theorem woltjer_bounded_domain_weak_minimum (Ω : Set Point) (hΩ : IsOpen Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R) (h : ℝ) (hh : h ≠ 0)
    (hFeasible : ∃ B : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω B = h) :
    let IsMinimum := fun B : woltjerDomainCurlSpace Ω =>
      woltjerBoundedHelicity Ω B = h ∧
        ∀ C : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω C = h → ‖B‖ ^ 2 ≤ ‖C‖ ^ 2
    (∃ B, IsMinimum B) ∧
      ∀ B, IsMinimum B → ∀ φ : WoltjerDomainTest Ω,
        (∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫) =
          (‖B‖ ^ 2 / h) * ∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, (φ : Field) x⟫ := by
  let S := woltjerDomainCurlSpace Ω
  obtain ⟨T, hTC, hTS, _, hRealizes⟩ := woltjer_biotSavart_compact_l2 Ω hΩ.measurableSet R hSub
  let K := woltjerDomainCompression Ω T
  have hPair (x y : S) : ⟪K x, y⟫ = ⟪T (x : WoltjerDomainL2 Ω), (y : WoltjerDomainL2 Ω)⟫ :=
    (woltjer_domain_compression_pairing Ω T).2 x y
  have hKC : IsCompactOperator K := (woltjer_domain_compression_pairing Ω T).1 hTC
  have hKS (x y : S) : ⟪K x, y⟫ = ⟪x, K y⟫ := by
    rw [hPair, hTS, ← real_inner_comm x (K y), hPair, real_inner_comm]
  have hHel (B : S) : ⟪K B, B⟫ = woltjerBoundedHelicity Ω (B : WoltjerDomainL2 Ω) := by
    rw [hPair, L2.inner_def, woltjerBoundedHelicity]
    apply integral_congr_ae
    filter_upwards [(hRealizes (B : WoltjerDomainL2 Ω)).2] with x hx
    rw [hx]
  have hFeasibleK : ∃ B : S, ⟪K B, B⟫ = h := by
    obtain ⟨B, hB⟩ := hFeasible
    exact ⟨B, (hHel B).trans hB⟩
  let L := woltjerSignedRayleighEdge K h
  let s : ℝ := if h < 0 then -1 else 1
  obtain ⟨_, ⟨A, hAh, hAE⟩, hSharp⟩ :=
    woltjer_compact_signed_helicity_minimum K hKC hKS h hh hFeasibleK
  dsimp only
  refine ⟨⟨A, (hHel A).symm.trans hAh, fun C hCh =>
    hAE.trans_le (hSharp C ((hHel C).trans hCh)).1⟩, ?_⟩
  intro B hB φ
  have hBh : ⟪K B, B⟫ = h := (hHel B).trans hB.1
  have hBLe : ‖B‖ ^ 2 ≤ |h| / L := (hB.2 A ((hHel A).symm.trans hAh)).trans_eq hAE
  have hBE : ‖B‖ ^ 2 = |h| / L := hBLe.antisymm (hSharp B hBh).1
  have hEigen : K B = (s * L) • B := (hSharp B hBh).2.mp hBE
  have hRay : h = (s * L) * ‖B‖ ^ 2 := by
    rw [← hBh, hEigen, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hCompact : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Point) (R : ℝ)).of_isClosed_subset isClosed_closure
      (closure_minimal (hSub.trans ball_subset_closedBall) isClosed_closedBall)
  have hWeak := woltjer_compressed_biotSavart_weak_curl Ω hCompact T hTS
    (woltjer_biotSavart_domain_test_realization Ω T (fun f => (hRealizes f).2)) B φ
  have hEigenAmbient : (K B : WoltjerDomainL2 Ω) = (s * L) • (B : WoltjerDomainL2 Ω) :=
    congrArg (fun B : S => (B : WoltjerDomainL2 Ω)) hEigen
  have hEigenAE : ((K B : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω]
      ((s * L) • ((B : WoltjerDomainL2 Ω) : Field)) := by
    rw [hEigenAmbient]
    exact Lp.coeFn_smul _ _
  let X := ∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫
  let Y := ∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, (φ : Field) x⟫
  have hScaled : (s * L) * X = Y := by
    dsimp only [X]
    rw [← integral_const_mul]
    refine (integral_congr_ae ?_).trans hWeak
    filter_upwards [hEigenAE] with x hx
    rw [hx, Pi.smul_apply, real_inner_smul_left]
  change X = (‖B‖ ^ 2 / h) * Y
  have hTimes : h * X = ‖B‖ ^ 2 * Y := by
    rw [hRay, ← hScaled]
    ring
  calc
    X = (h * X) / h := by field_simp [hh]
    _ = _ := by rw [hTimes]; ring

end Coelestis.Plasma
