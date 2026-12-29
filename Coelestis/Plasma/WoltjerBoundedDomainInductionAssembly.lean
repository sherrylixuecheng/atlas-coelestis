import Coelestis.Plasma.WoltjerBoundedDomainMinimumAssembly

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

open Filter Matrix MeasureTheory Metric Set Space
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
  let S := woltjerDomainCurlSpace Ω
  let z := T (D : WoltjerDomainL2 Ω) - G
  have hZ : z ∈ (woltjerTestCurlSpan Ω)ᗮ := by
    apply ((woltjerTestCurlSpan Ω).mem_orthogonal _).2
    have hle : woltjerTestCurlSpan Ω ≤ (ℝ ∙ z)ᗮ := by
      apply Submodule.span_le.mpr
      rintro c ⟨φ, hc⟩
      let F := Coelestis.Electromagnetism.biotSavartField 1 (closure Ω) (Space.curl (φ : Field))
      obtain ⟨hF, hCurlF⟩ := woltjer_biotSavart_of_domain_test_curl Ω hCompact φ
      have hTc : (T c : Field) =ᵐ[volume.restrict Ω] F :=
        woltjer_biotSavart_domain_test_realization Ω T hRealizes φ c hc
      have hEq : ⟪c, G⟫ = ⟪T c, (D : WoltjerDomainL2 Ω)⟫ := by
        rw [L2.inner_def, L2.inner_def]
        calc
          _ = ∫ x in Ω, ⟪Space.curl F x, G x⟫ := by
            apply integral_congr_ae
            filter_upwards [hc] with x hx
            rw [hx]
            change _ = ⟪Space.curl F x, G x⟫
            rw [hCurlF]
          _ = ∫ x in Ω, ⟪F x, (D : WoltjerDomainL2 Ω) x⟫ := hCurl F hF
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [hTc] with x hx
            rw [hx]
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      change ⟪c, T (D : WoltjerDomainL2 Ω) - G⟫ = 0
      rw [inner_sub_right, sub_eq_zero, ← hSym]
      exact hEq.symm
    exact fun c hc => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hc)
  have hSZ : z ∈ Sᗮ := by
    exact (S.mem_orthogonal z).2 fun x hx =>
      (woltjerTestCurlSpan Ω)ᗮ.inner_left_of_mem_orthogonal hZ hx
  change S.orthogonalProjectionOnto (T (D : WoltjerDomainL2 Ω)) = S.orthogonalProjectionOnto G
  rw [← sub_eq_zero, ← map_sub]
  exact S.orthogonalProjectionOnto_apply_of_mem_orthogonal hSZ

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
  let S := woltjerDomainCurlSpace Ω
  obtain ⟨T, _, hTS, _, hRealizes⟩ := woltjer_biotSavart_compact_l2 Ω hΩ.measurableSet R hSub
  let K := woltjerDomainCompression Ω T
  have hPair (x y : S) : ⟪K x, y⟫ = ⟪T (x : WoltjerDomainL2 Ω), (y : WoltjerDomainL2 Ω)⟫ :=
    (woltjer_domain_compression_pairing Ω T).2 x y
  have hSym (x y : S) : ⟪K x, y⟫ = ⟪x, K y⟫ := by
    rw [hPair, hTS, ← real_inner_comm x (K y), hPair, real_inner_comm]
  have hCompact : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Point) (R : ℝ)).of_isClosed_subset isClosed_closure
      (closure_minimal (hSub.trans ball_subset_closedBall) isClosed_closedBall)
  have hHel (A : S) : ⟪K A, A⟫ = woltjerBoundedHelicity Ω (A : WoltjerDomainL2 Ω) := by
    rw [hPair, L2.inner_def, woltjerBoundedHelicity]
    apply integral_congr_ae
    filter_upwards [(hRealizes (A : WoltjerDomainL2 Ω)).2] with x hx
    rw [hx]
  have hDerivZero (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun u => ⟪K (B u), B u⟫) 0 t := by
    have hProj : K (D t) = S.orthogonalProjectionOnto (G t) :=
      woltjer_projected_zero_extension_curl Ω hCompact T hTS (fun f => (hRealizes f).2)
        (G t) (D t) (hInduction t ht)
    have hPerp : ⟪G t, (B t : WoltjerDomainL2 Ω)⟫ = 0 := by
      rw [L2.inner_def]
      calc
        _ = ∫ _ : Point in Ω, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hCross t ht] with x hx
          rw [hx, real_inner_comm]
          exact Space.inner_cross_self ((B t : WoltjerDomainL2 Ω) x) (v t x)
        _ = _ := by simp
    have hFirst : ⟪K (D t), B t⟫ = 0 := by
      rw [hProj, S.inner_orthogonalProjectionOnto_eq_of_mem_right]
      exact hPerp
    have hSecond : ⟪K (B t), D t⟫ = 0 :=
      (hSym (B t) (D t)).trans ((real_inner_comm _ _).trans hFirst)
    have hKD : HasDerivAt (fun u => K (B u)) (K (D t)) t :=
      K.hasFDerivAt.comp_hasDerivAt t (hDeriv t ht)
    simpa only [hFirst, hSecond, zero_add] using hKD.inner ℝ (hDeriv t ht)
  rw [← hHel (B t₁), ← hHel (B t₀)]
  exact hI.is_const_of_deriv_eq_zero hConnected
    (fun t ht => (hDerivZero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDerivZero t ht).deriv) ht₁ ht₀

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
  dsimp only
  obtain ⟨⟨M, hM, hMin⟩, _⟩ :=
    woltjer_bounded_domain_weak_minimum Ω hΩ R hSub _ hNonzero ⟨B t₀, rfl⟩
  refine ⟨M, hM, hMin, fun t ht => ?_⟩
  have hHel := woltjer_bounded_domain_induction_helicity Ω hΩ R hSub I hI hConnected
    B D G v hDeriv hInduction hCross ht₀ ht
  exact ⟨hHel, hMin (B t) hHel⟩

end Coelestis.Plasma
