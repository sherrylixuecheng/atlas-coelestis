import Coelestis.Plasma.WoltjerGeneralGaugeFlowAssembly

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
open scoped ContDiff RealInnerProductSpace NNReal

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

private theorem admissible_weak_potential_unique (Ω : Set Point)
    (hK : IsCompact (closure Ω)) (B : WoltjerDomainL2 Ω) (A P : woltjerDomainCurlSpace Ω)
    (hA : WoltjerWeakVectorPotential Ω A B) (hP : WoltjerWeakVectorPotential Ω P B) : A = P := by
  let G : WoltjerDomainL2 Ω := (A : WoltjerDomainL2 Ω) - (P : WoltjerDomainL2 Ω)
  have hGMem : G ∈ woltjerDomainCurlSpace Ω := (woltjerDomainCurlSpace Ω).sub_mem A.property P.property
  have hAdd : WoltjerWeakVectorPotential Ω ((P : WoltjerDomainL2 Ω) + G) B := by
    dsimp only [G]
    rw [add_comm (P : WoltjerDomainL2 Ω), sub_add_cancel]
    exact hA
  have hG := (woltjer_weak_potential_add_iff Ω hK P B G hP).mp hAdd
  have hSelf := (woltjer_domain_curl_space_iff_weak_curl_free_orthogonal Ω hK G).mp hGMem G hG
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hSelf))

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
  let Ω : Set Point := {x | 0 < ρ x}
  let S := woltjerDomainCurlSpace Ω
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  obtain ⟨⟨A, hA, hMin⟩, hWeak⟩ := woltjer_regular_level_weak_minimum ρ hρ hK hReg hNonempty h hh
  let m := ‖(A : S)‖ ^ 2
  have hM : 0 < m := by
    have hn : A ≠ 0 := by
      intro hz
      rw [hz] at hA
      apply hh
      refine hA.symm.trans ?_
      change woltjerBoundedHelicity Ω (0 : WoltjerDomainL2 Ω) = 0
      rw [woltjerBoundedHelicity, ← integral_zero Point ℝ (μ := volume.restrict Ω)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin 3)) (p := 2)
        (μ := volume.restrict Ω)] with x hx
      simp only [hx, Pi.zero_apply, inner_zero_right]
    exact pow_pos (norm_pos_iff.mpr hn) 2
  refine ⟨m, hM, ⟨A, hA, rfl⟩, fun C hC => ⟨hMin C hC, ?_⟩⟩
  constructor
  · intro hEq φ
    have hCmin : ∀ D : S, woltjerBoundedHelicity Ω D = h → ‖C‖ ^ 2 ≤ ‖D‖ ^ 2 :=
      fun D hD => hEq.trans_le (hMin D hD)
    simpa only [hEq] using hWeak C ⟨hC, hCmin⟩ φ
  · intro hEq
    obtain ⟨r, hr, hrBound⟩ := hK.isBounded.exists_pos_norm_lt
    let R : ℝ≥0 := ⟨r, hr.le⟩
    have hSub : Ω ⊆ ball (0 : Point) (R : ℝ) :=
      fun _ hx => mem_ball_zero_iff.mpr (hrBound _ (subset_closure hx))
    obtain ⟨T, _, hSym, _, hRealizes⟩ := woltjer_biotSavart_compact_l2 Ω hΩ.measurableSet R hSub
    let K := woltjerDomainCompression Ω T
    let P : S := (h / m) • C
    have hP : WoltjerWeakVectorPotential Ω P C := by
      intro φ
      have he : ((P : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω]
          (h / m) • ((C : WoltjerDomainL2 Ω) : Field) := Lp.coeFn_smul _ _
      calc
        _ = (h / m) * ∫ x in Ω, ⟪(C : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [he] with x hx
          rw [hx, Pi.smul_apply, real_inner_smul_left]
        _ = _ := by
          have hc : (h / m) * (m / h) = 1 := by field_simp [hh, hM.ne']
          rw [hEq φ, ← mul_assoc, hc, one_mul]
    have hKpot : WoltjerWeakVectorPotential Ω (K C) C :=
      woltjer_compressed_biotSavart_weak_curl Ω hK T hSym
        (woltjer_biotSavart_domain_test_realization Ω T (fun f => (hRealizes f).2)) C
    have hEig : K C = P := admissible_weak_potential_unique Ω hK C (K C) P hKpot hP
    have hHel : ⟪K C, C⟫ = woltjerBoundedHelicity Ω C := by
      rw [(woltjer_domain_compression_pairing Ω T).2 C C, L2.inner_def, woltjerBoundedHelicity]
      exact integral_congr_ae ((hRealizes (C : WoltjerDomainL2 Ω)).2.mono fun x hx =>
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ⟪z, (C : WoltjerDomainL2 Ω) x⟫) hx)
    have hEnergy : (h / m) * ‖C‖ ^ 2 = h := by
      calc
        _ = ⟪K C, C⟫ := by rw [hEig, show P = (h / m) • C by rfl,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        _ = _ := hHel.trans hC
    apply (mul_left_cancel₀ (div_ne_zero hh hM.ne'))
    rw [hEnergy, div_mul_cancel₀ _ hM.ne']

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
  let Ω : Set Point := {x | 0 < ρ x}
  let h := woltjerBoundedHelicity Ω U₀
  have hNE : Ω.Nonempty := by
    by_contra hno
    have hEmpty : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hno
    apply hNonzero
    let f (x : Point) := ⟪Coelestis.Electromagnetism.biotSavartField 1 Ω (U₀ : Field) x, U₀ x⟫
    change (∫ x, f x ∂(volume.restrict Ω)) = 0
    have hMeasure : (volume : Measure Point).restrict Ω = 0 := by simp [hEmpty]
    exact (congrArg (fun μ : Measure Point => ∫ x, f x ∂μ) hMeasure).trans (integral_zero_measure f)
  obtain ⟨A, D, hInit, hPath, hDeriv, hGauge, _, _, _, hFlow⟩ :=
    woltjer_classical_regular_level_induction_energy_of_gauge_independent ρ hρ hK hReg
      I hI hConnected v B hv hB hTangent hInduction ht₀ U₀ hInitial hDiv₀ hGauge₀
  obtain ⟨m, hm, hAttain, hMin⟩ :=
    woltjer_regular_level_force_free_minimizer_iff ρ hρ hK hReg hNE h hNonzero
  exact ⟨A, D, hInit, hPath, hDeriv, fun t ht => (hFlow t ht).1, hGauge, m, hm, hAttain,
    fun t ht => (hMin (A t) (hFlow t ht).1).1, hMin⟩

end Coelestis.Plasma
