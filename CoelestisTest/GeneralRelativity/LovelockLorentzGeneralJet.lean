import Coelestis.GeneralRelativity.LovelockLorentzGeneralJet
import CoelestisTest.GeneralRelativity.LovelockLorentzNormalSlice

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity
open scoped Matrix ContDiff

/-! ### Known answers -/

/-- The flat Lorentzian jet is a Lorentzian jet. -/
example : LovelockLorentzJet ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) :=
  lovelockLorentzJet_of_signature _ (lovelockEta_signature 0)

/-- The symmetric perturbation `X = (1/10)(e₀₁ + e₁₀)` (a first-order boost). -/
noncomputable def boostPert : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 / 10 else 0

/-- The antisymmetric perturbation `Y = (1/10)(e₀₁ − e₁₀)`. -/
noncomputable def twistPert : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => if a = 0 ∧ b = 1 then 1 / 10 else if a = 1 ∧ b = 0 then -(1 / 10) else 0

theorem etaDist_add (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ a, ∑ b, ((lovelockMinkowski + M) a b - lovelockEta 0 a b) ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.add_apply, lovelockMinkowski, add_sub_cancel_left]

/-- `lovelock_lorentzSignature_of_etaDist` at the symmetric, non-diagonal matrix `η + (1/10)(e₀₁ + e₁₀)`: signature `(1, 3)`. -/
example : LovelockLorentzSignature (lovelockMinkowski + boostPert) := by
  refine lovelock_lorentzSignature_of_etaDist 0 _ ?_ ?_
  · refine Matrix.IsHermitian.add ?_ ?_
    · exact Matrix.isHermitian_diagonal _
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [boostPert, Matrix.conjTranspose_apply]
  · rw [etaDist_add]
    simp [boostPert, Fin.sum_univ_four]
    norm_num

/-- A Lorentzian jet whose metric part is not symmetric: `g = η + (1/10)(e₀₁ − e₁₀)`. -/
example : LovelockLorentzJet ((lovelockMinkowski + twistPert, 0, 0) : LovelockJet (Fin 4)) := by
  apply lovelockLorentzJet_of_etaDist 0
  show ∑ a, ∑ b, ((lovelockMinkowski + twistPert) a b - lovelockEta 0 a b) ^ 2 < 1 / 4
  rw [etaDist_add]
  simp [twistPert, Fin.sum_univ_four]
  norm_num

/-- The cut-off is the identity on the flat Lorentzian slice. -/
example (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockEtaCut 0 ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) = (lovelockMinkowski, 0, Q) :=
  lovelockEtaCut_base 0 _ rfl

/-! ### Witness: the (symmetrised) Einstein tensor of the jet on Lorentzian jets -/

theorem jetEinstein_contDiffAt_of_det (J₀ : LovelockJet (Fin 4)) (h : (Matrix.of J₀.1).det ≠ 0)
    (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun J : LovelockJet (Fin 4) => lovelockJetEinstein J i j) J₀ := by
  have hinv : ContDiffAt ℝ ∞ (fun J : LovelockJet (Fin 4) => fun p q => (Matrix.of J.1)⁻¹ p q) J₀ :=
    contDiffAt_pi.2 fun p => contDiffAt_pi.2 fun q => lovelock_contDiffAt_inv J₀ h p q
  have heq : (fun J : LovelockJet (Fin 4) => lovelockJetEinstein J i j) =
      (fun x : LovelockJet (Fin 4) × (Fin 4 → Fin 4 → ℝ) => lovelockEinsteinH x.1 x.2 i j) ∘
        (fun J : LovelockJet (Fin 4) => (J, fun p q => (Matrix.of J.1)⁻¹ p q)) := by
    funext J
    simp only [Function.comp, lovelockEinsteinH, lovelockRiemannH, lovelockJetEinstein,
      lovelockJetScalar, lovelockJetRicci, lovelockJetRiemann]
  rw [heq]
  exact ContDiffAt.comp J₀ (lovelockEinsteinH_contDiff i j).contDiffAt (contDiffAt_id.prodMk hinv)

theorem einsteinSym_contDiffAt (J₀ : LovelockJet (Fin 4)) (h : (Matrix.of J₀.1).det ≠ 0)
    (i j : Fin 4) : ContDiffAt ℝ ∞ (lovelockJetEinsteinSym i j) J₀ :=
  ((jetEinstein_contDiffAt_of_det J₀ h i j).add (jetEinstein_contDiffAt_of_det J₀ h j i)).div_const 2

theorem einsteinSym_contDiffOn (i j : Fin 4) :
    ContDiffOn ℝ ∞ (lovelockJetEinsteinSym i j) {J | LovelockLorentzJet J} :=
  fun J hJ => (einsteinSym_contDiffAt J hJ.1 i j).contDiffWithinAt

/-- At a jet `(η, 0, Q)` the symmetrised jet Einstein tensor is round 11's `einsteinEtaSym`. -/
theorem einsteinSym_slice (K : LovelockJet (Fin 4)) (h1 : K.1 = lovelockMinkowski) (h2 : K.2.1 = 0)
    (i j : Fin 4) : lovelockJetEinsteinSym i j K = einsteinEtaSym i j K := by
  have hR : lovelockJetRiemann K = lovelockRiemannJet K.2.2 := by
    funext a b c d
    simp [lovelockJetRiemann, lovelockJetChristoffel, h2]
  simp only [lovelockJetEinsteinSym, einsteinEtaSym, lovelockJetEinstein_minkowski K h1, hR]

theorem einsteinSym_natural (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin 4) :
    lovelockJetEinsteinSym i j (lovelockMetricJet (lovelockPullback
      (lovelockBasePolyMetric lovelockMinkowski q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        lovelockJetEinsteinSym k l (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)) := by
  have hP := lovelockMetricJet_cubicPullback_base lovelockMinkowski (lovelockEta_symm 0) q c h23 h34
  have e1 : (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
      (lovelockCubicChange c))).1 = lovelockMinkowski := by
    rw [hP]
    funext a b
    simp [lovelockBasePolyJet, lovelockBasePolyMetric, lovelockCoordChangeJet]
  have e1' : (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski q 0)
      (lovelockCubicChange c))).2.1 = 0 := by
    rw [hP]
    funext a b e
    simp [lovelockBasePolyJet, lovelockPolyFirst, lovelockCoordChangeJet]
  have e2 : (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)).1 = lovelockMinkowski := by
    rw [lovelockMetricJet_basePolyMetric]
    funext a b
    simp [lovelockBasePolyJet, lovelockBasePolyMetric]
  have e2' : (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)).2.1 = 0 := by
    rw [lovelockMetricJet_basePolyMetric]
    funext a b e
    simp [lovelockBasePolyJet, lovelockPolyFirst]
  rw [einsteinSym_slice _ e1 e1']
  simp only [einsteinSym_slice _ e2 e2']
  exact einsteinEtaSym_natural q c h23 h34 i j

/-- Christoffel-squared term of a jet with indices raised by `η`. -/
noncomputable def chrSqEta (V : LovelockJet (Fin 4)) (a b c d : Fin 4) : ℝ :=
  ∑ p, ∑ q, lovelockMinkowski p q * (lovelockJetChristoffel V p b c * lovelockJetChristoffel V q a d -
    lovelockJetChristoffel V p b d * lovelockJetChristoffel V q a c)

theorem jetRiemann_eta_line (J₀ V : LovelockJet (Fin 4)) (h1 : J₀.1 = lovelockMinkowski)
    (h2 : J₀.2.1 = 0) (hV : V.1 = 0) (s : ℝ) :
    lovelockJetRiemann (J₀ + s • V) =
      lovelockRiemannJet J₀.2.2 + s • lovelockRiemannJet V.2.2 + (s ^ 2) • chrSqEta V := by
  have hs1 : (J₀ + s • V).1 = lovelockMinkowski := by
    funext a b
    show J₀.1 a b + s * V.1 a b = lovelockMinkowski a b
    rw [h1, hV]
    simp
  have hinv : (Matrix.of (J₀ + s • V).1)⁻¹ = lovelockMinkowski := by
    rw [hs1]
    exact lovelockEta_inv 0
  have hchr : ∀ m k i, lovelockJetChristoffel (J₀ + s • V) m k i =
      s * lovelockJetChristoffel V m k i := by
    intro m k i
    have hP : ∀ a b e, (J₀ + s • V).2.1 a b e = s * V.2.1 a b e := by
      intro a b e
      show J₀.2.1 a b e + s * V.2.1 a b e = s * V.2.1 a b e
      rw [h2]
      simp
    simp only [lovelockJetChristoffel, hP]
    ring
  have hQ : (J₀ + s • V).2.2 = fun a b e f => J₀.2.2 a b e f + s * V.2.2 a b e f := rfl
  funext a b c d
  simp only [lovelockJetRiemann, hinv, hchr, hQ, lovelockRiemannJet_add_mul, chrSqEta,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem einsteinSym_eta_line (J₀ V : LovelockJet (Fin 4)) (h1 : J₀.1 = lovelockMinkowski)
    (h2 : J₀.2.1 = 0) (hV : V.1 = 0) (s : ℝ) (i j : Fin 4) :
    lovelockJetEinsteinSym i j (J₀ + s • V) =
      einsteinEtaSym i j J₀ + s * einsteinEtaSym i j (0, 0, V.2.2) +
        s ^ 2 * ((lovelockMinkowskiEinstein (chrSqEta V) i j +
          lovelockMinkowskiEinstein (chrSqEta V) j i) / 2) := by
  have hs1 : (J₀ + s • V).1 = lovelockMinkowski := by
    funext a b
    show J₀.1 a b + s * V.1 a b = lovelockMinkowski a b
    rw [h1, hV]
    simp
  simp only [lovelockJetEinsteinSym, lovelockJetEinstein_minkowski _ hs1,
    jetRiemann_eta_line J₀ V h1 h2 hV s, minkEinstein_add_smul, einsteinEtaSym]
  ring

theorem einsteinSym_fderiv_eta (J₀ V : LovelockJet (Fin 4)) (h1 : J₀.1 = lovelockMinkowski)
    (h2 : J₀.2.1 = 0) (hV : V.1 = 0) (i j : Fin 4) :
    fderiv ℝ (lovelockJetEinsteinSym i j) J₀ V = einsteinEtaSym i j (0, 0, V.2.2) := by
  have hdet : (Matrix.of J₀.1).det ≠ 0 := by
    rw [h1]
    exact lovelockEta_det_ne_zero 0
  have hD : DifferentiableAt ℝ (lovelockJetEinsteinSym i j) J₀ :=
    (einsteinSym_contDiffAt J₀ hdet i j).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => J₀ + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add J₀
  have hcomp : HasDerivAt (fun s : ℝ => lovelockJetEinsteinSym i j (J₀ + s • V))
      (fderiv ℝ (lovelockJetEinsteinSym i j) J₀ V) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  set E0 := einsteinEtaSym i j J₀
  set E1 := einsteinEtaSym i j (0, 0, V.2.2)
  set E2 := (lovelockMinkowskiEinstein (chrSqEta V) i j + lovelockMinkowskiEinstein (chrSqEta V) j i) / 2
  have heq : (fun s : ℝ => lovelockJetEinsteinSym i j (J₀ + s • V)) =
      fun s => E0 + s * E1 + s ^ 2 * E2 :=
    funext fun s => einsteinSym_eta_line J₀ V h1 h2 hV s i j
  have hpoly : HasDerivAt (fun s : ℝ => E0 + s * E1 + s ^ 2 * E2) E1 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const E1).const_add E0).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const E2)
    convert h using 1
    · funext s
      simp
    · simp
  rw [heq] at hcomp
  exact hcomp.unique hpoly

theorem einsteinSym_covDiv (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j)
    (i : Fin 4) :
    lovelockCovDiv (lovelockBasePolyMetric lovelockMinkowski q t)
      (fun y a b => lovelockJetEinsteinSym a b (lovelockBasePolyJet lovelockMinkowski q t y)) 0 i = 0 := by
  refine (lovelockCovDiv_basePoly_eta (0 : Fin 4) q t
    (fun y a b => lovelockJetEinsteinSym a b (lovelockBasePolyJet lovelockMinkowski q t y)) i).trans ?_
  have hJ1 : (lovelockBasePolyJet lovelockMinkowski q t 0).1 = lovelockMinkowski := by
    funext a b
    simp [lovelockBasePolyJet, lovelockBasePolyMetric]
  have hJ2 : (lovelockBasePolyJet lovelockMinkowski q t 0).2.1 = 0 := by
    funext a b e
    simp [lovelockBasePolyJet, lovelockPolyFirst]
  have hd : ∀ j, lovelockPartial
      (fun y => lovelockJetEinsteinSym i j (lovelockBasePolyJet lovelockMinkowski q t y)) 0 j =
      lovelockMinkowskiEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j := by
    intro j
    have hcurve : HasDerivAt (fun s : ℝ => lovelockBasePolyJet lovelockMinkowski q t (0 + s • Pi.single j 1))
        (lovelockPolyJetVelocity q t j) 0 := by
      have h := (lovelockPolyJet_hasDerivAt q t j).add_const (lovelockBaseShift lovelockMinkowski)
      simpa only [zero_add, lovelockBasePolyJet_eq] using h
    have hdet : (Matrix.of (lovelockBasePolyJet lovelockMinkowski q t 0).1).det ≠ 0 := by
      rw [hJ1]
      exact lovelockEta_det_ne_zero 0
    have hD : DifferentiableAt ℝ (lovelockJetEinsteinSym i j) (lovelockBasePolyJet lovelockMinkowski q t 0) :=
      (einsteinSym_contDiffAt _ hdet i j).differentiableAt (by simp)
    have hc := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
    have hV : (lovelockPolyJetVelocity q t j).1 = 0 := by
      funext a b
      simp [lovelockPolyJetVelocity, lovelockPolyFirst]
    have hT : LovelockCurvatureTensor
        (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) :=
      lovelockCurv_riemannJet _ (fun a b e f => by simp only [lovelockPolyThird, ht a b])
        (fun a b e f => by simp only [lovelockPolyThird]; ring)
    unfold lovelockPartial
    refine hc.deriv.trans ?_
    rw [einsteinSym_fderiv_eta _ _ hJ1 hJ2 hV]
    simp only [einsteinEtaSym, lovelockPolyJetVelocity, minkEinstein_symm hT i j]
    ring
  simp only [hd]
  exact minkEinstein_thirdJet_div t i

theorem einsteinSym_natQuad (J : LovelockJet (Fin 4)) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hsig : LovelockLorentzSignature (Matrix.of J.1)) (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e)
    (hQef : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) (hΓ : ∀ c e f, Γ c e f = Γ c f e) (i j : Fin 4) :
    lovelockJetEinsteinSym i j
        (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
        lovelockJetEinsteinSym k l (lovelockMetricJet (lovelockQuadMetric J)) := by
  have hJ : lovelockMetricJet (lovelockQuadMetric J) = J := by
    rw [lovelockMetricJet_quadMetric]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext a b e f
    show 1 / 2 * (J.2.2 a b e f + J.2.2 a b f e) = J.2.2 a b e f
    rw [← hQef a b e f]
    ring
  have hjac : ∀ k i, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) =
      if k = i then 1 else 0 := by
    intro k i
    rw [(lovelockJet2_quadChange Γ k 0).2.2.1 i]
    simp
  have hg : ∀ a b, J.1 a b = J.1 b a := lovelock_symm_of_signature J.1 hsig
  have hdet : IsUnit (Matrix.of J.1).det := isUnit_iff_ne_zero.mpr hsig.2.1
  rw [lovelockMetricJet_quadPullback Γ hΓ J, hJ]
  simp only [hjac, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [lovelockJetEinsteinSym, lovelockJetEinstein_quadJet Γ hΓ J hg hdet hP hQef]

/-- GR-15.40 applies to the (symmetrised) Einstein tensor of the jet. -/
theorem einsteinSym_lorentz_lovelock : ∃ Λ α : ℝ, ∀ J : LovelockJet (Fin 4),
    LovelockLorentzSignature (Matrix.of J.1) →
    (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
    (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
    lovelockJetEinsteinSym i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j :=
  lovelock_lorentz_four_dim_einstein_general lovelockJetEinsteinSym einsteinSym_contDiffOn
    (fun i j J _ => lovelockJetEinsteinSym_symm i j J) einsteinSym_natural einsteinSym_covDiv
    (fun L hL J _ i j => lovelockJetEinsteinSym_natGL L hL J i j)
    (fun J Γ hsig hP _ hQef hΓ i j => einsteinSym_natQuad J Γ hsig hP hQef hΓ i j)

/-- Reading off the coefficients: `Λ = 0` (flat jet) and `α = 1` (the normal jet of the spatial
plane `e₁ ∧ e₂`, where `G_00 = 1`): the `α ≠ 0` branch of GR-15.40 is attained. -/
theorem einsteinSym_lorentz_coefficients : ∃ Λ α : ℝ, Λ = 0 ∧ α = 1 ∧ ∀ J : LovelockJet (Fin 4),
    LovelockLorentzSignature (Matrix.of J.1) →
    (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
    (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
    lovelockJetEinsteinSym i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j := by
  obtain ⟨Λ, α, h⟩ := einsteinSym_lorentz_lovelock
  refine ⟨Λ, α, ?_, ?_, h⟩
  · have h0 := h ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) (lovelockEta_signature 0)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) 1 1
    have hR0 : lovelockRiemannJet (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) = 0 := by
      funext a b c d
      simp [lovelockRiemannJet]
    rw [einsteinSym_slice ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) rfl rfl,
      lovelockJetEinstein_minkowski ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) rfl] at h0
    have hJR : lovelockJetRiemann ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) = 0 := by
      funext a b c d
      simp [lovelockJetRiemann, lovelockJetChristoffel, lovelockRiemannJet]
    simp only [einsteinEtaSym, hR0, hJR, minkEinstein_zero] at h0
    have hη : lovelockMinkowski 1 1 = 1 := by simp [lovelockMinkowski, lovelockEta]
    simp only [hη] at h0
    linarith
  · have hP := lovelockCurv_plane (lovelockUnit 1) (lovelockUnit 2)
    have hN := lovelock_riemannJet_normalJet _ hP
    set N := lovelockNormalJetOfRiemann (lovelockPlane (lovelockUnit 1) (lovelockUnit 2))
    have h1 := h ((lovelockMinkowski, 0, N) : LovelockJet (Fin 4)) (lovelockEta_signature 0)
      (fun _ _ _ => rfl) (lovelockNormalJetOfRiemann_pair hP) (lovelockNormalJetOfRiemann_symm23 _) 0 0
    have h0 := h ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) (lovelockEta_signature 0)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) 1 1
    have hJR : ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        lovelockJetRiemann ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) = lovelockRiemannJet Q := by
      intro Q
      funext a b c d
      simp [lovelockJetRiemann, lovelockJetChristoffel]
    have hR0 : lovelockRiemannJet (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) = 0 := by
      funext a b c d
      simp [lovelockRiemannJet]
    rw [einsteinSym_slice ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) rfl rfl,
      lovelockJetEinstein_minkowski ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) rfl] at h0
    rw [einsteinSym_slice ((lovelockMinkowski, 0, N) : LovelockJet (Fin 4)) rfl rfl,
      lovelockJetEinstein_minkowski ((lovelockMinkowski, 0, N) : LovelockJet (Fin 4)) rfl] at h1
    simp only [einsteinEtaSym, hJR, hR0, hN, minkEinstein_zero, minkEinstein_plane12.1] at h0 h1
    have hη0 : lovelockMinkowski 0 0 = -1 := by simp [lovelockMinkowski, lovelockEta]
    have hη1 : lovelockMinkowski 1 1 = 1 := by simp [lovelockMinkowski, lovelockEta]
    simp only [hη0, hη1] at h0 h1
    linarith

end Coelestis.GeneralRelativity.Test
