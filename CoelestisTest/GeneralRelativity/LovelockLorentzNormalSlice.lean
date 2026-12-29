import Coelestis.GeneralRelativity.LovelockLorentzNormalSlice
import CoelestisTest.GeneralRelativity.LovelockLorentzInvariants

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity
open scoped Matrix ContDiff

/-! ### Known answers -/

/-- At the origin the base polynomial metric is `η`. -/
example (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockBasePolyMetric lovelockMinkowski q t 0 = lovelockMinkowski := by
  funext a b
  simp [lovelockBasePolyMetric]

/-- The `η`-Einstein tensor of the spatial plane `e₁ ∧ e₂` (scalar curvature `2`) has
`G_00 = 1` and `G_11 = 0`. -/
theorem minkEinstein_plane12 :
    lovelockMinkowskiEinstein (lovelockPlane (lovelockUnit 1) (lovelockUnit 2)) 0 0 = 1 ∧
      lovelockMinkowskiEinstein (lovelockPlane (lovelockUnit 1) (lovelockUnit 2)) 1 1 = 0 := by
  simp only [lovelockMinkowskiEinstein, lovelockScalarWith_minkowski, lovelockRicciWith_minkowski]
  norm_num [lovelockPlane, lovelockWedge, lovelockUnit, lovelockMinkowski, lovelockEta]

/-- `lovelockMetricJet_cubicPullback_base` at `g0 = η` for the change `x⁰ = y⁰ + ⅙ (y¹)³`: the second derivative `g_{01,11}`
shifts by `η_00 c_{0111} = −1`. -/
example : (lovelockMetricJet (lovelockPullback (lovelockBasePolyMetric lovelockMinkowski 0 0)
    (lovelockCubicChange (fun a b e f => (if a = 0 then (1 : ℝ) else 0) * (if b = 1 then 1 else 0) *
      (if e = 1 then 1 else 0) * (if f = 1 then 1 else 0))))).2.2 0 1 1 1 = -1 := by
  rw [lovelockMetricJet_cubicPullback_base lovelockMinkowski (lovelockEta_symm 0) 0 _
    (fun a b e f => by ring) (fun a b e f => by ring)]
  simp [lovelockBasePolyJet, lovelockPolySecond, lovelockCoordChangeJet, lovelockMinkowski,
    lovelockEta, Matrix.diagonal_apply]

/-! ### Linear algebra of the `η`-Einstein tensor of a second jet -/

theorem riemannJet_add_smul (Q T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    lovelockRiemannJet (Q + s • T) = lovelockRiemannJet Q + s • lovelockRiemannJet T := by
  funext a b c d
  simp only [lovelockRiemannJet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem minkEinstein_add_smul (R S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (s : ℝ) (i j : Fin 4) :
    lovelockMinkowskiEinstein (R + s • S) i j =
      lovelockMinkowskiEinstein R i j + s * lovelockMinkowskiEinstein S i j := by
  simp only [lovelockMinkowskiEinstein, lovelockScalarWith_minkowski, lovelockRicciWith_minkowski,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem minkEinstein_zero (i j : Fin 4) : lovelockMinkowskiEinstein 0 i j = 0 := by
  simp [lovelockMinkowskiEinstein, lovelockScalarWith_minkowski, lovelockRicciWith_minkowski]

theorem minkEinstein_symm {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hR : LovelockCurvatureTensor R)
    (i j : Fin 4) : lovelockMinkowskiEinstein R j i = lovelockMinkowskiEinstein R i j := by
  obtain ⟨-, -, r3, -⟩ := hR
  simp only [lovelockMinkowskiEinstein, lovelockRicciWith_minkowski, r3 0 i 0 j, r3 1 i 1 j,
    r3 2 i 2 j, r3 3 i 3 j]
  have hm : lovelockMinkowski j i = lovelockMinkowski i j := lovelockEta_symm 0 j i
  rw [hm]

theorem minkEinstein_pull4 (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Lᵀ * lovelockMinkowski * L = lovelockMinkowski) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) :
    lovelockMinkowskiEinstein (lovelockPull4 L R) i j =
      lovelockPull2 L (lovelockMinkowskiEinstein R) i j := by
  have hdual : L * lovelockMinkowski * Lᵀ = lovelockMinkowski := lovelock_lorentz_dual 0 L hL
  have hη : lovelockPull2 L lovelockMinkowski i j = lovelockMinkowski i j :=
    (lovelock_mul_eq_pull2 L lovelockMinkowski i j).symm.trans (by rw [hL])
  simp only [lovelockMinkowskiEinstein]
  rw [lovelockRicciWith_pull4 L _ hdual, lovelockScalarWith_pull4 L _ hdual]
  conv_lhs => rw [← hη]
  simp only [lovelockPull2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp only [lovelockMinkowskiEinstein]; ring

/-! ### The weighted (Lorentzian) linearised contracted Bianchi identity -/

/-- `∑_j w_j ∑_a w_a R(P_{··j})_{aiaj} = ½ ∑_b w_b ∑_a w_a R(P_{··i})_{abab}` for the
symmetrised third jet `P` of any `t`; with `w = diag η` this is the linearised contracted
Bianchi identity `∇^j Ric_ij = ½ ∂_i Scal` with indices raised by `η`. -/
theorem weighted_ricci_thirdJet_div {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    ∑ j, w j * ∑ a, w a * lovelockRiemannJet (fun a b e f => lovelockPolyThird t a b e f j) a i a j =
      1 / 2 * ∑ b, w b * ∑ a, w a *
        lovelockRiemannJet (fun a b e f => lovelockPolyThird t a b e f i) a b a b := by
  set P := lovelockPolyThird t with hP
  have p12 : ∀ a b e f g, P a b e f g = P a b f e g := fun a b e f g => by
    simp only [hP, lovelockPolyThird]; ring
  have p23 : ∀ a b e f g, P a b e f g = P a b e g f := fun a b e f g => by
    simp only [hP, lovelockPolyThird]; ring
  have hL : ∑ j, w j * ∑ a, w a * lovelockRiemannJet (fun a b e f => P a b e f j) a i a j =
      1 / 2 * ((∑ j, ∑ a, w j * w a * P a j a j i) + (∑ j, ∑ a, w j * w a * P i a a j j) -
        (∑ j, ∑ a, w j * w a * P a a j j i) - ∑ j, ∑ a, w j * w a * P i j a a j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [lovelockRiemannJet]
    rw [p12 a j i a j, p23 a j a i j, p12 a a i j j, p23 a a j i j]
    ring
  have hR : 1 / 2 * ∑ b, w b * ∑ a, w a * lovelockRiemannJet (fun a b e f => P a b e f i) a b a b =
      1 / 2 * (1 / 2 * ((∑ b, ∑ a, w b * w a * P a b a b i) + (∑ b, ∑ a, w b * w a * P b a a b i) -
        (∑ b, ∑ a, w b * w a * P a a b b i) - ∑ b, ∑ a, w b * w a * P b b a a i)) := by
    congr 1
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [lovelockRiemannJet]
    rw [p12 a b b a i]
    ring
  have s24 : (∑ j, ∑ a, w j * w a * P i j a a j) = ∑ j, ∑ a, w j * w a * P i a a j j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [p23 i a j j a, p12 i a j a j]
    ring
  have s21 : (∑ b, ∑ a, w b * w a * P b a a b i) = ∑ b, ∑ a, w b * w a * P a b a b i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [p12 a b b a i]
    ring
  have s43 : (∑ b, ∑ a, w b * w a * P b b a a i) = ∑ b, ∑ a, w b * w a * P a a b b i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hL, hR, s24, s21, s43]
  ring

theorem ricciWith_minkowski_diag (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) :
    lovelockRicciWith lovelockMinkowski R b d = ∑ a, lovelockMinkowski a a * R a b a d := by
  rw [lovelockRicciWith_minkowski, Fin.sum_univ_four]
  norm_num [lovelockMinkowski, lovelockEta]

theorem scalarWith_minkowski_diag (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockScalarWith lovelockMinkowski R =
      ∑ b, lovelockMinkowski b b * ∑ a, lovelockMinkowski a a * R a b a b := by
  rw [lovelockScalarWith_minkowski]
  simp only [← ricciWith_minkowski_diag]
  rw [Fin.sum_univ_four]
  norm_num [lovelockMinkowski, lovelockEta]

/-- The linearised contracted Bianchi identity with indices raised by `η`:
`∑_j η^{jj} G_ij(R(P_{··j})) = 0`. -/
theorem minkEinstein_thirdJet_div (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, lovelockMinkowski j j *
      lovelockMinkowskiEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j =
        0 := by
  have hW : ∑ j, lovelockMinkowski j j * ∑ a, lovelockMinkowski a a *
      lovelockRiemannJet (fun a b e f => lovelockPolyThird t a b e f j) a i a j =
      1 / 2 * ∑ b, lovelockMinkowski b b * ∑ a, lovelockMinkowski a a *
        lovelockRiemannJet (fun a b e f => lovelockPolyThird t a b e f i) a b a b :=
    weighted_ricci_thirdJet_div (fun a => lovelockMinkowski a a) t i
  have hii : lovelockMinkowski i i * lovelockMinkowski i i = 1 := by
    fin_cases i <;> simp [lovelockMinkowski, lovelockEta]
  have h2 : ∑ j, lovelockMinkowski j j * (1 / 2 *
      lovelockScalarWith lovelockMinkowski
        (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) * lovelockMinkowski i j) =
      1 / 2 * lovelockScalarWith lovelockMinkowski
        (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f i) := by
    rw [Finset.sum_eq_single i]
    · linear_combination (1 / 2 * lovelockScalarWith lovelockMinkowski
        (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f i)) * hii
    · intro j _ hj
      rw [show lovelockMinkowski i j = 0 from Matrix.diagonal_apply_ne _ (Ne.symm hj)]
      ring
    · simp
  simp only [lovelockMinkowskiEinstein, mul_sub, Finset.sum_sub_distrib, ricciWith_minkowski_diag]
  rw [hW, h2, scalarWith_minkowski_diag]
  ring

/-! ### Witness: the symmetrised `η`-linearised Einstein tensor -/

/-- `½(G_ij + G_ji)` with `G = Ric − ½ Scal η` the `η`-Einstein tensor of the linearised curvature
`R(∂²g)` of the second jet; on metric jets it is `G` itself. -/
noncomputable def einsteinEtaSym (i j : Fin 4) (J : LovelockJet (Fin 4)) : ℝ :=
  (lovelockMinkowskiEinstein (lovelockRiemannJet J.2.2) i j +
    lovelockMinkowskiEinstein (lovelockRiemannJet J.2.2) j i) / 2

theorem einsteinEtaSym_contDiff (i j : Fin 4) : ContDiff ℝ ∞ (einsteinEtaSym i j) := by
  unfold einsteinEtaSym lovelockMinkowskiEinstein lovelockScalarWith lovelockRicciWith
    lovelockRiemannJet
  fun_prop

theorem einsteinEtaSym_symm (i j : Fin 4) : einsteinEtaSym i j = einsteinEtaSym j i := by
  funext J
  simp only [einsteinEtaSym]
  ring

theorem einsteinEtaSym_add_smul (J : LovelockJet (Fin 4)) (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (s : ℝ) (i j : Fin 4) :
    einsteinEtaSym i j (J.1, J.2.1, J.2.2 + s • T) =
      einsteinEtaSym i j J + s * einsteinEtaSym i j (0, 0, T) := by
  simp only [einsteinEtaSym, riemannJet_add_smul, minkEinstein_add_smul]
  ring

theorem einsteinEtaSym_natural (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin 4) :
    einsteinEtaSym i j (lovelockMetricJet (lovelockPullback
      (lovelockBasePolyMetric lovelockMinkowski q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        einsteinEtaSym k l (lovelockMetricJet (lovelockBasePolyMetric lovelockMinkowski q 0)) := by
  rw [lovelockMetricJet_cubicPullback_base lovelockMinkowski (lovelockEta_symm 0) q c h23 h34,
    lovelockMetricJet_basePolyMetric]
  simp only [(lovelockJet2_cubicChange_zero c _).2.2.1, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hflat := lovelockRiemannJet_coordChange (fun a b e f => ∑ k, lovelockMinkowski a k * c k b e f)
    (fun a b e f => Finset.sum_congr rfl fun k _ => by rw [h23])
    (fun a b e f => Finset.sum_congr rfl fun k _ => by rw [h34])
  have hR : ∀ X : LovelockJet (Fin 4), lovelockRiemannJet (X + lovelockCoordChangeJet
      (fun a b e f => ∑ k, lovelockMinkowski a k * c k b e f)).2.2 = lovelockRiemannJet X.2.2 := by
    intro X
    have h := riemannJet_add_smul X.2.2 (lovelockCoordChangeJet
      (fun a b e f => ∑ k, lovelockMinkowski a k * c k b e f)).2.2 1
    rw [one_smul, hflat, one_smul, add_zero] at h
    rw [Prod.snd_add, Prod.snd_add, h]
  simp only [einsteinEtaSym, hR]

theorem polySecond_line (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (j : Fin 4) (s : ℝ) :
    lovelockPolySecond q t (0 + s • Pi.single j 1) =
      lovelockPolySecond q t 0 + s • fun a b e f => lovelockPolyThird t a b e f j := by
  funext a b e f
  simp [lovelockPolySecond, lovelockPolyThird, Pi.single_apply]
  ring

theorem einsteinEtaSym_covDiv (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j)
    (i : Fin 4) :
    lovelockCovDiv (lovelockBasePolyMetric lovelockMinkowski q t)
      (fun y a b => einsteinEtaSym a b (lovelockBasePolyJet lovelockMinkowski q t y)) 0 i = 0 := by
  refine (lovelockCovDiv_basePoly_eta (0 : Fin 4) q t
    (fun y a b => einsteinEtaSym a b (lovelockBasePolyJet lovelockMinkowski q t y)) i).trans ?_
  have hd : ∀ j, lovelockPartial
      (fun y => einsteinEtaSym i j (lovelockBasePolyJet lovelockMinkowski q t y)) 0 j =
      lovelockMinkowskiEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j := by
    intro j
    have hfun : (fun s : ℝ => einsteinEtaSym i j
        (lovelockBasePolyJet lovelockMinkowski q t (0 + s • Pi.single j 1))) =
        fun s => einsteinEtaSym i j (lovelockBasePolyJet lovelockMinkowski q t 0) +
          s * einsteinEtaSym i j (0, 0, fun a b e f => lovelockPolyThird t a b e f j) := by
      funext s
      rw [← einsteinEtaSym_add_smul]
      simp only [lovelockBasePolyJet, polySecond_line]
      simp only [einsteinEtaSym]
    have hT : LovelockCurvatureTensor
        (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) :=
      lovelockCurv_riemannJet _ (fun a b e f => by simp only [lovelockPolyThird, ht a b])
        (fun a b e f => by simp only [lovelockPolyThird]; ring)
    rw [lovelockPartial, hfun]
    have hder : HasDerivAt (fun s : ℝ => einsteinEtaSym i j (lovelockBasePolyJet lovelockMinkowski q t 0) +
        s * einsteinEtaSym i j (0, 0, fun a b e f => lovelockPolyThird t a b e f j))
        (einsteinEtaSym i j (0, 0, fun a b e f => lovelockPolyThird t a b e f j)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (einsteinEtaSym i j (0, 0, fun a b e f => lovelockPolyThird t a b e f j))).const_add
          (einsteinEtaSym i j (lovelockBasePolyJet lovelockMinkowski q t 0))
    rw [hder.deriv]
    simp only [einsteinEtaSym, minkEinstein_symm hT i j]
    ring
  simp only [hd]
  exact minkEinstein_thirdJet_div t i

theorem einsteinEtaSym_natLor (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Lᵀ * lovelockMinkowski * L = lovelockMinkowski) (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) :
    einsteinEtaSym i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
      ∑ k, ∑ l, L k i * L l j * einsteinEtaSym k l (lovelockMinkowski, 0, Q) := by
  rw [lovelock_lorentz_linearJet_flat L hL]
  simp only [einsteinEtaSym, lovelockRiemannJet_pull4, minkEinstein_pull4 L hL, lovelockPull2]
  set E := lovelockMinkowskiEinstein (lovelockRiemannJet Q)
  have hswap : ∑ k, ∑ l, L k j * L l i * E k l = ∑ k, ∑ l, L k i * L l j * E l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hswap, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- GR-15.38 applies to the `η`-linearised Einstein tensor (non-vacuity of the `α ≠ 0` branch). -/
theorem einsteinEtaSym_lovelock : ∃ Λ α : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
    (∀ a b e f, Q a b e f = Q b a e f) → (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      einsteinEtaSym i j ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) =
        Λ * lovelockMinkowski i j + α * lovelockMinkowskiEinstein (lovelockRiemannJet Q) i j :=
  lovelock_lorentz_four_dim_einstein einsteinEtaSym einsteinEtaSym_contDiff einsteinEtaSym_symm
    einsteinEtaSym_natural einsteinEtaSym_covDiv einsteinEtaSym_natLor

/-- Reading off the coefficients: `Λ = 0` and `α = 1` (probe jets `0` and the normal jet of the
spatial plane `e₁ ∧ e₂`). -/
example : ∃ Λ α : ℝ, Λ = 0 ∧ α = 1 ∧ ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
    (∀ a b e f, Q a b e f = Q b a e f) → (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      einsteinEtaSym i j ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) =
        Λ * lovelockMinkowski i j + α * lovelockMinkowskiEinstein (lovelockRiemannJet Q) i j := by
  obtain ⟨Λ, α, h⟩ := einsteinEtaSym_lovelock
  refine ⟨Λ, α, ?_, ?_, h⟩
  · have h0 := h 0 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) 1 1
    have hR0 : lovelockRiemannJet (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) = 0 := by
      funext a b c d
      simp [lovelockRiemannJet]
    simp only [einsteinEtaSym, hR0, minkEinstein_zero] at h0
    have hη : lovelockMinkowski 1 1 = 1 := by simp [lovelockMinkowski, lovelockEta]
    rw [hη] at h0
    linarith
  · have hP := lovelockCurv_plane (lovelockUnit 1) (lovelockUnit 2)
    have hN := lovelock_riemannJet_normalJet _ hP
    have h1 := h _ (lovelockNormalJetOfRiemann_pair hP) (lovelockNormalJetOfRiemann_symm23 _) 0 0
    have h0 := h 0 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) 0 0
    have hR0 : lovelockRiemannJet (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) = 0 := by
      funext a b c d
      simp [lovelockRiemannJet]
    simp only [einsteinEtaSym, hR0, minkEinstein_zero] at h0
    simp only [einsteinEtaSym, hN, minkEinstein_plane12.1] at h1
    have hη : lovelockMinkowski 0 0 = -1 := by simp [lovelockMinkowski, lovelockEta]
    rw [hη] at h0 h1
    linarith

end Coelestis.GeneralRelativity.Test
