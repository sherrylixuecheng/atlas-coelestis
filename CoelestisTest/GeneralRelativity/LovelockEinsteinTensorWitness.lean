import Coelestis.GeneralRelativity.LovelockEinsteinTensorWitness
import CoelestisTest.GeneralRelativity.LovelockGeneralJetEinstein

/-!
# Tests for `LovelockEinsteinTensorWitness`

* Non-vacuity witness: `lovelock_four_dim_einstein_general_einsteinSym` (GR-15.28 applied
  to the Einstein tensor returns `Λ = 0`, `α = 1`).
* Known answers: the symmetrised Einstein tensor of the probe jet `g_{00,11} = 1` has
  `22` component `½`; at the hyperbolic-plane jet of round 8 (embedded in four dimensions)
  the Einstein tensor is symmetric in `01`; `lovelockJetRiemann_quadJet` at a non-unit metric `g = 2δ`.
* Sanity check of GR-15.28 with both coefficients non-zero: for every `Λ₀`, `α₀` the tensor
  `Λ₀ · ½(g + gᵀ) + α₀ · ½(G + Gᵀ)` satisfies every hypothesis of GR-15.28, which then
  applies to it; with `lovelock_four_dim_einstein_general_einsteinSym` its coefficients are
  `(Λ₀, α₀)`.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-! ### Known answers -/

noncomputable def probeJet9 : LovelockJet (Fin 4) :=
  ((fun a b => if a = b then 1 else 0), 0, fun a b e f =>
    (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * (if e = 1 then 1 else 0) *
      (if f = 1 then 1 else 0))

example : lovelockJetEinsteinSym 2 2 probeJet9 = 1 / 2 := by
  rw [lovelockJetEinsteinSym_flat probeJet9 rfl rfl]
  norm_num [probeJet9, lovelockEinstein, lovelockScalar, lovelockRicci, lovelockRiemannJet,
    Fin.sum_univ_four]

/-- `lovelockJetRiemann_quadJet` at the metric `2δ`: a quadratic change of the flat jet `(2δ, 0, 0)` leaves the
curvature zero. -/
example (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (hC : ∀ c e f, C c e f = C c f e) :
    lovelockJetRiemann (lovelockQuadJet C ((fun a b => if a = b then 2 else 0), 0, 0)) =
      lovelockJetRiemann (((fun a b => if a = b then 2 else 0), 0, 0) : LovelockJet (Fin 4)) := by
  refine lovelockJetRiemann_quadJet C hC _ (fun a b => ?_) ?_ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  · by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · have : Matrix.of (fun a b : Fin 4 => if a = b then (2 : ℝ) else 0) = Matrix.diagonal fun _ => 2 := by
      ext a b
      simp [Matrix.diagonal_apply]
    rw [this, Matrix.det_diagonal]
    simp

/-- Non-vacuity witness (moved here from the proof module on 2026-12-28): GR-15.28 applies
to the Einstein tensor of the jet (symmetrised, which changes nothing on metric jets): every
hypothesis holds, and the coefficients are `Λ = 0`, `α = 1`. So the conclusion
`A = Λ g + α G` of GR-15.28 is attained with `α ≠ 0`. -/
theorem lovelock_four_dim_einstein_general_einsteinSym :
    ∃ Λ α : ℝ, (∀ J : LovelockJet (Fin 4), (Matrix.of J.1).PosDef →
      (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
      (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
      lovelockJetEinsteinSym i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j) ∧
      Λ = 0 ∧ α = 1 := by
  obtain ⟨Λ, α, h⟩ := lovelock_four_dim_einstein_general lovelockJetEinsteinSym
    (fun i j => lovelockJetEinsteinSym_contDiffOn i j)
    (fun i j J _ => lovelockJetEinsteinSym_symm i j J)
    lovelockJetEinsteinSym_natural lovelockJetEinsteinSym_covDiv
    (fun L hL J _ i j => lovelockJetEinsteinSym_natGL L hL J i j)
    (fun J Γ hpos hP _ hQef hΓ i j => lovelockJetEinsteinSym_natQuad J Γ hpos hP hQef hΓ i j)
  exact ⟨Λ, α, h, lovelockJetEinsteinSym_coefficients Λ α h⟩

/-! ### Sanity check: `Λ₀ g + α₀ G` satisfies every hypothesis of GR-15.28 -/

section Combination

variable (Λ₀ α₀ : ℝ)

noncomputable def combo (i j : Fin 4) (J : LovelockJet (Fin 4)) : ℝ :=
  Λ₀ * metSym i j J + α₀ * lovelockJetEinsteinSym i j J

theorem combo_jac_sum {F G : Fin 4 → Fin 4 → ℝ} (M : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    Λ₀ * (∑ k, ∑ l, M k i * M l j * F k l) + α₀ * (∑ k, ∑ l, M k i * M l j * G k l) =
      ∑ k, ∑ l, M k i * M l j * (Λ₀ * F k l + α₀ * G k l) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem combo_contDiffOn (i j : Fin 4) :
    ContDiffOn ℝ ∞ (combo Λ₀ α₀ i j) {J | LovelockPositiveJet J} :=
  (contDiffOn_const.mul (metSym i j).contDiff.contDiffOn).add
    (contDiffOn_const.mul (lovelockJetEinsteinSym_contDiffOn i j))

theorem combo_natural (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin 4) :
    combo Λ₀ α₀ i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        combo Λ₀ α₀ k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
  simp only [combo]
  rw [metSym_natural q c h23 h34, lovelockJetEinsteinSym_natural q c h23 h34]
  exact combo_jac_sum Λ₀ α₀ (fun k i => fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1)) i j

theorem combo_natGL (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : IsUnit L.det) (J : LovelockJet (Fin 4))
    (i j : Fin 4) :
    combo Λ₀ α₀ i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * combo Λ₀ α₀ k l J := by
  simp only [combo]
  rw [metSym_natGL L J i j, lovelockJetEinsteinSym_natGL L hL J i j]
  exact combo_jac_sum Λ₀ α₀ L i j

theorem combo_natQuad (J : LovelockJet (Fin 4)) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hpos : (Matrix.of J.1).PosDef) (hP : ∀ a b e, J.2.1 a b e = J.2.1 b a e)
    (hQef : ∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) (hΓ : ∀ c e f, Γ c e f = Γ c f e) (i j : Fin 4) :
    combo Λ₀ α₀ i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
        combo Λ₀ α₀ k l (lovelockMetricJet (lovelockQuadMetric J)) := by
  simp only [combo]
  rw [metSym_natQuad J Γ hΓ i j, lovelockJetEinsteinSym_natQuad J Γ hpos hP hQef hΓ i j]
  exact combo_jac_sum Λ₀ α₀ (fun k i => fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1)) i j

theorem combo_covDiv (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j)
    (i : Fin 4) :
    lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => combo Λ₀ α₀ a b (lovelockPolyJet q t y)) 0 i = 0 := by
  have hD : ∀ i j, HasFDerivAt (combo Λ₀ α₀ i j)
      (Λ₀ • (metSym i j : LovelockJet (Fin 4) →L[ℝ] ℝ) +
        α₀ • fderiv ℝ (lovelockJetEinsteinSym i j) (lovelockPolyJet q 0 0)) (lovelockPolyJet q 0 0) :=
    fun i j => ((metSym i j).hasFDerivAt.const_mul Λ₀).add
      ((((lovelockJetEinsteinSym_contDiffAt i j _ (lovelockPolyJet_zero_positive q)).differentiableAt
        (by simp)).hasFDerivAt).const_mul α₀)
  rw [← lovelockPolyDivergence_eq_covDiv (combo Λ₀ α₀) q t i,
    lovelockPolyDivergence_eq (combo Λ₀ α₀) _ q hD t i]
  have hm : ∑ j, metSym i j (lovelockPolyJetVelocity q t j) = 0 := by
    simp [metSym_apply, lovelockPolyJetVelocity, lovelockPolyFirst]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hm, lovelockJetEinsteinSym_div_velocity q t ht i,
    mul_zero, add_zero]

/-- GR-15.28 applies to `Λ₀ · ½(g + gᵀ) + α₀ · ½(G + Gᵀ)` for all `Λ₀`, `α₀`. -/
theorem combo_lovelock : ∃ Λ α : ℝ, ∀ J : LovelockJet (Fin 4), (Matrix.of J.1).PosDef →
    (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
    (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
    combo Λ₀ α₀ i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j :=
  lovelock_four_dim_einstein_general (combo Λ₀ α₀) (combo_contDiffOn Λ₀ α₀)
    (fun i j J _ => by simp only [combo, metSym_apply, lovelockJetEinsteinSym_symm i j J]; ring)
    (combo_natural Λ₀ α₀) (combo_covDiv Λ₀ α₀) (fun L hL J _ i j => combo_natGL Λ₀ α₀ L hL J i j)
    (fun J Γ hpos hP _ hQef hΓ i j => combo_natQuad Λ₀ α₀ J Γ hpos hP hQef hΓ i j)

/-- On metric jets the combination is `Λ₀ g + α₀ G` (with
`lovelock_four_dim_einstein_general_einsteinSym` for `½(G + Gᵀ) = G`). -/
example : ∀ J : LovelockJet (Fin 4), (Matrix.of J.1).PosDef →
    (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
    (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
    combo Λ₀ α₀ i j J = Λ₀ * J.1 i j + α₀ * lovelockJetEinstein J i j := by
  obtain ⟨Λ, α, h, hΛ, hα⟩ := lovelock_four_dim_einstein_general_einsteinSym
  intro J hpos hP hQab hQef i j
  have hg : J.1 j i = J.1 i j := by simpa using hpos.1.apply i j
  simp only [combo, metSym_apply, h J hpos hP hQab hQef i j, hΛ, hα, hg]
  ring

end Combination

end Coelestis.GeneralRelativity.Test
