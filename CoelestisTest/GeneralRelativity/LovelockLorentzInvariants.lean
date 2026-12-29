import Coelestis.GeneralRelativity.LovelockLorentzInvariants
import CoelestisTest.GeneralRelativity.LovelockEinsteinTensorWitness

/-!
# Tests for `LovelockLorentzInvariants`

* Known answers: the boost of the proofs is a Lorentz transformation but not orthogonal;
  `η`-traced curvature of the coordinate planes `e₀ ∧ e₁` (timelike, `Scal = −2`) and
  `e₁ ∧ e₂` (spacelike, `Scal = 2`).
* Witnesses: `η` is Lorentz-invariant (GR-15.30); the `η`-Einstein map
  `Ric − ½ Scal η` is linear and Lorentz-equivariant (GR-15.31), and GR-15.31 returns its
  coefficients `α = 1`, `β = −½`; `η` has Lorentzian signature, so GR-15.32 applies to it.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-! ### Known answers -/

example : lovelockBoostᵀ * lovelockMinkowski * lovelockBoost = lovelockMinkowski :=
  lovelockBoost_lorentz

/-- The boost is not orthogonal: `(Bᵀ B)₀₀ = 17/8`. -/
example : (lovelockBoostᵀ * lovelockBoost) 0 0 = 17 / 8 := by
  norm_num [lovelockBoost, Matrix.mul_apply, Fin.sum_univ_four]

example : lovelockRicciWith lovelockMinkowski (lovelockPlane (lovelockUnit 0) (lovelockUnit 1)) 1 1 =
    -1 := by
  rw [lovelockRicciWith_minkowski]
  norm_num [lovelockPlane, lovelockWedge, lovelockUnit]

example : lovelockScalarWith lovelockMinkowski (lovelockPlane (lovelockUnit 0) (lovelockUnit 1)) =
    -2 := by
  rw [lovelockScalarWith_minkowski]
  simp only [lovelockRicciWith_minkowski]
  norm_num [lovelockPlane, lovelockWedge, lovelockUnit]

example : lovelockScalarWith lovelockMinkowski (lovelockPlane (lovelockUnit 1) (lovelockUnit 2)) =
    2 := by
  rw [lovelockScalarWith_minkowski]
  simp only [lovelockRicciWith_minkowski]
  norm_num [lovelockPlane, lovelockWedge, lovelockUnit]

/-! ### Witness for GR-15.30 -/

example : ∃ Λ : ℝ, ∀ i j, lovelockMinkowski i j = Λ * lovelockMinkowski i j :=
  lovelock_lorentz_invariant_two_tensor _ fun L hL i j => by
    rw [← lovelock_mul_eq_pull2, hL]

/-! ### Witness for GR-15.31: the `η`-Einstein map -/

theorem ricciWith_add10 (h : Matrix (Fin 4) (Fin 4) ℝ) (R S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (b d : Fin 4) :
    lovelockRicciWith h (R + S) b d = lovelockRicciWith h R b d + lovelockRicciWith h S b d := by
  simp only [lovelockRicciWith, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ricciWith_smul10 (h : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) :
    lovelockRicciWith h (c • R) b d = c * lovelockRicciWith h R b d := by
  simp only [lovelockRicciWith, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scalarWith_add10 (h : Matrix (Fin 4) (Fin 4) ℝ) (R S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockScalarWith h (R + S) = lovelockScalarWith h R + lovelockScalarWith h S := by
  simp only [lovelockScalarWith, ricciWith_add10, mul_add, Finset.sum_add_distrib]

theorem scalarWith_smul10 (h : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockScalarWith h (c • R) = c * lovelockScalarWith h R := by
  simp only [lovelockScalarWith, ricciWith_smul10, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The `η`-Einstein tensor `Ric − ½ Scal η` as a family of linear maps. -/
noncomputable def einsteinEtaLin (i j : Fin 4) :
    (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun R := lovelockRicciWith lovelockMinkowski R i j -
    1 / 2 * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j
  map_add' R S := by
    simp only [ricciWith_add10, scalarWith_add10]
    ring
  map_smul' c R := by
    simp only [ricciWith_smul10, scalarWith_smul10, smul_eq_mul, RingHom.id_apply]
    ring

theorem einsteinEtaLin_equiv (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Lᵀ * lovelockMinkowski * L = lovelockMinkowski) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) :
    einsteinEtaLin i j (lovelockPull4 L R) =
      lovelockPull2 L (fun k l => einsteinEtaLin k l R) i j := by
  have hdual : L * lovelockMinkowski * Lᵀ = lovelockMinkowski := lovelock_lorentz_dual 0 L hL
  have hfun : (fun k l => einsteinEtaLin k l R) = fun k l =>
      1 * lovelockRicciWith lovelockMinkowski R k l +
        (-(1 / 2) * lovelockScalarWith lovelockMinkowski R) * lovelockMinkowski k l := by
    funext k l
    simp only [einsteinEtaLin, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hη : lovelockPull2 L (fun k l => lovelockMinkowski k l) i j = lovelockMinkowski i j :=
    (lovelock_mul_eq_pull2 L lovelockMinkowski i j).symm.trans (by rw [hL])
  rw [hfun]
  refine Eq.trans ?_ (lovelockPull2_lin2 L 1 (-(1 / 2) * lovelockScalarWith lovelockMinkowski R)
    (lovelockRicciWith lovelockMinkowski R) (fun k l => lovelockMinkowski k l) i j).symm
  simp only [einsteinEtaLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lovelockRicciWith_pull4 L _ hdual, lovelockScalarWith_pull4 L _ hdual]
  linear_combination (1 / 2 * lovelockScalarWith lovelockMinkowski R) * hη

/-- GR-15.31 applies to the `η`-Einstein map and returns `α = 1`, `β = −½`. -/
example : ∃ α β : ℝ, (∀ R, LovelockCurvatureTensor R → ∀ i j,
      einsteinEtaLin i j R = α * lovelockRicciWith lovelockMinkowski R i j +
        β * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j) ∧
      α = 1 ∧ β = -1 / 2 := by
  obtain ⟨α, β, h⟩ := lovelock_lorentz_curvature_classification einsteinEtaLin
    fun L hL R _ i j => einsteinEtaLin_equiv L hL R i j
  refine ⟨α, β, h, ?_⟩
  have hP := lovelockCurv_plane (lovelockUnit 1) (lovelockUnit 2)
  have h00 := h _ hP 0 0
  have h11 := h _ hP 1 1
  simp only [einsteinEtaLin, LinearMap.coe_mk, AddHom.coe_mk, lovelockScalarWith_minkowski,
    lovelockRicciWith_minkowski] at h00 h11
  norm_num [lovelockPlane, lovelockWedge, lovelockUnit, lovelockMinkowski, lovelockEta] at h00 h11
  exact ⟨by linarith, by linarith⟩

/-! ### Witness for GR-15.32 -/

example : LovelockLorentzSignature lovelockMinkowski := lovelockEta_signature 0

example : ∃ L : Matrix (Fin 4) (Fin 4) ℝ, IsUnit L.det ∧
    Lᵀ * lovelockMinkowski * L = lovelockEta 0 :=
  lovelock_lorentz_normal_form _ (lovelockEta_signature 0) 0

/-! ### Witness for GR-15.33 -/

/-- `η + Ric(R(∂²g))`: a jet tensor with constant term `η` and a non-zero linear part. -/
noncomputable def flatLorentzA (i j : Fin 4) (J : LovelockJet (Fin 4)) : ℝ :=
  lovelockMinkowski i j + lovelockRicciWith lovelockMinkowski (lovelockRiemannJet J.2.2) i j

theorem flatLorentzA_diff (i j : Fin 4) (J : LovelockJet (Fin 4)) :
    DifferentiableAt ℝ (flatLorentzA i j) J := by
  unfold flatLorentzA lovelockRicciWith lovelockRiemannJet
  fun_prop

theorem flatLorentzA_nat (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Lᵀ * lovelockMinkowski * L = lovelockMinkowski) (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) :
    flatLorentzA i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
      ∑ k, ∑ l, L k i * L l j * flatLorentzA k l (lovelockMinkowski, 0, Q) := by
  have hdual : L * lovelockMinkowski * Lᵀ = lovelockMinkowski := lovelock_lorentz_dual 0 L hL
  have hη : ∑ k, ∑ l, L k i * L l j * lovelockMinkowski k l = lovelockMinkowski i j :=
    (lovelock_mul_eq_pull2 L lovelockMinkowski i j).symm.trans (by rw [hL])
  rw [lovelock_lorentz_linearJet_flat L hL]
  simp only [flatLorentzA, mul_add, Finset.sum_add_distrib]
  rw [lovelockRiemannJet_pull4, lovelockRicciWith_pull4 L _ hdual, hη]
  simp only [lovelockPull2]

example := lovelock_lorentz_flat_linear_part flatLorentzA (fun i j => flatLorentzA_diff i j _)
  flatLorentzA_nat

end Coelestis.GeneralRelativity.Test
