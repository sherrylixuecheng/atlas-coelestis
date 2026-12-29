import Coelestis.QuantumFieldTheory.MassiveLittleGroup
import Coelestis.QuantumFieldTheory.WeinbergWittenSpinCoverParent
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# QF-02 · The future massive momentum orbit and the standard spin boost

The spatial coordinates are in Atlas order (z, x, y). The chart is equivariant
for the actual Physlib spin covering. The normalized positive Hermitian
square root of the momentum matrix lifts the standard boost from rest and
depends continuously on spatial momentum. The mass is strictly positive.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MatrixGroups Lorentz Lorentz.Vector Lorentz.SL2C
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Spin" => SL(2, ℂ)

/-- Energy in the future mass shell, in units with light speed one. -/
noncomputable def wignerMassiveEnergy (m : ℝ) (p : V3) : ℝ :=
  Real.sqrt (m ^ 2 + ‖p‖ ^ 2)

/-- The positive-energy chart of the real four-momentum shell. -/
noncomputable def wignerMassiveMomentum (m : ℝ) (p : V3) : Lorentz.Vector 3 :=
  ⟨Sum.elim (fun _ => wignerMassiveEnergy m p) ![p 1, p 2, p 0]⟩

/-- The induced spin action in spatial coordinates. -/
noncomputable def wignerMassiveSpatialAction (m : ℝ) (g : Spin) (p : V3) : V3 :=
  WithLp.toLp 2 (fun j => (toLorentzGroup g • wignerMassiveMomentum m p)
    (weinbergWittenSpinIndices j.succ))

/-- Matrix of the rotation-free boost, with Pauli signs as in Physlib. -/
noncomputable def wignerMassiveBoostMatrix (m : ℝ) (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t := wignerMassiveEnergy m p + m
  let D := Real.sqrt (2 * m * t)
  !![↑((t - p 0) / D), ⟨-p 1 / D, p 2 / D⟩;
    ⟨-p 1 / D, -p 2 / D⟩, ↑((t + p 0) / D)]

private theorem massiveEnergy_sq (m : ℝ) (p : V3) :
    wignerMassiveEnergy m p ^ 2 = m ^ 2 + ‖p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem massiveEnergy_pos {m : ℝ} (hm : 0 < m) (p : V3) :
    0 < wignerMassiveEnergy m p :=
  Real.sqrt_pos.2 (by positivity)

private theorem massiveMomentum_time (m : ℝ) (p : V3) :
    (wignerMassiveMomentum m p).timeComponent = wignerMassiveEnergy m p := rfl

private theorem massiveMomentum_spatial_norm (m : ℝ) (p : V3) :
    ‖(wignerMassiveMomentum m p).spatialPart‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three, wignerMassiveMomentum]
  ring

private theorem massiveMomentum_square (m : ℝ) (p : V3) :
    ⟪wignerMassiveMomentum m p, wignerMassiveMomentum m p⟫ₘ = m ^ 2 := by
  rw [minkowskiProduct_self_eq_sq_sub, massiveMomentum_time,
    massiveMomentum_spatial_norm, massiveEnergy_sq]
  ring

private theorem massiveMomentum_chart (m : ℝ) (p : V3) :
    (WithLp.toLp 2 fun j : Fin 3 => wignerMassiveMomentum m p
      (weinbergWittenSpinIndices j.succ) : V3) = p := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> rfl

private theorem massive_chart_decompose (m : ℝ) (v : Lorentz.Vector 3)
    (hTime : 0 < v.timeComponent) (hSq : ⟪v, v⟫ₘ = m ^ 2) :
    wignerMassiveMomentum m (WithLp.toLp 2 fun j : Fin 3 =>
      v (weinbergWittenSpinIndices j.succ)) = v := by
  let p : V3 := WithLp.toLp 2 (fun j : Fin 3 => v (weinbergWittenSpinIndices j.succ))
  change wignerMassiveMomentum m p = v
  have hNorm : ‖p‖ ^ 2 = ‖v.spatialPart‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, p, weinbergWittenSpinIndices]
    ring
  have hE : wignerMassiveEnergy m p = v.timeComponent := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hTime.le).1
    change wignerMassiveEnergy m p ^ 2 = v.timeComponent ^ 2
    rw [massiveEnergy_sq, hNorm]
    rw [minkowskiProduct_self_eq_sq_sub] at hSq
    linarith
  apply Vector.ext_of_apply
  intro i
  rcases i with i | i
  · fin_cases i
    exact hE
  · fin_cases i <;> rfl

/-- Spatial parametrization of the full future mass shell, invariant under the spin cover. -/
theorem wigner_massive_shell_equivariance {m : ℝ} (hm : 0 < m) :
    (∀ p : V3, 0 < (wignerMassiveMomentum m p).timeComponent ∧
      ⟪wignerMassiveMomentum m p, wignerMassiveMomentum m p⟫ₘ = m ^ 2) ∧
    (∀ v : Lorentz.Vector 3, 0 < v.timeComponent → ⟪v, v⟫ₘ = m ^ 2 →
      ∃! p : V3, wignerMassiveMomentum m p = v) ∧
    ∀ (g : Spin) (p : V3), wignerMassiveMomentum m (wignerMassiveSpatialAction m g p) =
      toLorentzGroup g • wignerMassiveMomentum m p := by
  refine ⟨fun p => ⟨massiveEnergy_pos hm p, massiveMomentum_square m p⟩, ?_, ?_⟩
  · intro v hv hSq
    let p : V3 := WithLp.toLp 2 (fun j : Fin 3 => v (weinbergWittenSpinIndices j.succ))
    refine ⟨p, massive_chart_decompose m v hv hSq, fun k hk => ?_⟩
    rw [← massiveMomentum_chart m k, hk]
  · intro g p
    have hSq := massiveMomentum_square m p
    apply massive_chart_decompose
    · exact restricted_timeComponent_pos_of_causal (toRestrictedLorentzGroup g)
        (wignerMassiveMomentum m p) (by rw [hSq]; positivity) (massiveEnergy_pos hm p)
    · rw [minkowskiProduct_invariant, hSq]

private theorem massiveMomentum_zero {m : ℝ} (hm : 0 < m) :
    wignerMassiveMomentum m 0 = m • Vector.basis (d := 3) (Sum.inl 0) := by
  apply Vector.ext_of_apply
  intro i
  rcases i with i | i
  · fin_cases i
    simp [wignerMassiveMomentum, wignerMassiveEnergy,
      Vector.basis_apply, Real.sqrt_sq hm.le]
  · fin_cases i <;> simp [wignerMassiveMomentum, Vector.basis_apply]

private theorem massiveBoost_det {m : ℝ} (hm : 0 < m) (p : V3) :
    (wignerMassiveBoostMatrix m p).det = 1 := by
  let E := wignerMassiveEnergy m p
  let t := E + m
  let D := Real.sqrt (2 * m * t)
  have ht : 0 < t := add_pos (massiveEnergy_pos hm p) hm
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hDsq : D ^ 2 = 2 * m * t := Real.sq_sqrt (by positivity)
  have hE := massiveEnergy_sq m p
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hE
  change E ^ 2 = _ at hE
  have hId : t ^ 2 - p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 = D ^ 2 := by
    rw [hDsq]
    dsimp [t]
    nlinarith
  rw [wignerMassiveBoostMatrix, Matrix.det_fin_two_of]
  apply Complex.ext
  · change ((↑((t - p 0) / D) : ℂ) * ↑((t + p 0) / D) -
      (⟨-p 1 / D, p 2 / D⟩ : ℂ) * ⟨-p 1 / D, -p 2 / D⟩).re = 1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hD.ne']
    nlinarith
  · simp [Complex.mul_im]
    ring

private noncomputable def massiveBoost {m : ℝ} (hm : 0 < m) (p : V3) : Spin :=
  ⟨wignerMassiveBoostMatrix m p, massiveBoost_det hm p⟩

private theorem massiveBoost_apply_rest {m : ℝ} (hm : 0 < m) (p : V3) :
    wignerMassiveSpatialAction m (massiveBoost hm p) 0 = p := by
  let E := wignerMassiveEnergy m p
  let t := E + m
  let D := Real.sqrt (2 * m * t)
  have ht : 0 < t := add_pos (massiveEnergy_pos hm p) hm
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hDsq : D ^ 2 = 2 * m * t := Real.sq_sqrt (by positivity)
  apply WithLp.ofLp_injective 2
  funext j
  change ((toLorentzGroup (massiveBoost hm p) • wignerMassiveMomentum m 0)
    (weinbergWittenSpinIndices j.succ)) = p j
  rw [massiveMomentum_zero hm, Vector.smul_eq_mulVec]
  change ((toLorentzGroup (massiveBoost hm p)).1 *ᵥ
    (m • (Vector.basis (d := 3) (Sum.inl 0)).val)) (weinbergWittenSpinIndices j.succ) = p j
  rw [Matrix.mulVec_smul]
  change m * ((toLorentzGroup (massiveBoost hm p)).1 *ᵥ
    (Vector.basis (d := 3) (Sum.inl 0)).val) (weinbergWittenSpinIndices j.succ) = p j
  have hBasis : (Vector.basis (d := 3) (Sum.inl 0)).val = Pi.single (Sum.inl 0) 1 := by
    funext i
    simp [Vector.basis_apply, Pi.single_apply, eq_comm]
  rw [hBasis, Matrix.mulVec_single_one]
  change m * (toLorentzGroup (massiveBoost hm p)).1
    (weinbergWittenSpinIndices j.succ) (Sum.inl 0) = p j
  rw [congrFun (toLorentzGroup_fst_col (massiveBoost hm p)) (weinbergWittenSpinIndices j.succ)]
  fin_cases j <;> simp only [weinbergWittenSpinIndices, Fin.isValue] <;>
    change m * _ = _ <;>
    simp [massiveBoost, wignerMassiveBoostMatrix, Complex.sq_norm, Complex.normSq_mk,
      ← show E = wignerMassiveEnergy m p from rfl,
      ← show t = E + m from rfl, ← show D = Real.sqrt (2 * m * t) from rfl] <;>
    (try simp only [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hD]) <;>
    field_simp [hD.ne'] <;> (try simp only [sq_abs]) <;>
    nlinarith [congrArg (fun x : ℝ => x * p 0) hDsq,
      congrArg (fun x : ℝ => x * p 1) hDsq, congrArg (fun x : ℝ => x * p 2) hDsq]

private theorem massiveBoost_continuous {m : ℝ} (hm : 0 < m) :
    Continuous (massiveBoost hm) := by
  have hE : Continuous (wignerMassiveEnergy m) := by
    unfold wignerMassiveEnergy
    fun_prop
  have hD : ∀ p : V3, Real.sqrt (2 * m * (wignerMassiveEnergy m p + m)) ≠ 0 := fun p =>
    (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massiveEnergy_pos hm p) hm))).ne'
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hMk : Continuous (fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous
  fin_cases i <;> fin_cases j
  · change Continuous (fun p : V3 => (↑((wignerMassiveEnergy m p + m - p 0) /
      Real.sqrt (2 * m * (wignerMassiveEnergy m p + m))) : ℂ))
    fun_prop
  · change Continuous ((fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) ∘
      fun p : V3 => (-p 1 / Real.sqrt (2 * m * (wignerMassiveEnergy m p + m)),
        p 2 / Real.sqrt (2 * m * (wignerMassiveEnergy m p + m))))
    exact hMk.comp (by fun_prop)
  · change Continuous ((fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) ∘
      fun p : V3 => (-p 1 / Real.sqrt (2 * m * (wignerMassiveEnergy m p + m)),
        -p 2 / Real.sqrt (2 * m * (wignerMassiveEnergy m p + m))))
    exact hMk.comp (by fun_prop)
  · change Continuous (fun p : V3 => (↑((wignerMassiveEnergy m p + m + p 0) /
      Real.sqrt (2 * m * (wignerMassiveEnergy m p + m))) : ℂ))
    fun_prop

/-- The actual action admits a continuous, explicitly normalized Hermitian section from rest. -/
theorem wigner_massive_standard_boost_section {m : ℝ} (hm : 0 < m) :
    ∃ b : V3 → Spin, Continuous b ∧
      (∀ p : V3, (b p).val = wignerMassiveBoostMatrix m p) ∧
      (∀ p : V3, (b p).valᴴ = (b p).val) ∧
      ∀ p : V3, wignerMassiveSpatialAction m (b p) 0 = p := by
  refine ⟨massiveBoost hm, massiveBoost_continuous hm, fun _ => rfl, ?_,
    massiveBoost_apply_rest hm⟩
  intro p
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [massiveBoost, wignerMassiveBoostMatrix, Matrix.conjTranspose_apply, neg_div]

/-- The spatial chart carries the actual spin-group action, and the standard
boost reaches every future momentum from the rest point. -/
theorem wigner_massive_spin_orbit {m : ℝ} (hm : 0 < m) :
    ∃ action : MulAction Spin V3,
      letI := action
      (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
      ∃ b : V3 → Spin, Continuous b ∧ ∀ p : V3, b p • (0 : V3) = p := by
  let action : MulAction Spin V3 :=
    { smul := wignerMassiveSpatialAction m
      one_smul := fun p => by
        change (WithLp.toLp 2 fun j : Fin 3 =>
          (toLorentzGroup 1 • wignerMassiveMomentum m p)
            (weinbergWittenSpinIndices j.succ) : V3) = p
        rw [map_one, one_smul]
        exact massiveMomentum_chart m p
      mul_smul := fun g h p => by
        change wignerMassiveSpatialAction m (g * h) p = (WithLp.toLp 2 fun j : Fin 3 =>
          (toLorentzGroup g • wignerMassiveMomentum m (wignerMassiveSpatialAction m h p))
            (weinbergWittenSpinIndices j.succ) : V3)
        rw [(wigner_massive_shell_equivariance hm).2.2 h p]
        unfold wignerMassiveSpatialAction
        rw [map_mul, mul_smul] }
  exact ⟨action, fun _ _ => rfl, massiveBoost hm, massiveBoost_continuous hm,
    massiveBoost_apply_rest hm⟩

end Coelestis.QuantumFieldTheory
