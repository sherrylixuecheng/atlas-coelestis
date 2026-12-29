import Coelestis.QuantumFieldTheory.WeinbergWittenMasslessSectionParent
import Coelestis.QuantumFieldTheory.MasslessSpinLittleGroup

/-!
# QF-22 · Continuous helicity characters of the physical null little group

With the covariant Pauli basis at unit positive axial momentum, the
rank-one projector selects the second spinor coordinate. The physical
little group is lower triangular. Its unit second diagonal entry
raised to the integer twice-helicity yields the continuous character.
The unipotent subgroup acts trivially, and the character has the axial
rotation phase used in the concrete punctured rank theorem.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

local notation "Spin" => SL(2, ℂ)
local notation "P" => (Fin 4 → ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {k : V3 // k ≠ 0}

open private spinRotation_val from Coelestis.QuantumFieldTheory.WeinbergWittenSpinCoverParent

private def axialContr : Lorentz.ContrMod 3 :=
  ⟨(fun i => (weinbergWittenAxialMomentum 1 (weinbergWittenSpinIndices.symm i)).re)⟩

private theorem axialContr_pauli :
    (Lorentz.ContrMod.toSelfAdjoint axialContr).val =
      (!![0, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Lorentz.ContrMod.toSelfAdjoint_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axialContr, Lorentz.ContrMod.toFin1dℝ_eq_val,
    weinbergWittenAxialMomentum, weinbergWittenSpinIndices, PauliMatrix.pauliMatrix,
    AddSubgroup.coe_sub, selfAdjoint.val_smul]

private theorem axial_fixed_iff_contr_fixed (g : Spin) :
    weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 =
        weinbergWittenAxialMomentum 1 ↔
      Lorentz.ContrMod.mulVec (Lorentz.SL2C.toMatrix g) axialContr = axialContr := by
  let e := weinbergWittenSpinIndices
  let L := Lorentz.SL2C.toLorentzGroup g
  have hAx : weinbergWittenAxialMomentum 1 =
      fun i => (axialContr.val (e i) : ℂ) := by
    funext i
    fin_cases i <;> rfl
  have hMove : weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 =
      fun i => (((Lorentz.ContrMod.mulVec (Lorentz.SL2C.toMatrix g) axialContr).val (e i)) : ℂ) := by
    rw [show weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 =
          (LorentzGroup.toComplex L *ᵥ (weinbergWittenAxialMomentum 1 ∘ e.symm)) ∘ e from
        Matrix.submatrix_mulVec_equiv (LorentzGroup.toComplex L) _ e e]
    have hCoordinates : weinbergWittenAxialMomentum 1 ∘ e.symm =
        fun i => (axialContr.val i : ℂ) := by
      funext i
      simp only [Function.comp_apply, hAx, e.apply_symm_apply]
    rw [hCoordinates]
    funext i
    simp [Function.comp_apply, L, LorentzGroup.toComplex, Lorentz.ContrMod.mulVec_val,
      Matrix.mulVec, dotProduct]
  rw [hMove, hAx]
  constructor
  · intro h
    apply Lorentz.ContrMod.ext
    funext i
    exact Complex.ofReal_injective (by simpa only [e.apply_symm_apply] using congrFun h (e.symm i))
  · intro h
    rw [h]

private theorem axial_fixed_iff_pauli_fixed (g : Spin) :
    weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 =
        weinbergWittenAxialMomentum 1 ↔
      g.val * (!![0, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) * g.valᴴ = !![0, 0; 0, 2] := by
  rw [axial_fixed_iff_contr_fixed, Lorentz.SL2C.toMatrix_apply_contrMod,
    Lorentz.ContrMod.toSelfAdjoint.symm_apply_eq, ← Subtype.val_injective.eq_iff]
  change g.val * (Lorentz.ContrMod.toSelfAdjoint axialContr).val * g.valᴴ =
    (Lorentz.ContrMod.toSelfAdjoint axialContr).val ↔ _
  rw [axialContr_pauli]

private def reverseSpin (g : Spin) : Spin :=
  SpecialLinearGroup.reindex ℂ (Equiv.swap (0 : Fin 2) 1) g

private theorem reverseSpin_apply (g : Spin) (i j : Fin 2) :
    (reverseSpin g).val i j = g.val (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := by
  rfl

/-- At the unit positive axial momentum the physical spin stabilizer is
lower triangular, with conjugate unit diagonal entries. -/
theorem weinberg_witten_null_spin_stabilizer_iff (g : Spin) :
    weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 =
        weinbergWittenAxialMomentum 1 ↔
      g.val 0 1 = 0 ∧ g.val 1 1 * star (g.val 1 1) = 1 ∧
        g.val 0 0 = star (g.val 1 1) := by
  rw [axial_fixed_iff_pauli_fixed]
  refine Iff.trans ?_ ((spinNullMomentum_stabilizer_iff (reverseSpin g)).trans ?_)
  swap
  · simp only [reverseSpin_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  let rev := Equiv.swap (0 : Fin 2) 1
  let reindexSpin := Matrix.reindexRingEquiv ℂ rev
  have hProjector : reindexSpin (!![0, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℂ) • spinNullMomentum := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reindexSpin, rev, spinNullMomentum]
  have hConj : reindexSpin (g.valᴴ) = (reverseSpin g).valᴴ := by
    ext i j
    rfl
  have hReindex : reindexSpin g.val = (reverseSpin g).val := rfl
  rw [← reindexSpin.injective.eq_iff, map_mul, map_mul, hProjector, hConj, hReindex,
    Matrix.mul_smul, Matrix.smul_mul, smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)]

/-- The physical helicity character is the integer power of the unit
second diagonal entry. Here the integer is twice helicity. Its value
on a lifted axial rotation is the corresponding half-angle phase. -/
theorem weinberg_witten_massless_helicity_character
    [MulAction Spin X] (o : X)
    (hBase : weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1)
    (hOrbit : ∀ (g : Spin) (x : X), weinbergWittenMasslessShell (g • x).val =
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val) (m : ℤ) :
    ∃ η : MulAction.stabilizer Spin o →* Circle,
      Continuous η ∧
      (∀ k : MulAction.stabilizer Spin o, (η k : ℂ) = (k.val.val 1 1) ^ m) ∧
      (∀ k : MulAction.stabilizer Spin o, k.val.val 1 1 = 1 → η k = 1) ∧
      ∀ (θ : ℝ) (k : MulAction.stabilizer Spin o), k.val = weinbergWittenSpinRotation θ →
        (η k : ℂ) = axialRotationPhase m (θ / 2) := by
  have hEntries (k : MulAction.stabilizer Spin o) :=
    (weinberg_witten_null_spin_stabilizer_iff k.val).1 (by
      rw [← hBase, ← hOrbit k.val o]
      rw [show k.val • o = o from k.property])
  have hNorm (k : MulAction.stabilizer Spin o) : ‖k.val.val 1 1‖ = 1 := by
    have hUnit := (hEntries k).2.1
    change k.val.val 1 1 * conj (k.val.val 1 1) = 1 at hUnit
    rw [Complex.mul_conj] at hUnit
    have hSq : Complex.normSq (k.val.val 1 1) = 1 := by exact_mod_cast hUnit
    rw [Complex.normSq_eq_norm_sq] at hSq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hSq)
  let diag : MulAction.stabilizer Spin o →* Circle :=
    { toFun := fun k => ⟨k.val.val 1 1, mem_sphere_zero_iff_norm.2 (hNorm k)⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun k l => Circle.ext (by
        change (k.val.val * l.val.val) 1 1 = k.val.val 1 1 * l.val.val 1 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, (hEntries l).1]) }
  let η : MulAction.stabilizer Spin o →* Circle :=
    { toFun := fun k => diag k ^ m
      map_one' := by change diag 1 ^ m = 1; simp
      map_mul' := fun k l => by
        change diag (k * l) ^ m = diag k ^ m * diag l ^ m
        rw [map_mul, mul_zpow] }
  have hDiag : Continuous diag := by
    have hVal : Continuous (fun k : MulAction.stabilizer Spin o => k.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (hVal.matrix_elem 1 1).subtype_mk _
  have hFormula (k : MulAction.stabilizer Spin o) :
      (η k : ℂ) = k.val.val 1 1 ^ m := Circle.coe_zpow (diag k) m
  refine ⟨η, hDiag.zpow m, hFormula, fun k hk => Circle.ext (by simp [hFormula, hk]),
    fun θ k hk => ?_⟩
  rw [hFormula, hk, spinRotation_val]
  change conj (weinbergWittenSpinHalfAngle θ) ^ m = _
  rw [weinbergWittenSpinHalfAngle, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_mul_intCast,
    axialRotationPhase]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- The concrete finite-helicity Wigner character supplies the axial
input to the physical punctured rank bound. -/
theorem weinberg_witten_massless_helicity_rank_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ} (m : ℤ) :
    ∃ action : MulAction Spin X,
    letI := action
    let μ := weinbergWittenMasslessMeasure
    let mom := weinbergWittenMasslessShell
    let coord := weinbergWittenSpatialChart
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x)
      (η : MulAction.stabilizer Spin o →* Circle),
      mom o.val = weinbergWittenAxialMomentum 1 ∧
      @Measurable X Spin _ (borel Spin) s ∧
      (∀ (g : Spin) (x : X), mom (g • x).val = weinbergWittenSpinLorentz g *ᵥ mom x.val) ∧
      Continuous η ∧
      (∀ k : MulAction.stabilizer Spin o, (η k : ℂ) = (k.val.val 1 1) ^ m) ∧
      ∀
        (A : V3 × V3 → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
        (hRegular : ∀ g w (z : V3 × V3), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
          ContinuousAt (weinbergWittenSmearedCovarianceDefect weinbergWittenSpinLorentz weinbergWittenNonzeroOrbitAct
            (weinbergWittenOrbitMultiplier o s hs η) A g w) z)
        (U : Spin →* (H →ₗ[ℂ] H))
        (hU : ∀ g u v, ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ)
        (packet : (V3 → ℂ) → H)
        (hPacket : ∀ (g : Spin) (φ : V3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          packet (weinbergWittenSpectralPullback o s hs η g (fun x => φ x)) =
            U g (packet (fun x => φ x)))
        (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
        (hOp : ∀ (g : Spin) (w : Fin r → P) (φ : V3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          O w (U g (packet (fun x => φ x))) =
            U g (O (fun j => weinbergWittenSpinLorentz (g⁻¹) *ᵥ w j) (packet (fun x => φ x))))
        (hRead : ∀ (g : Spin) (w : Fin r → P) (φ ψ : V3 → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
          HasCompactSupport φ → HasCompactSupport ψ → tsupport φ ×ˢ tsupport ψ ⊆
            {z : V3 × V3 | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0} →
          let f := weinbergWittenSpectralPullback o s hs η g (fun x => φ x)
          let h := weinbergWittenSpectralPullback o s hs η g (fun x => ψ x)
          Integrable (weinbergWittenSpectralPairing A w f h) (μ.prod μ) ∧
            (∫ z, weinbergWittenSpectralPairing A w f h z ∂μ.prod μ) =
              ⟪packet h, O w (packet f)⟫_ℂ)
        (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
        (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
          Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
            (𝓝[{z : V3 × V3 | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
            (𝓝 q)),
        |m| ≤ (r : ℤ) := by
  obtain ⟨action, o, s, hs, hBase, hBorel, hOrbit, hRank⟩ :=
    weinberg_witten_massless_punctured_rank_bound (H := H) (r := r) m
  let := action
  obtain ⟨η, hContinuous, hDiagonal, _, hReference⟩ :=
    weinberg_witten_massless_helicity_character o hBase hOrbit m
  exact ⟨action, o, s, hs, η, hBase, hBorel, hOrbit, hContinuous, hDiagonal, hRank η hReference⟩

end Coelestis.QuantumFieldTheory
