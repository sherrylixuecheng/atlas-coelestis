import Coelestis.ParticlePhysics.LandauYang
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# PP-20 · Known-answer and non-vacuity tests

* Known answers for the rotations: the quarter turn about `z` sends `e_x ↦ e_y`, the half turn
  about `x` sends `e_z ↦ -e_z`, and the frame rotation of PP-20.2 exists for `k = e_z`.
* The zero amplitude satisfies every hypothesis of PP-20.3 (the hypotheses are consistent).
* The theorem is specific to `J = 1`: the two `J = 0` two-photon amplitudes `ε₁ · ε₂` and
  `k · (ε₁ × ε₂)` are rotation invariant and Bose symmetric on all inputs and are nonzero on
  transverse photon polarizations.
* Bose symmetry is needed: `ε · (ε₁ × ε₂)` is a rotation-covariant `J = 1` amplitude that is
  nonzero on transverse polarizations; it is antisymmetric under photon exchange.
* Transversality is needed: `(ε · ε₁)(k · ε₂) - (ε · ε₂)(k · ε₁)` is rotation covariant and
  Bose symmetric on all inputs, yet nonzero for a longitudinal photon polarization.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-! ### Known answers for the rotations -/

example : lyQuarterTurnZ *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [lyQuarterTurnZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

example : lyHalfTurnX *ᵥ lyEz = -lyEz := lyHalfTurnX_ez

example : ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ lyEz = lyEz :=
  exists_rotation_to_ez lyEz lyEz_unit

/-! ### Non-vacuity -/

/-- The zero amplitude satisfies the hypotheses of PP-20.3. -/
example : LyRotationCovariant (0 : LyAmplitude) ∧ LyBoseSymmetric (0 : LyAmplitude) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- The two photon polarizations `e_x` and `e_y` are transverse to `e_z`, so PP-20.3 applies to
nonzero inputs. -/
example : LyTransverse lyEz ![1, 0, 0] ∧ LyTransverse lyEz ![0, 1, 0] := by
  simp [LyTransverse, lyEz, dotProduct, Fin.sum_univ_three]

/-! ### Rotation invariants used below -/

private lemma rotate_ofReal (R : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) :
    (fun i => (((R *ᵥ k) i : ℝ) : ℂ)) = lyRotate R (fun i => (k i : ℂ)) := by
  ext i
  exact RingHom.map_mulVec Complex.ofRealHom R k i

private lemma rotate_dot {R : Matrix (Fin 3) (Fin 3) ℝ} (hOrth : Rᵀ * R = 1)
    (a b : Fin 3 → ℂ) : lyRotate R a ⬝ᵥ lyRotate R b = a ⬝ᵥ b := by
  have hOrthC : (R.map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ * R.map (Complex.ofRealHom : ℝ →+* ℂ)
      = 1 := by
    rw [← transpose_map, ← Matrix.map_mul, hOrth, Matrix.map_one _ (map_zero _) (map_one _)]
  unfold lyRotate
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hOrthC, vecMul_one]

private lemma rotate_triple {R : Matrix (Fin 3) (Fin 3) ℝ} (hDet : R.det = 1)
    (a b c : Fin 3 → ℂ) :
    lyRotate R a ⬝ᵥ (lyRotate R b ⨯₃ lyRotate R c) = a ⬝ᵥ (b ⨯₃ c) := by
  rw [triple_product_eq_det, triple_product_eq_det]
  have hRows : (Matrix.of ![lyRotate R a, lyRotate R b, lyRotate R c]) =
      Matrix.of ![a, b, c] * (R.map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ := by
    ext i j
    fin_cases i <;>
      simp [lyRotate, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hDetC : (R.map (Complex.ofRealHom : ℝ →+* ℂ)).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hDet, map_one]
  change (Matrix.of ![lyRotate R a, lyRotate R b, lyRotate R c]).det =
    (Matrix.of ![a, b, c]).det
  rw [hRows, det_mul, det_transpose, hDetC, mul_one]

private lemma orth_of_mem {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : Rᵀ * R = 1 :=
  (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1

private lemma det_of_mem {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : R.det = 1 :=
  (mem_specialOrthogonalGroup_iff.1 hR).2

private def ofR (k : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (k i : ℂ)

private def vx : Fin 3 → ℂ := ![1, 0, 0]
private def vy : Fin 3 → ℂ := ![0, 1, 0]
private def vz : Fin 3 → ℂ := ![0, 0, 1]

private lemma vx_transverse : LyTransverse lyEz vx := by
  simp [LyTransverse, lyEz, vx, dotProduct, Fin.sum_univ_three]

private lemma vy_transverse : LyTransverse lyEz vy := by
  simp [LyTransverse, lyEz, vy, dotProduct, Fin.sum_univ_three]

/-! ### `J = 0` amplitudes are allowed and nonzero -/

/-- The scalar (`0⁺`-type) two-photon amplitude `ε₁ · ε₂` is rotation invariant, Bose
symmetric, and nonzero on transverse polarizations. -/
example :
    (∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ ε₁ ε₂ : Fin 3 → ℂ,
      lyRotate R ε₁ ⬝ᵥ lyRotate R ε₂ = ε₁ ⬝ᵥ ε₂) ∧
    (∀ ε₁ ε₂ : Fin 3 → ℂ, ε₂ ⬝ᵥ ε₁ = ε₁ ⬝ᵥ ε₂) ∧
    LyTransverse lyEz vx ∧ vx ⬝ᵥ vx ≠ 0 := by
  refine ⟨fun R hR ε₁ ε₂ => rotate_dot (orth_of_mem hR) ε₁ ε₂, fun ε₁ ε₂ => dotProduct_comm _ _,
    vx_transverse, ?_⟩
  simp [vx, dotProduct, Fin.sum_univ_three]

/-- The pseudoscalar (`0⁻`-type) two-photon amplitude `k · (ε₁ × ε₂)` is invariant under proper
rotations, Bose symmetric (`(-k) · (ε₂ × ε₁) = k · (ε₁ × ε₂)`), and nonzero on transverse
polarizations. -/
example :
    (∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ (k : Fin 3 → ℝ) (ε₁ ε₂ : Fin 3 → ℂ),
      ofR (R *ᵥ k) ⬝ᵥ (lyRotate R ε₁ ⨯₃ lyRotate R ε₂) = ofR k ⬝ᵥ (ε₁ ⨯₃ ε₂)) ∧
    (∀ (k : Fin 3 → ℝ) (ε₁ ε₂ : Fin 3 → ℂ),
      ofR (-k) ⬝ᵥ (ε₂ ⨯₃ ε₁) = ofR k ⬝ᵥ (ε₁ ⨯₃ ε₂)) ∧
    ofR lyEz ⬝ᵥ (vx ⨯₃ vy) ≠ 0 := by
  refine ⟨fun R hR k ε₁ ε₂ => ?_, fun k ε₁ ε₂ => ?_, ?_⟩
  · rw [show ofR (R *ᵥ k) = lyRotate R (ofR k) from rotate_ofReal R k]
    exact rotate_triple (det_of_mem hR) _ _ _
  · simp [ofR, dotProduct, Fin.sum_univ_three, cross_apply]; ring
  · simp [ofR, lyEz, vx, vy, dotProduct, Fin.sum_univ_three, cross_apply]

/-! ### Bose symmetry is needed -/

/-- The `J = 1` amplitude `ε · (ε₁ × ε₂)`, as a trilinear form independent of `k`. -/
private noncomputable def crossAmp : LyAmplitude := fun _ =>
  { toFun := fun ε => LinearMap.mk₂ ℂ (fun ε₁ ε₂ => ε ⬝ᵥ (ε₁ ⨯₃ ε₂))
      (by intros; simp [dotProduct_add])
      (by intros; simp [dotProduct_smul])
      (by intros; simp [dotProduct_add])
      (by intros; simp [dotProduct_smul])
    map_add' := by intros; ext; simp [add_dotProduct]
    map_smul' := by intros; ext; simp [smul_dotProduct] }

private lemma crossAmp_apply (k : Fin 3 → ℝ) (ε ε₁ ε₂ : Fin 3 → ℂ) :
    crossAmp k ε ε₁ ε₂ = ε ⬝ᵥ (ε₁ ⨯₃ ε₂) := rfl

/-- `ε · (ε₁ × ε₂)` is rotation covariant and nonzero on transverse photon polarizations, but
not Bose symmetric: without Bose symmetry the Landau–Yang conclusion fails. -/
example : LyRotationCovariant crossAmp ∧ ¬ LyBoseSymmetric crossAmp ∧
    crossAmp lyEz vz vx vy ≠ 0 := by
  refine ⟨fun R hR k _ ε ε₁ ε₂ _ _ => ?_, fun hBose => ?_, ?_⟩
  · rw [crossAmp_apply, crossAmp_apply]
    exact rotate_triple (det_of_mem hR) _ _ _
  · have h := hBose lyEz lyEz_unit vz vx vy vx_transverse vy_transverse
    rw [crossAmp_apply, crossAmp_apply] at h
    simp [vx, vy, vz, dotProduct, Fin.sum_univ_three, cross_apply] at h
    norm_num at h
  · rw [crossAmp_apply]
    simp [vx, vy, vz, dotProduct, Fin.sum_univ_three, cross_apply]

/-! ### Transversality is needed -/

/-- The `J = 1` amplitude `(ε · ε₁)(k · ε₂) - (ε · ε₂)(k · ε₁)`, which vanishes on transverse
photon polarizations. -/
private noncomputable def longAmp : LyAmplitude := fun k =>
  { toFun := fun ε => LinearMap.mk₂ ℂ
        (fun ε₁ ε₂ => (ε ⬝ᵥ ε₁) * (ofR k ⬝ᵥ ε₂) - (ε ⬝ᵥ ε₂) * (ofR k ⬝ᵥ ε₁))
      (by intros; simp [dotProduct_add]; ring)
      (by intros; simp [dotProduct_smul]; ring)
      (by intros; simp [dotProduct_add]; ring)
      (by intros; simp [dotProduct_smul]; ring)
    map_add' := by intros; ext; simp [add_dotProduct]; ring
    map_smul' := by intros; ext; simp [smul_dotProduct]; ring }

private lemma longAmp_apply (k : Fin 3 → ℝ) (ε ε₁ ε₂ : Fin 3 → ℂ) :
    longAmp k ε ε₁ ε₂ = (ε ⬝ᵥ ε₁) * (ofR k ⬝ᵥ ε₂) - (ε ⬝ᵥ ε₂) * (ofR k ⬝ᵥ ε₁) := rfl

/-- `(ε · ε₁)(k · ε₂) - (ε · ε₂)(k · ε₁)` is rotation covariant and Bose symmetric for all
(also non-transverse) inputs, but nonzero for the longitudinal photon polarization `ε₂ = e_z`:
the transversality hypothesis of PP-20.3 cannot be dropped. -/
example :
    (∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ k ε ε₁ ε₂,
      longAmp (R *ᵥ k) (lyRotate R ε) (lyRotate R ε₁) (lyRotate R ε₂) = longAmp k ε ε₁ ε₂) ∧
    (∀ k ε ε₁ ε₂, longAmp (-k) ε ε₂ ε₁ = longAmp k ε ε₁ ε₂) ∧
    longAmp lyEz vx vx vz ≠ 0 := by
  refine ⟨fun R hR k ε ε₁ ε₂ => ?_, fun k ε ε₁ ε₂ => ?_, ?_⟩
  · have hOrth := orth_of_mem hR
    rw [longAmp_apply, longAmp_apply,
      show ofR (R *ᵥ k) = lyRotate R (ofR k) from rotate_ofReal R k,
      rotate_dot hOrth, rotate_dot hOrth, rotate_dot hOrth, rotate_dot hOrth]
  · rw [longAmp_apply, longAmp_apply]
    simp [ofR, dotProduct, Fin.sum_univ_three]; ring
  · rw [longAmp_apply]
    simp [ofR, lyEz, vx, vz, dotProduct, Fin.sum_univ_three]

/-! ### The main theorem in use -/

/-- Any rotation-covariant, Bose-symmetric amplitude vanishes on the circular polarizations
`e_x ± i e_y` of photons along `e_z`. -/
example (M : LyAmplitude) (hCov : LyRotationCovariant M) (hBose : LyBoseSymmetric M)
    (ε : Fin 3 → ℂ) :
    M lyEz ε (vx + Complex.I • vy) (vx - Complex.I • vy) = 0 := by
  refine landauYang M hCov hBose lyEz lyEz_unit ε _ _ ?_ ?_ <;>
    simp [LyTransverse, lyEz, vx, vy, dotProduct, Fin.sum_univ_three]

end Coelestis.ParticlePhysics
