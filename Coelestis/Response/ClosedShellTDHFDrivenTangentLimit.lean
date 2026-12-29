import Coelestis.Response.ClosedShellTDHFDrivenProjectorFlow
import Coelestis.Response.ClosedShellTDHFRetardedResponse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# RS-09 · Retarded tangent of the actual driven TDHF solution

In a fixed finite orthonormal basis, scale a continuous Hermitian
one-body drive around a canonical stationary closed-shell projector.
With real permutation-symmetric ERIs and strict Casida stability, the
zero-initial retarded Casida response is the coupling derivative of the
actual nonlinear projector flow. Comparison with the affine tangent
trajectory by Grönwall gives a quadratic error and a two-sided
difference-quotient bound uniform on each compact forward time window.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Metric Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator Topology NNReal

namespace Coelestis.Response

open private twoElectronLinear flowFock flowFock_adjoint from
  Coelestis.Response.ClosedShellTDHFProjectorFlow
open private closedShellTDHF_commutator_coeff tdhf_ref_mul_vo tdhf_mul_ref_vo from
  Coelestis.Response.ClosedShellTDHFLinearization

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private abbrev M (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ

private def reference : M o v := fromBlocks 1 0 0 0

private def rotation (A X : M o v) : M o v := (-Complex.I) • (A * X - X * A)

private theorem rotation_add_left (A B X : M o v) :
    rotation (A + B) X = rotation A X + rotation B X := by
  simp only [rotation, add_mul, mul_add, add_sub_add_comm, smul_add]

private theorem rotation_add_right (A X Y : M o v) :
    rotation A (X + Y) = rotation A X + rotation A Y := by
  simp only [rotation, mul_add, add_mul, add_sub_add_comm, smul_add]

private theorem rotation_smul_left (c : ℝ) (A X : M o v) :
    rotation (c • A) X = c • rotation A X := by
  simp only [rotation, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact smul_comm (-Complex.I) c (A * X - X * A)

private theorem rotation_smul_right (c : ℝ) (A X : M o v) :
    rotation A (c • X) = c • rotation A X := by
  simp only [rotation, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact smul_comm (-Complex.I) c (A * X - X * A)

private theorem rotation_hermitian (A X : M o v) (hA : A.IsHermitian)
    (hX : X.IsHermitian) : (rotation A X).IsHermitian := by
  change (rotation A X)ᴴ = rotation A X
  rw [rotation, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA, hX, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, ← neg_sub (A * X) (X * A), smul_neg, neg_smul]

private theorem rotation_norm_le (A X : M o v) :
    ‖rotation A X‖ ≤ 2 * ‖A‖ * ‖X‖ := by
  rw [rotation, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    ‖A * X - X * A‖ ≤ ‖A * X‖ + ‖X * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖X‖ + ‖X‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖X‖ := by ring

private theorem reference_hermitian : (reference : M o v).IsHermitian := by
  ext p q
  cases p <;> cases q <;>
    simp [reference, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private theorem reference_idempotent : (reference : M o v) * reference = reference := by
  simp [reference, Matrix.fromBlocks_multiply]

private theorem reference_stationary (H : M o v) (e : o ⊕ v → ℝ)
    (h : H = diagonal (fun i => (e i : ℂ))) : rotation H reference = 0 := by
  let occ : o ⊕ v → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hRef : (reference : M o v) = diagonal occ := by
    ext p q
    cases p <;> cases q <;> simp [reference, occ, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, hRef, rotation, (Matrix.commute_diagonal _ _).eq, sub_self, smul_zero]

private noncomputable def interaction
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) : M o v →L[ℝ] M o v :=
  LinearMap.toContinuousLinearMap (twoElectronLinear g)

private theorem field_as_rotation (h X : M o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    closedShellTDHFField h g X = rotation (h + interaction g X) X := rfl

private theorem interaction_hermitian
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hg : IsRealERI g) (X : M o v)
    (hX : X.IsHermitian) : (interaction g X).IsHermitian := by
  have hh : (0 : M o v).IsHermitian := by simp [Matrix.IsHermitian]
  have h := flowFock_adjoint 0 hh g hg X
  rw [hX] at h
  change (closedShellTwoElectron (fun p q r s => (g p q r s : ℂ)) X)ᴴ =
    closedShellTwoElectron (fun p q r s => (g p q r s : ℂ)) X
  simpa only [flowFock, closedShellFock, zero_add] using h

private theorem tangent_hermitian (x y : v × o → ℝ) :
    (closedShellTDHFTangent x y).IsHermitian := by
  ext p q
  cases p <;> cases q <;>
    simp [closedShellTDHFTangent, Matrix.conjTranspose_apply]

private noncomputable def tangentMap :
    ((v × o → ℝ) × (v × o → ℝ)) →L[ℝ] M o v :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => closedShellTDHFTangent u.1 u.2
      map_add' := by
        intro u w
        ext p q
        cases p <;> cases q <;>
          apply Complex.ext <;> simp [closedShellTDHFTangent, add_comm]
      map_smul' := by
        intro c u
        ext p q
        cases p <;> cases q <;>
          apply Complex.ext <;>
          simp [closedShellTDHFTangent, Matrix.smul_apply] }

private theorem tangent_hasDerivAt
    (x y : ℝ → v × o → ℝ) (dx dy : v × o → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t) :
    HasDerivAt (fun s => closedShellTDHFTangent (x s) (y s)) (closedShellTDHFTangent dx dy) t := by
  have hx' : HasDerivAt x dx t := hasDerivAt_pi.mpr hx
  have hy' : HasDerivAt y dy t := hasDerivAt_pi.mpr hy
  exact ((tangentMap (o := o) (v := v)).hasFDerivAt).comp_hasDerivAt t (hx'.prodMk hy')

private theorem reference_rotation_diagonal (W : M o v) :
    (∀ i j : o, rotation W reference (Sum.inl i) (Sum.inl j) = 0) ∧
      (∀ a b : v, rotation W reference (Sum.inr a) (Sum.inr b) = 0) := by
  constructor <;> intro p q <;>
    simp [rotation, reference, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem rotation_apply (A X : M o v) (p q : o ⊕ v) :
    rotation A X p q = (-Complex.I) * ((A * X) p q - (X * A) p q) := rfl

private theorem canonical_homogeneous_vo
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hERI : IsRealERI g)
    (e : o ⊕ v → ℝ) (x y : v × o → ℝ) (Z GZ : M o v)
    (hZ : Z = closedShellTDHFTangent x y) (hGZ : GZ = interaction g Z) (p : v) (q : o) :
    (rotation (diagonal (fun i => (e i : ℂ))) Z + rotation GZ reference)
        (Sum.inr p) (Sum.inl q) =
      Complex.mk (((closedShellTDHFBlockA e g - closedShellTDHFBlockB g) *ᵥ y) (p, q))
        (-((closedShellTDHFBlockA e g + closedShellTDHFBlockB g) *ᵥ x) (p, q)) := by
  have hC := closedShellTDHF_commutator_coeff g hERI e x y p q
  have hGentry : GZ (Sum.inr p) (Sum.inl q) =
      closedShellTwoElectron (fun p q r s => (g p q r s : ℂ))
        (closedShellTDHFTangent x y) (Sum.inr p) (Sum.inl q) := by
    rw [hGZ, hZ] <;> rfl
  have hz : Z (Sum.inr p) (Sum.inl q) = Complex.mk (x (p, q)) (y (p, q)) := by
    rw [hZ] <;> rfl
  simp only [Matrix.add_apply, rotation_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, reference,
    tdhf_mul_ref_vo, tdhf_ref_mul_vo, sub_zero]
  rw [hz, ← mul_add, show (e (Sum.inr p) : ℂ) * Complex.mk (x (p, q)) (y (p, q)) -
    Complex.mk (x (p, q)) (y (p, q)) * (e (Sum.inl q) : ℂ) +
    GZ (Sum.inr p) (Sum.inl q) = GZ (Sum.inr p) (Sum.inl q) +
    (↑(e (Sum.inr p) - e (Sum.inl q)) : ℂ) * Complex.mk (x (p, q)) (y (p, q)) by
      rw [Complex.ofReal_sub]; ring, hGentry, hC]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 600000 in
private theorem canonical_tangent_coefficient
    (h0 : M o v) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (e : o ⊕ v → ℝ) (h0Herm : h0.IsHermitian) (hERI : IsRealERI g)
    (hCanon : h0 + interaction g reference = diagonal (fun i => (e i : ℂ)))
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (hV : V.IsSymm)
    (a : ℝ → ℝ) (t : ℝ) (x y : v × o → ℝ) :
    let Z := closedShellTDHFTangent x y
    let A := closedShellTDHFBlockA e g
    let B := closedShellTDHFBlockB g
    rotation (h0 + interaction g reference) Z +
        rotation (closedShellTDHFEnvelopePerturbation V a t + interaction g Z) reference =
      closedShellTDHFTangent ((A - B) *ᵥ y)
        (fun i => -((A + B) *ᵥ x) i + a t * voBlock V i) := by
  dsimp only
  let Z := closedShellTDHFTangent x y
  let F := h0 + interaction g reference
  let W := closedShellTDHFEnvelopePerturbation V a t
  let GZ := interaction g Z
  let A := closedShellTDHFBlockA e g
  let B := closedShellTDHFBlockB g
  let L := rotation F Z + rotation (W + GZ) reference
  let R := closedShellTDHFTangent ((A - B) *ᵥ y)
    (fun i => -((A + B) *ᵥ x) i + a t * voBlock V i)
  change L = R
  have hFH : F.IsHermitian := h0Herm.add (interaction_hermitian g hERI _ reference_hermitian)
  have hZH : Z.IsHermitian := tangent_hermitian x y
  have hForce := closedShellTDHF_envelope_force_vo V a t hV
  dsimp only at hForce
  have hLH : L.IsHermitian :=
    (rotation_hermitian F Z hFH hZH).add
      (rotation_hermitian (W + GZ) reference
        (hForce.1.add (interaction_hermitian g hERI Z hZH)) reference_hermitian)
  have hRH : R.IsHermitian := tangent_hermitian _ _
  have hDiag : F = diagonal (fun i => (e i : ℂ)) := hCanon
  have hSplit : L = (rotation F Z + rotation GZ reference) + rotation W reference := by
    change rotation F Z + rotation (W + GZ) reference = _
    rw [rotation_add_left W GZ reference, add_comm (rotation W reference), ← add_assoc]
  have hVO (p : v) (q : o) : L (Sum.inr p) (Sum.inl q) = R (Sum.inr p) (Sum.inl q) := by
    have hHom :
        (rotation F Z + rotation GZ reference) (Sum.inr p) (Sum.inl q) =
          Complex.mk (((A - B) *ᵥ y) (p, q)) (-((A + B) *ᵥ x) (p, q)) := by
      rw [hDiag]
      exact canonical_homogeneous_vo g hERI e x y Z GZ rfl rfl p q
    rw [hSplit, Matrix.add_apply, hHom]
    have hW : rotation W reference (Sum.inr p) (Sum.inl q) =
        Complex.mk 0 (a t * voBlock V (p, q)) := hForce.2 p q
    rw [hW]
    apply Complex.ext <;> simp [R, closedShellTDHFTangent]
  have hD := reference_rotation_diagonal (W + GZ)
  apply Matrix.ext
  intro p q
  rcases p with p | p <;> rcases q with q | q
  · have hZero : rotation F Z (Sum.inl p) (Sum.inl q) = 0 := by
      rw [hDiag]
      simp [rotation_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Z, closedShellTDHFTangent]
    change rotation F Z (Sum.inl p) (Sum.inl q) + rotation (W + GZ) reference (Sum.inl p) (Sum.inl q) = 0
    rw [hZero, hD.1 p q, add_zero]
  · exact ((hLH.apply (Sum.inl p) (Sum.inr q)).symm.trans
      (congrArg star (hVO q p))).trans (hRH.apply (Sum.inl p) (Sum.inr q))
  · exact hVO p q
  · have hZero : rotation F Z (Sum.inr p) (Sum.inr q) = 0 := by
      rw [hDiag]
      simp [rotation_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Z, closedShellTDHFTangent]
    change rotation F Z (Sum.inr p) (Sum.inr q) + rotation (W + GZ) reference (Sum.inr p) (Sum.inr q) = 0
    rw [hZero, hD.2 p q, add_zero]

set_option maxHeartbeats 500000 in
private theorem field_affine
    (h0 P k Z : M o v) (G : M o v →L[ℝ] M o v) (η : ℝ)
    (hStationary : rotation (h0 + G P) P = 0) :
    rotation (h0 + η • k + G (P + η • Z)) (P + η • Z) =
      η • (rotation (h0 + G P) Z + rotation (k + G Z) P) +
        η ^ 2 • rotation (k + G Z) Z := by
  have hF : h0 + η • k + G (P + η • Z) = (h0 + G P) + η • (k + G Z) := by
    simp only [map_add, map_smul, smul_add]
    abel
  rw [hF, rotation_add_left, rotation_add_right (h0 + G P) P (η • Z),
    hStationary, zero_add, rotation_smul_right η (h0 + G P) Z,
    rotation_smul_left η (k + G Z) (P + η • Z),
    rotation_add_right (k + G Z) P (η • Z), rotation_smul_right η (k + G Z) Z,
    smul_add η, smul_smul η η, ← pow_two η, ← add_assoc, ← smul_add η]

private theorem rotation_difference (A B C X Y : M o v) (hA : A = B + C) :
    rotation A X - rotation B Y = rotation A (X - Y) + rotation C Y := by
  have hX := rotation_add_right A (X - Y) Y
  rw [sub_add_cancel] at hX
  have hY : rotation A Y = rotation B Y + rotation C Y := by
    rw [hA, rotation_add_left]
  rw [hX, hY, add_sub_assoc, add_comm (rotation B Y), add_sub_cancel_right]

private theorem norm_fock_affine_le (h0 k U : M o v) (η K B : ℝ)
    (hη : |η| ≤ 1) (hK : ‖k‖ ≤ K) (hU : ‖U‖ ≤ B) :
    ‖h0 + η • k + U‖ ≤ ‖h0‖ + K + B := by
  have hScale : ‖η • k‖ ≤ K := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg k) hη).trans hK
  have hBase : ‖h0 + η • k‖ ≤ ‖h0‖ + K :=
    (norm_add_le h0 (η • k)).trans (add_le_add le_rfl hScale)
  exact (norm_add_le (h0 + η • k) U).trans (add_le_add hBase hU)

private theorem rotation_norm_le_of_le (A X : M o v) (a x : ℝ)
    (hA : ‖A‖ ≤ a) (hX : ‖X‖ ≤ x) : ‖rotation A X‖ ≤ 2 * a * x := by
  have hA₀ : 0 ≤ a := (norm_nonneg A).trans hA
  have hDouble : 2 * ‖A‖ ≤ 2 * a := mul_le_mul_of_nonneg_left hA (by norm_num)
  exact (rotation_norm_le A X).trans
    (mul_le_mul hDouble hX (norm_nonneg X) (mul_nonneg (by norm_num) hA₀))

private theorem rotation_lipschitz_scalar (a C R x : ℝ) :
    2 * (a + C * R) * x + 2 * (C * x) * R = 2 * (a + 2 * C * R) * x := by
  ring

private theorem rotation_fock_difference_norm (A B U X Y : M o v) (a C R : ℝ)
    (hF : A = B + U) (hA : ‖A‖ ≤ a + C * R) (hU : ‖U‖ ≤ C * ‖X - Y‖)
    (hY : ‖Y‖ ≤ R) :
    ‖rotation A X - rotation B Y‖ ≤ 2 * (a + 2 * C * R) * ‖X - Y‖ := by
  let W : M o v := X - Y
  have hFirst : ‖rotation A W‖ ≤ 2 * (a + C * R) * ‖W‖ :=
    rotation_norm_le_of_le A W (a + C * R) ‖W‖ hA le_rfl
  have hSecond : ‖rotation U Y‖ ≤ 2 * (C * ‖W‖) * R :=
    rotation_norm_le_of_le U Y (C * ‖W‖) R hU hY
  have hSum : ‖rotation A W + rotation U Y‖ ≤
      2 * (a + C * R) * ‖W‖ + 2 * (C * ‖W‖) * R :=
    (norm_add_le (rotation A W) (rotation U Y)).trans (add_le_add hFirst hSecond)
  rw [rotation_difference A B U X Y hF]
  exact hSum.trans_eq (rotation_lipschitz_scalar a C R ‖W‖)

private theorem field_lipschitz_bound
    (h0 k : M o v) (G : M o v →L[ℝ] M o v) (η K C R : ℝ)
    (hη : |η| ≤ 1) (hK : ‖k‖ ≤ K) (hC : 0 ≤ C)
    (hG : ∀ X, ‖G X‖ ≤ C * ‖X‖) (X Y : M o v) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) :
    ‖rotation (h0 + η • k + G X) X - rotation (h0 + η • k + G Y) Y‖ ≤
      (2 * (‖h0‖ + K + 2 * C * R)) * ‖X - Y‖ := by
  let FX := h0 + η • k + G X
  let FY := h0 + η • k + G Y
  have hGX : ‖G X‖ ≤ C * R :=
    (hG X).trans (mul_le_mul_of_nonneg_left hX hC)
  have hFX : ‖FX‖ ≤ ‖h0‖ + K + C * R :=
    norm_fock_affine_le h0 k (G X) η K (C * R) hη hK hGX
  have hLinear : G X = G Y + G (X - Y) := by
    rw [map_sub, add_comm (G Y), sub_add_cancel]
  have hSum : FX = FY + G (X - Y) := by
    dsimp only [FX, FY]
    rw [add_assoc (h0 + η • k) (G Y) (G (X - Y))]
    exact congrArg (fun U : M o v => h0 + η • k + U) hLinear
  exact rotation_fock_difference_norm FX FY (G (X - Y)) X Y (‖h0‖ + K) C R
    hSum hFX (hG (X - Y)) hY

set_option maxHeartbeats 800000 in
private theorem tangent_window_estimate
    (h0 P : M o v) (G : M o v →L[ℝ] M o v) (k Z : ℝ → M o v)
    (D : ℝ → ℝ → M o v) (Pbound : ℝ)
    (hk : Continuous k) (hPbound : 0 ≤ Pbound)
    (hDnorm : ∀ η t, ‖D η t‖ ≤ Pbound) (hPnorm : ‖P‖ ≤ Pbound)
    (hStart : ∀ η, D η 0 = P) (hZ0 : Z 0 = 0)
    (hStationary : rotation (h0 + G P) P = 0)
    (hD : ∀ η t, HasDerivAt (D η) (rotation (h0 + η • k t + G (D η t)) (D η t)) t)
    (hZ : ∀ t, HasDerivAt Z
      (rotation (h0 + G P) (Z t) + rotation (k t + G (Z t)) P) t)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
      ‖D η t - (P + η • Z t)‖ ≤ C * η ^ 2 := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ t).continuousAt
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨U₀, hU₀⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hZc.continuousOn
  obtain ⟨N, hN, hG⟩ := G.bound
  let K := max K₀ 0
  let U := max U₀ 0
  have hKn : 0 ≤ K := le_max_right _ _
  have hUn : 0 ≤ U := le_max_right _ _
  have hkB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖k t‖ ≤ K := (hK₀ t ht).trans (le_max_left _ _)
  have hZB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖Z t‖ ≤ U := (hU₀ t ht).trans (le_max_left _ _)
  let R := Pbound + U + 1
  have hRn : 0 ≤ R := by dsimp only [R]; positivity
  let E := 2 * U * (K + N * U)
  have hEn : 0 ≤ E := by dsimp only [E]; positivity
  let lip : ℝ := 2 * (‖h0‖ + K + 2 * N * R)
  have hLipPos : 0 ≤ lip := by dsimp only [lip]; positivity
  have hOneLip : 0 < 1 + lip := add_pos_of_pos_of_nonneg zero_lt_one hLipPos
  let L : ℝ≥0 := ⟨1 + lip, hOneLip.le⟩
  have hLp : 0 < (L : ℝ) := hOneLip
  have hLipLe : lip ≤ (L : ℝ) := by
    change lip ≤ 1 + lip
    exact le_add_of_nonneg_left zero_le_one
  let C := (E / (L : ℝ)) * (Real.exp ((L : ℝ) * T) - 1)
  have hCn : 0 ≤ C := mul_nonneg (div_nonneg hEn hLp.le)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hLp.le hT)))
  refine ⟨C, hCn, ?_⟩
  intro t ht η hη
  let F (s : ℝ) (X : M o v) := rotation (h0 + η • k s + G X) X
  let Y (s : ℝ) := P + η • Z s
  let dY (s : ℝ) := η • (rotation (h0 + G P) (Z s) + rotation (k s + G (Z s)) P)
  let S (_ : ℝ) := closedBall (0 : M o v) R
  have hLip (s : ℝ) (hs : s ∈ Ico (0 : ℝ) T) : LipschitzOnWith L (F s) (S s) := by
    refine LipschitzOnWith.of_dist_le_mul fun X hX Y₁ hY₁ => ?_
    have hXB : ‖X‖ ≤ R := by simpa only [S, mem_closedBall, dist_zero_right] using hX
    have hYB : ‖Y₁‖ ≤ R := by simpa only [S, mem_closedBall, dist_zero_right] using hY₁
    rw [dist_eq_norm, dist_eq_norm]
    have hb := field_lipschitz_bound h0 (k s) G η K N R hη (hkB s (Ico_subset_Icc_self hs))
      hN.le hG X Y₁ hXB hYB
    exact hb.trans (mul_le_mul_of_nonneg_right hLipLe (norm_nonneg _))
  have hYderiv (s : ℝ) : HasDerivAt Y (dY s) s := ((hZ s).const_smul η).const_add P
  have hStartY : Y 0 = P := by simp [Y, hZ0]
  have hDb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) T) : D η s ∈ S s := by
    rw [show S s = closedBall (0 : M o v) R from rfl, mem_closedBall, dist_zero_right]
    exact (hDnorm η s).trans (by dsimp only [R]; linarith)
  have hYb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) T) : Y s ∈ S s := by
    rw [show S s = closedBall (0 : M o v) R from rfl, mem_closedBall, dist_zero_right]
    have hPart : ‖η • Z s‖ ≤ U := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hη).trans (hZB s (Ico_subset_Icc_self hs))
    exact (norm_add_le _ _).trans ((add_le_add hPnorm hPart).trans (by dsimp only [R]; linarith))
  have hDefect (s : ℝ) (hs : s ∈ Ico (0 : ℝ) T) :
      dist (dY s) (F s (Y s)) ≤ E * η ^ 2 := by
    have hAff : F s (Y s) = dY s + η ^ 2 • rotation (k s + G (Z s)) (Z s) :=
      field_affine h0 P (k s) (Z s) G η hStationary
    rw [dist_eq_norm, hAff, show dY s - (dY s + η ^ 2 • rotation (k s + G (Z s)) (Z s)) =
      -(η ^ 2 • rotation (k s + G (Z s)) (Z s)) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg η)]
    have hks := hkB s (Ico_subset_Icc_self hs)
    have hzs := hZB s (Ico_subset_Icc_self hs)
    have hSum : ‖k s + G (Z s)‖ ≤ K + N * U :=
      (norm_add_le _ _).trans (add_le_add hks ((hG _).trans (mul_le_mul_of_nonneg_left hzs hN.le)))
    calc
      η ^ 2 * ‖rotation (k s + G (Z s)) (Z s)‖ ≤
        η ^ 2 * (2 * (K + N * U) * U) :=
          mul_le_mul_of_nonneg_left ((rotation_norm_le _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hSum (by norm_num)) hzs (norm_nonneg _)
              (mul_nonneg (by norm_num) (add_nonneg hKn (mul_nonneg hN.le hUn))))) (sq_nonneg η)
      _ = E * η ^ 2 := by dsimp only [E]; ring
  have hDc : Continuous (D η) := continuous_iff_continuousAt.mpr fun s => (hD η s).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun s => (hYderiv s).continuousAt
  have hComparison := dist_le_of_approx_trajectories_ODE_of_mem
    (f := D η) (g := Y) (v := F) (s := S) (K := L)
    (f' := fun s => F s (D η s)) (g' := dY) (εf := 0) (εg := E * η ^ 2) (δ := 0)
    hLip hDc.continuousOn (fun s _ => (hD η s).hasDerivWithinAt)
    (fun s _ => by rw [dist_self]) hDb hYc.continuousOn
    (fun s _ => (hYderiv s).hasDerivWithinAt) hDefect hYb (by rw [hStart η, hStartY, dist_self]) t ht
  rw [dist_eq_norm, zero_add, sub_zero] at hComparison
  refine hComparison.trans ((gronwallBound_mono le_rfl
    (mul_nonneg hEn (sq_nonneg η)) hLp.le ht.2).trans_eq ?_)
  rw [gronwallBound_of_K_ne_0 hLp.ne']
  dsimp only [C]
  simp only [div_eq_mul_inv]
  ring

private theorem quotient_error (X P Z : M o v) (η C : ℝ) (hη : η ≠ 0)
    (h : ‖X - (P + η • Z)‖ ≤ C * η ^ 2) :
    ‖η⁻¹ • (X - P) - Z‖ ≤ C * |η| := by
  have hEq : η⁻¹ • (X - P) - Z = η⁻¹ • (X - (P + η • Z)) := by
    rw [← sub_sub, smul_sub η⁻¹ (X - P) (η • Z), smul_smul, inv_mul_cancel₀ hη, one_smul]
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    |η|⁻¹ * ‖X - (P + η • Z)‖ ≤ |η|⁻¹ * (C * η ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (abs_nonneg _))
    _ = C * |η| := by
      have hn : |η| ≠ 0 := abs_ne_zero.mpr hη
      rw [← sq_abs η, pow_two]
      field_simp

set_option maxHeartbeats 800000 in
/-- The actual nonlinear projector family has the retarded Casida tangent at
zero drive coupling. The divided error is uniform on every finite forward window. -/
theorem closedShellTDHF_driven_tangent_limit
    (h0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (e : o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ)
    (h0Herm : h0.IsHermitian) (hERI : IsRealERI g) (hV : V.IsSymm) (ha : Continuous a)
    (hCanon : closedShellFock h0 (fun p q r s => (g p q r s : ℂ))
      (fromBlocks (1 : Matrix o o ℂ) 0 0 0) = diagonal (fun i => (e i : ℂ)))
    (hS : (closedShellTDHFBlockA e g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA e g + closedShellTDHFBlockB g).PosDef) :
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
    ∃ (D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (x y : ℝ → v × o → ℝ),
      let Z (t : ℝ) := closedShellTDHFTangent (x t) (y t)
      IsClosedShellTDHFEnvelopeResponse e g V a x y ∧ D 0 = (fun _ => P) ∧
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
          ‖D η t - (P + η • Z t)‖ ≤ C * η ^ 2 ∧
          (η ≠ 0 → ‖η⁻¹ • (D η t - P) - Z t‖ ≤ C * |η|)) ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun η : ℝ => D η t) (Z t) 0 := by
  dsimp only
  let P : M o v := reference
  let G := interaction g
  let k := closedShellTDHFEnvelopePerturbation V a
  let h (η t : ℝ) := h0 + η • k t
  have hkEq : k = fun t => (-a t) • (Matrix.of (fun p q => (V p q : ℂ)) : M o v) := by
    funext t
    ext p q
    simp [k, closedShellTDHFEnvelopePerturbation, Complex.real_smul]
  have hk : Continuous k := by
    rw [hkEq]
    exact ha.neg.smul continuous_const
  have hKH (t : ℝ) : (k t).IsHermitian := (closedShellTDHF_envelope_force_vo V a t hV).1
  have hHCont (η : ℝ) : Continuous (h η) := by
    have hScaled : Continuous (fun t : ℝ => η • k t) := hk.const_smul η
    exact continuous_const.add hScaled
  have hHHerm (η t : ℝ) : (h η t).IsHermitian :=
    h0Herm.add ((hKH t).smul (show IsSelfAdjoint η from star_trivial _))
  choose D hStart hFlow hUnique using fun η : ℝ =>
    closedShellTDHF_driven_projector_flow (h η) g P (hHCont η) (hHHerm η) hERI
      reference_hermitian reference_idempotent
  have hF0 : h0 + interaction g reference = diagonal (fun i => (e i : ℂ)) := hCanon
  have hStationary : rotation (h0 + G P) P = 0 :=
    reference_stationary (h0 + G P) e hF0
  have hUncoupled : D 0 = fun _ => P := by
    symm
    refine hUnique 0 (fun _ => P) rfl (fun t => ?_)
    have hZero : closedShellTDHFField (h 0 t) g P = 0 := by
      rw [field_as_rotation]
      simpa only [h, zero_smul, add_zero, G] using hStationary
    rw [hZero]
    exact hasDerivAt_const _ _
  have hRetarded := closedShellTDHF_retarded_response e g V a ha hS hP
  dsimp only at hRetarded
  have hExists : ∃ x y : ℝ → v × o → ℝ, IsClosedShellTDHFEnvelopeResponse e g V a x y :=
    ⟨_, _, hRetarded.1⟩
  obtain ⟨x, y, hResponse⟩ := hExists
  let Z (t : ℝ) := closedShellTDHFTangent (x t) (y t)
  have hResp := hResponse
  unfold IsClosedShellTDHFEnvelopeResponse at hResp
  dsimp only at hResp
  have hZ0 : Z 0 = 0 := by
    dsimp only [Z]
    rw [hResp.1, hResp.2.1]
    ext p q
    cases p <;> cases q <;> simp [closedShellTDHFTangent] <;> rfl
  have hZ (t : ℝ) : HasDerivAt Z
      (rotation (h0 + G P) (Z t) + rotation (k t + G (Z t)) P) t := by
    have hT := tangent_hasDerivAt x y _ _ t
      (fun i => (hResp.2.2 t i).1) (fun i => (hResp.2.2 t i).2)
    exact hT.congr_deriv (canonical_tangent_coefficient h0 g e h0Herm hERI hF0 V hV a t
      (x t) (y t)).symm
  let Pbound := Real.sqrt (Fintype.card (o ⊕ v)) *
    (open scoped Matrix.Norms.Frobenius in ‖P‖)
  have hPnorm : ‖P‖ ≤ Pbound := linfty_opNorm_le_sqrt_card_mul_frobenius_norm P
  have hPbound : 0 ≤ Pbound := (norm_nonneg P).trans hPnorm
  have hDnorm (η t : ℝ) : ‖D η t‖ ≤ Pbound := by
    have hb := linfty_opNorm_le_sqrt_card_mul_frobenius_norm (D η t)
    rw [(hFlow η t).2.2.2.2] at hb
    exact hb
  have hD (η t : ℝ) :
      HasDerivAt (D η) (rotation (h0 + η • k t + G (D η t)) (D η t)) t := by
    simpa only [field_as_rotation, h, G] using (hFlow η t).1
  have hWindow (T : ℝ) (hT : 0 ≤ T) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
        ‖D η t - (P + η • Z t)‖ ≤ C * η ^ 2 ∧
        (η ≠ 0 → ‖η⁻¹ • (D η t - P) - Z t‖ ≤ C * |η|) := by
    obtain ⟨C, hCn, hBound⟩ := tangent_window_estimate h0 P G k Z D Pbound hk hPbound
      hDnorm hPnorm hStart hZ0 hStationary hD hZ T hT
    exact ⟨C, hCn, fun t ht η hη =>
      ⟨hBound t ht η hη, fun hne => quotient_error _ _ _ _ _ hne (hBound t ht η hη)⟩⟩
  refine ⟨D, x, y, hResponse, hUncoupled, ?_, hWindow, ?_⟩
  · intro η
    exact ⟨hStart η, fun t => ⟨(hFlow η t).1, (hFlow η t).2.1, (hFlow η t).2.2.1⟩, hUnique η⟩
  · intro t ht
    obtain ⟨C, _, hEstimate⟩ := hWindow t ht
    have hD0 : D 0 t = P := congrFun hUncoupled t
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simp only [zero_add, hD0]
    have hNear : ∀ᶠ η : ℝ in 𝓝[≠] (0 : ℝ), |η| ≤ 1 := by
      have hh : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), |η| < 1 :=
        (continuous_abs.continuousAt : ContinuousAt (fun η : ℝ => |η|) 0).tendsto.eventually
          (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
      exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hlt => hlt.le
    have hNonzero : ∀ᶠ η : ℝ in 𝓝[≠] (0 : ℝ), η ≠ 0 := self_mem_nhdsWithin
    have hRate : Tendsto (fun η : ℝ => C * |η|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hh : Continuous (fun η : ℝ => C * |η|) := continuous_const.mul continuous_abs
      simpa only [abs_zero, mul_zero] using
        (hh.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((hNear.and hNonzero).mono fun η hη =>
        (hEstimate t ⟨ht, le_rfl⟩ η hη.1).2 hη.2) hRate

end Coelestis.Response
