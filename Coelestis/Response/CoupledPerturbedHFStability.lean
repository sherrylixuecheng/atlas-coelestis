import Coelestis.Response.CoupledPerturbedHFBranch
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# RS-08 · Strict local stability of the perturbed RHF branch

In a finite real canonical orbital basis with a fixed orthonormal metric,
a positive-definite real CPHF Hessian gives a locally minimizing branch for
the closed-shell RHF energy and its exact occupied–virtual response. For each
sufficiently small field the energy is strictly higher at every distinct
sufficiently nearby real orthogonal projector of the prescribed trace.

The proof uses the exact quadratic energy difference between projectors at
a stationary density. A normalized sequence of competing density differences
would limit to a nonzero tangent of the reference projector, on which the
quadratic form is twice the CPHF form. The comparison is local and restricted
to real closed-shell densities in the fixed basis.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ContDiff

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

section EnergyDifference

variable {n : Type*} [Fintype n]

private def stabilityPair (A B : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

private lemma stabilityPair_add_left (A B C : Matrix n n ℝ) :
    stabilityPair (A + B) C = stabilityPair A C + stabilityPair B C := by
  simp [stabilityPair, add_mul, Finset.sum_add_distrib]

private lemma stabilityPair_add_right (A B C : Matrix n n ℝ) :
    stabilityPair A (B + C) = stabilityPair A B + stabilityPair A C := by
  simp [stabilityPair, mul_add, Finset.sum_add_distrib]

private lemma stabilityPair_smul (c : ℝ) (A B : Matrix n n ℝ) :
    stabilityPair (c • A) (c • B) = c ^ 2 * stabilityPair A B := by
  simp only [stabilityPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma rhfTwoElectron_add_matrix (eri : n → n → n → n → ℝ) (A B : Matrix n n ℝ) :
    rhfTwoElectron eri (A + B) = rhfTwoElectron eri A + rhfTwoElectron eri B := by
  ext i j
  simp [rhfTwoElectron, add_mul, Finset.sum_add_distrib]

private lemma rhfTwoElectron_smul_matrix (eri : n → n → n → n → ℝ)
    (c : ℝ) (A : Matrix n n ℝ) :
    rhfTwoElectron eri (c • A) = c • rhfTwoElectron eri A := by
  ext i j
  simp [rhfTwoElectron, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma rhfTwoElectron_continuous (eri : n → n → n → n → ℝ) :
    Continuous (rhfTwoElectron eri) := by
  apply continuous_matrix
  intro i j
  simp only [rhfTwoElectron, of_apply]
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    (continuous_id.matrix_elem k l).mul continuous_const

private lemma stabilityPair_trace (A B : Matrix n n ℝ) (hA : A.IsSymm) :
    stabilityPair A B = (B * A).trace := by
  simp only [stabilityPair, trace, diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hA.apply j i, mul_comm]

variable [DecidableEq n]

private def stabilityForm (eri : n → n → n → n → ℝ) (P F X : Matrix n n ℝ) : ℝ :=
  2 * (F * (1 - P - P) * (X * X)).trace + stabilityPair X (rhfTwoElectron eri X)

private lemma stabilityForm_smul (eri : n → n → n → n → ℝ)
    (P F X : Matrix n n ℝ) (c : ℝ) :
    stabilityForm eri P F (c • X) = c ^ 2 * stabilityForm eri P F X := by
  simp only [stabilityForm, rhfTwoElectron_smul_matrix, stabilityPair_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, smul_eq_mul]
  ring

private lemma stabilityForm_continuous (eri : n → n → n → n → ℝ) :
    Continuous (fun z : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ =>
      stabilityForm eri z.1 z.2.1 z.2.2) := by
  have hX : Continuous (fun z : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ => z.2.2) :=
    continuous_snd.snd
  have hF : Continuous (fun z : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ => z.2.1) :=
    continuous_snd.fst
  have hG := (rhfTwoElectron_continuous eri).comp hX
  unfold stabilityForm stabilityPair
  exact (continuous_const.mul ((hF.mul
      ((continuous_const.sub continuous_fst).sub continuous_fst)).mul
      (hX.mul hX)).matrix_trace).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hX.matrix_elem i j).mul (hG.matrix_elem i j))

private lemma projector_difference_sq (P Q : Matrix n n ℝ)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (Q - P) * (Q - P) = (Q - P) - (Q - P) * P - P * (Q - P) := by
  calc
    _ = Q * Q - Q * P - P * Q + P * P := by noncomm_ring
    _ = Q - Q * P - P * Q + P := by rw [hP, hQ]
    _ = (Q - P) - (Q - P) * P - P * (Q - P) := by
      symm
      calc
        _ = Q - P - Q * P + P * P - P * Q + P * P := by noncomm_ring
        _ = Q - Q * P - P * Q + P := by rw [hP]; abel

private lemma trace_projector_difference (P Q F : Matrix n n ℝ)
    (hP : P * P = P) (hQ : Q * Q = Q) (hComm : F * P = P * F) :
    (F * (1 - P - P) * ((Q - P) * (Q - P))).trace = (F * (Q - P)).trace := by
  let A := F * (1 - P - P)
  let X := Q - P
  have hAP : A * P = -(F * P) := by
    change F * (1 - P - P) * P = -(F * P)
    rw [show F * (1 - P - P) * P = F * (P - P * P - P * P) by noncomm_ring, hP]
    noncomm_ring
  have hPA : P * A = A * P := by
    calc
      P * A = (P * F) * (1 - P - P) := (Matrix.mul_assoc _ _ _).symm
      _ = (F * P) * (1 - P - P) := by rw [hComm]
      _ = A * P := by dsimp [A]; noncomm_ring
  change (A * (X * X)).trace = (F * X).trace
  rw [show X * X = X - X * P - P * X from projector_difference_sq P Q hP hQ]
  simp only [mul_sub, trace_sub, trace_mul_cycle' A X P, ← Matrix.mul_assoc A P X,
    ← Matrix.mul_assoc P A X, hPA, hAP, neg_mul, trace_neg]
  rw [show A * X = F * X - F * P * X - F * P * X by dsimp [A]; noncomm_ring]
  simp only [trace_sub]
  ring

private lemma rhf_energy_difference (h V : Matrix n n ℝ)
    (eri : n → n → n → n → ℝ) (hERI : IsRealERI eri) (t : ℝ) (P Q : Matrix n n ℝ)
    (hPs : P.IsSymm) (hQs : Q.IsSymm) (hP : P * P = P) (hQ : Q * Q = Q)
    (hComm : rhfFock h V eri t P * P = P * rhfFock h V eri t P) :
    rhfEnergy h V eri t Q - rhfEnergy h V eri t P =
      stabilityForm eri P (rhfFock h V eri t P) (Q - P) := by
  let H := h + t • V
  let X := Q - P
  have hE (D : Matrix n n ℝ) :
      rhfEnergy h V eri t D =
        2 * stabilityPair D H + stabilityPair D (rhfTwoElectron eri D) := by
    simp only [rhfEnergy, stabilityPair, H, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hSplit : Q = P + X := by dsimp [X]; abel
  have hB : stabilityPair P (rhfTwoElectron eri X) = stabilityPair X (rhfTwoElectron eri P) :=
    sum_mul_rhfTwoElectron_comm hERI P X
  have hXs : X.IsSymm := hQs.sub hPs
  have hF : rhfFock h V eri t P = H + rhfTwoElectron eri P := rfl
  calc
    _ = 2 * stabilityPair X (rhfFock h V eri t P) +
        stabilityPair X (rhfTwoElectron eri X) := by
      rw [hE Q, hE P, hSplit, rhfTwoElectron_add_matrix, hF]
      simp only [stabilityPair_add_left, stabilityPair_add_right, hB]
      ring
    _ = _ := by
      rw [stabilityPair_trace X _ hXs, stabilityForm, trace_projector_difference P Q _ hP hQ hComm]

end EnergyDifference

private lemma cphf_reference_stabilityForm (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (ε : o ⊕ v → ℝ) (hERI : IsRealERI eri) (U : v × o → ℝ) :
    stabilityForm eri occProj (diagonal ε) (ovDensity U) =
      2 * (U ⬝ᵥ (cphfMatrix ε eri *ᵥ U)) := by
  let X : Matrix (o ⊕ v) (o ⊕ v) ℝ := ovDensity U
  let e : o ⊕ v → ℝ := Sum.elim (fun i => -ε (Sum.inl i)) (fun a => ε (Sum.inr a))
  have hX : X.IsSymm := by
    ext p q
    rcases p with p | p <;> rcases q with q | q <;> simp [X, ovDensity]
  have hDiagonal : diagonal ε * (1 - occProj - occProj) = diagonal e := by
    ext p q
    rw [diagonal_mul]
    rcases p with p | p <;> rcases q with q | q <;>
      simp [e, occProj, Matrix.one_apply, Matrix.diagonal_apply] <;> split <;> simp_all <;> ring
  have hTrace : (diagonal e * (X * X)).trace =
      ∑ a, ∑ i, (ε (Sum.inr a) - ε (Sum.inl i)) * (U (a, i) * U (a, i)) := by
    simp only [trace, diag_apply, diagonal_mul]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, e, Sum.elim_inl,
      Sum.elim_inr, X, ovDensity, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset o)) (t := (Finset.univ : Finset v))]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  let G := rhfTwoElectron eri X
  have hPair : stabilityPair X G = 2 * ∑ a, ∑ i, U (a, i) * G (Sum.inr a) (Sum.inl i) := by
    simp only [stabilityPair, Fintype.sum_sum_type, X, ovDensity, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_comm (s := (Finset.univ : Finset o)) (t := (Finset.univ : Finset v))]
    simp_rw [show ∀ i a, G (Sum.inl i) (Sum.inr a) = G (Sum.inr a) (Sum.inl i) from
        fun i a => rhfTwoElectron_symm_apply hERI hX (Sum.inr a) (Sum.inl i)]
    ring
  change 2 * (diagonal ε * (1 - occProj - occProj) * (X * X)).trace + stabilityPair X G = _
  rw [hDiagonal, hTrace, hPair]
  simp only [dotProduct, Fintype.sum_prod_type, cphfMatrix_mulVec_apply hERI]
  change 2 * (∑ a, ∑ i, (ε (Sum.inr a) - ε (Sum.inl i)) * (U (a, i) * U (a, i))) +
    2 * (∑ a, ∑ i, U (a, i) * G (Sum.inr a) (Sum.inl i)) =
      2 * ∑ a, ∑ i, U (a, i) *
        ((ε (Sum.inr a) - ε (Sum.inl i)) * U (a, i) + G (Sum.inr a) (Sum.inl i))
  rw [← mul_add]
  congr 1
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

private lemma ovDensity_zero_stability : ovDensity (0 : v × o → ℝ) =
    (0 : Matrix (o ⊕ v) (o ⊕ v) ℝ) := by
  ext p q
  change ovDensity (0 : v × o → ℝ) p q = (0 : ℝ)
  rcases p with p | p <;> rcases q with q | q <;> simp [ovDensity, Matrix.zero_apply]

private lemma stability_isSymm_of_tendsto {n : Type*} {X : ℕ → Matrix n n ℝ}
    {Y : Matrix n n ℝ} (hXlim : Tendsto X atTop (𝓝 Y))
    (hXs : ∀ k, (X k).IsSymm) : Y.IsSymm := by
  ext p q
  have hpq := ((continuous_id.matrix_elem p q).tendsto Y).comp hXlim
  have hqp := ((continuous_id.matrix_elem q p).tendsto Y).comp hXlim
  exact tendsto_nhds_unique hqp (hpq.congr fun k => (hXs k).apply q p)

private lemma stability_projector_scaled_tangent {n : Type*} [Fintype n] [DecidableEq n]
    {P Q X : Matrix n n ℝ} {r : ℝ}
    (hr : r ≠ 0) (hScale : r • X = Q - P) (hP : P * P = P) (hQ : Q * Q = Q) :
    X = X * P + P * X + r • (X * X) := by
  have hSq := projector_difference_sq P Q hP hQ
  rw [← hScale] at hSq
  have h := congrArg (fun A : Matrix n n ℝ => r⁻¹ • A) hSq
  have hInv : r⁻¹ * (r * r) = r := by
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, hInv,
    inv_mul_cancel₀ hr, one_smul] at h
  calc
    X = (X - X * P - P * X) + (X * P + P * X) := by abel
    _ = _ := by rw [← h]; abel

private lemma stability_projector_tangent_of_tendsto {n : Type*} [Fintype n]
    {P₀ : Matrix n n ℝ}
    {P X : ℕ → Matrix n n ℝ} {r : ℕ → ℝ} {Y : Matrix n n ℝ}
    (hPlim : Tendsto P atTop (𝓝 P₀)) (hXlim : Tendsto X atTop (𝓝 Y))
    (hrlim : Tendsto r atTop (𝓝 0))
    (hTangent : ∀ k, X k = X k * P k + P k * X k + r k • (X k * X k)) :
    Y = Y * P₀ + P₀ * Y := by
  have hMul : Continuous (fun z : (Matrix n n ℝ) × (Matrix n n ℝ) => z.1 * z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hSmul : Continuous (fun z : ℝ × Matrix n n ℝ => z.1 • z.2) :=
    continuous_matrix fun p q => continuous_fst.mul (continuous_snd.matrix_elem p q)
  have hLeft := (hMul.tendsto (Y, P₀)).comp (hXlim.prodMk_nhds hPlim)
  have hRight := (hMul.tendsto (P₀, Y)).comp (hPlim.prodMk_nhds hXlim)
  have hSquare := (hMul.tendsto (Y, Y)).comp (hXlim.prodMk_nhds hXlim)
  have hRest := (hSmul.tendsto (0, Y * Y)).comp (hrlim.prodMk_nhds hSquare)
  have hLimit := (hLeft.add hRight).add hRest
  change Tendsto (fun k => X k * P k + P k * X k + r k • (X k * X k)) atTop
    (𝓝 (Y * P₀ + P₀ * Y + (0 : ℝ) • (Y * Y))) at hLimit
  rw [zero_smul, add_zero] at hLimit
  exact tendsto_nhds_unique hXlim (hLimit.congr fun k => (hTangent k).symm)

private lemma cphf_reference_stabilityForm_pos
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hERI : IsRealERI eri) (hPos : (cphfMatrix ε eri).PosDef)
    {Y : Matrix (o ⊕ v) (o ⊕ v) ℝ} (hYs : Y.IsSymm) (hYne : Y ≠ 0)
    (hYtan : Y = Y * occProj + occProj * Y) :
    0 < stabilityForm eri occProj (diagonal ε) Y := by
  let U := voBlock Y
  have hYov : Y = ovDensity U := (isOV_iff hYs).mp hYtan
  have hUne : U ≠ 0 := by
    intro hU
    apply hYne
    rw [hYov, hU, ovDensity_zero_stability]
  have hPositive : 0 < U ⬝ᵥ (cphfMatrix ε eri *ᵥ U) := by
    simpa only [star_trivial] using hPos.dotProduct_mulVec_pos hUne
  calc
    0 < 2 * (U ⬝ᵥ (cphfMatrix ε eri *ᵥ U)) :=
      mul_pos (by norm_num) hPositive
    _ = stabilityForm eri occProj (diagonal ε) Y := by
      rw [hYov, cphf_reference_stabilityForm eri ε hERI]

private lemma compact_normalized_subsequence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (W : ℕ → E) (hW : ∀ k, W k ≠ 0) :
    ∃ (X : ℕ → E) (Y : E) (j : ℕ → ℕ), ‖Y‖ = 1 ∧ StrictMono j ∧
      Tendsto (X ∘ j) atTop (𝓝 Y) ∧ ∀ k, ‖W k‖ • X k = W k := by
  let X (k : ℕ) : E := ‖W k‖⁻¹ • W k
  have hNorm (k : ℕ) : 0 < ‖W k‖ := norm_pos_iff.mpr (hW k)
  have hSphere (k : ℕ) : X k ∈ Metric.sphere (0 : E) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, X, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hNorm k).le), inv_mul_cancel₀ (hNorm k).ne']
  obtain ⟨Y, hY, j, hj, hX⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hSphere
  have hYnorm : ‖Y‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hY
  refine ⟨X, Y, j, hYnorm, hj, hX, ?_⟩
  intro k
  simp only [X, smul_smul, mul_inv_cancel₀ (hNorm k).ne', one_smul]

private lemma stabilityForm_nonpos_of_smul {n : Type*} [Fintype n] [DecidableEq n]
    (eri : n → n → n → n → ℝ)
    (P F X : Matrix n n ℝ) {r : ℝ} (hr : 0 < r)
    (h : stabilityForm eri P F (r • X) ≤ 0) : stabilityForm eri P F X ≤ 0 := by
  rw [stabilityForm_smul] at h
  by_contra! hPositive
  exact (not_lt_of_ge h) (mul_pos (sq_pos_of_pos hr) hPositive)

open scoped Matrix.Norms.Elementwise in
private lemma compact_scaled_matrix_subsequence {n : Type*} [Fintype n]
    (W : ℕ → Matrix n n ℝ) (hW : ∀ k, W k ≠ 0) (hWlim : Tendsto W atTop (𝓝 0)) :
    ∃ (r : ℕ → ℝ) (X : ℕ → Matrix n n ℝ) (Y : Matrix n n ℝ) (j : ℕ → ℕ),
      StrictMono j ∧ Tendsto (r ∘ j) atTop (𝓝 0) ∧ Tendsto (X ∘ j) atTop (𝓝 Y) ∧
      Y ≠ 0 ∧ (∀ k, 0 < r k) ∧ (∀ k, r k • X k = W k) := by
  let : ProperSpace (Matrix n n ℝ) := pi_properSpace
  obtain ⟨X, Y, j, hYnorm, hj, hXlim, hScale⟩ := compact_normalized_subsequence W hW
  let r (k : ℕ) : ℝ := ‖W k‖
  have hrlim : Tendsto (r ∘ j) atTop (𝓝 0) := by
    have h := (continuous_norm.tendsto (0 : Matrix n n ℝ)).comp (hWlim.comp hj.tendsto_atTop)
    rw [norm_zero] at h
    exact h
  have hYne : Y ≠ 0 := by
    intro hZero
    rw [hZero, norm_zero] at hYnorm
    exact zero_ne_one hYnorm
  exact ⟨r, X, Y, j, hj, hrlim, hXlim, hYne, fun k => norm_pos_iff.mpr (hW k), hScale⟩

private lemma stabilityForm_nonpos_of_tendsto {n : Type*} [Fintype n] [DecidableEq n]
    (eri : n → n → n → n → ℝ) {P F X : ℕ → Matrix n n ℝ} {P₀ F₀ Y : Matrix n n ℝ}
    (hP : Tendsto P atTop (𝓝 P₀)) (hF : Tendsto F atTop (𝓝 F₀))
    (hX : Tendsto X atTop (𝓝 Y)) (hGap : ∀ k, stabilityForm eri (P k) (F k) (X k) ≤ 0) :
    stabilityForm eri P₀ F₀ Y ≤ 0 := by
  have hProduct : Tendsto (fun k => (P k, F k, X k)) atTop (𝓝 (P₀, F₀, Y)) :=
    hP.prodMk_nhds (hF.prodMk_nhds hX)
  have hForm := (stabilityForm_continuous eri).tendsto (P₀, F₀, Y)
  have hGapLim := hForm.comp hProduct
  change Tendsto (fun k => stabilityForm eri (P k) (F k) (X k)) atTop
    (𝓝 (stabilityForm eri P₀ F₀ Y)) at hGapLim
  exact le_of_tendsto hGapLim (Eventually.of_forall hGap)

private lemma rhf_no_competing_projector_sequence {n : Type*} [Fintype n] [DecidableEq n]
    (eri : n → n → n → n → ℝ) (P₀ F₀ : Matrix n n ℝ)
    (hPositive : ∀ Y : Matrix n n ℝ, Y.IsSymm → Y ≠ 0 → Y = Y * P₀ + P₀ * Y →
      0 < stabilityForm eri P₀ F₀ Y)
    (P Q F : ℕ → Matrix n n ℝ)
    (hP0 : Tendsto P atTop (𝓝 P₀)) (hQ0 : Tendsto Q atTop (𝓝 P₀))
    (hF0 : Tendsto F atTop (𝓝 F₀))
    (hPs : ∀ k, (P k).IsSymm) (hQs : ∀ k, (Q k).IsSymm)
    (hPi : ∀ k, P k * P k = P k) (hQ : ∀ k, Q k * Q k = Q k)
    (hNe : ∀ k, Q k ≠ P k)
    (hGap : ∀ k, stabilityForm eri (P k) (F k) (Q k - P k) ≤ 0) : False := by
  let Δ (k : ℕ) : Matrix n n ℝ := Q k - P k
  have hΔne (k : ℕ) : Δ k ≠ 0 := sub_ne_zero.mpr (hNe k)
  have hΔlim : Tendsto Δ atTop (𝓝 0) := by
    have h := hQ0.sub hP0
    rw [sub_self] at h
    exact h
  obtain ⟨r, X, Y, j, hj, hrlim, hXlim, hYne, hr, hScale⟩ :=
    compact_scaled_matrix_subsequence Δ hΔne hΔlim
  have hSub := hj.tendsto_atTop
  have hPlim := hP0.comp hSub
  have hFlim := hF0.comp hSub
  have hXs (k : ℕ) : (X k).IsSymm := by
    have hXeq : X k = (r k)⁻¹ • Δ k := calc
      X k = (r k)⁻¹ • (r k • X k) := by rw [smul_smul, inv_mul_cancel₀ (hr k).ne', one_smul]
      _ = _ := congrArg (fun A : Matrix n n ℝ => (r k)⁻¹ • A) (hScale k)
    rw [hXeq]
    exact ((hQs k).sub (hPs k)).smul (r k)⁻¹
  have hYs : Y.IsSymm := stability_isSymm_of_tendsto hXlim (fun k => hXs (j k))
  have hTangent (k : ℕ) : X k = X k * P k + P k * X k + r k • (X k * X k) :=
    stability_projector_scaled_tangent (hr k).ne' (hScale k) (hPi k) (hQ k)
  have hYtan : Y = Y * P₀ + P₀ * Y :=
    stability_projector_tangent_of_tendsto hPlim hXlim hrlim (fun k => hTangent (j k))
  have hNonpos (k : ℕ) : stabilityForm eri (P k) (F k) (X k) ≤ 0 :=
    stabilityForm_nonpos_of_smul eri (P k) (F k) (X k) (hr k) (by rw [hScale k]; exact hGap k)
  have hNonposLim : stabilityForm eri P₀ F₀ Y ≤ 0 :=
    stabilityForm_nonpos_of_tendsto eri hPlim hFlim hXlim (fun k => hNonpos (j k))
  exact (not_lt_of_ge hNonposLim) (hPositive Y hYs hYne hYtan)

private lemma rhf_stationary_branch_strict_comparison
    (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hERI : IsRealERI eri) (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hPos : (cphfMatrix ε eri).PosDef)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ) (hD0 : D 0 = occProj)
    (hDC : ContinuousAt D 0) :
    ∀ᶠ z : ℝ × Matrix (o ⊕ v) (o ⊕ v) ℝ in 𝓝 (0, occProj),
      IsRHFSolution (rhfFock h V eri z.1 (D z.1)) (D z.1) (Fintype.card o) →
      z.2.IsSymm → z.2 * z.2 = z.2 → z.2 ≠ D z.1 →
        rhfEnergy h V eri z.1 (D z.1) < rhfEnergy h V eri z.1 z.2 := by
  classical
  let M := Matrix (o ⊕ v) (o ⊕ v) ℝ
  letI : FirstCountableTopology (Matrix (o ⊕ v) (o ⊕ v) ℝ) :=
    inferInstanceAs (FirstCountableTopology ((o ⊕ v) → (o ⊕ v) → ℝ))
  by_contra hBad
  rw [not_eventually] at hBad
  push Not at hBad
  obtain ⟨z, hz, hBad⟩ := exists_seq_forall_of_frequently hBad
  let P (k : ℕ) : M := D (z k).1
  let Q (k : ℕ) : M := (z k).2
  let F (k : ℕ) : M := rhfFock h V eri (z k).1 (P k)
  have hP (k : ℕ) : IsRHFSolution (F k) (P k) (Fintype.card o) := (hBad k).1
  have hQs (k : ℕ) : (Q k).IsSymm := (hBad k).2.1
  have hQ (k : ℕ) : Q k * Q k = Q k := (hBad k).2.2.1
  have htlim : Tendsto (fun k => (z k).1) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0, (occProj : M))).comp hz
  have hPlim : Tendsto P atTop (𝓝 (occProj : M)) := by
    rw [← hD0]
    exact hDC.tendsto.comp htlim
  have hQlim : Tendsto Q atTop (𝓝 (occProj : M)) :=
    (continuous_snd.tendsto (0, (occProj : M))).comp hz
  have hFlim : Tendsto F atTop (𝓝 (diagonal ε)) := by
    have hG := ((rhfTwoElectron_continuous eri).tendsto (occProj : M)).comp hPlim
    rw [← hCanon]
    exact (tendsto_const_nhds.add (htlim.smul (tendsto_const_nhds (x := V)))).add hG
  apply rhf_no_competing_projector_sequence eri occProj (diagonal ε)
    (fun _ => cphf_reference_stabilityForm_pos eri ε hERI hPos) P Q F hPlim hQlim hFlim
    (fun k => (hP k).symm) hQs (fun k => (hP k).idem) hQ (fun k => (hBad k).2.2.2.1)
  intro k
  have hEnergy : rhfEnergy h V eri (z k).1 (Q k) - rhfEnergy h V eri (z k).1 (P k) ≤ 0 :=
    sub_nonpos.mpr (hBad k).2.2.2.2
  rw [rhf_energy_difference h V eri hERI _ _ _ (hP k).symm (hQs k) (hP k).idem (hQ k)
    (hP k).comm] at hEnergy
  exact hEnergy

/-- Positive real orbital curvature yields a strict local minimum along the
stationary RHF branch, with the same exact linear density response. -/
theorem exists_rhf_locally_minimizing_branch_of_posDef_cphf
    (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hh : h.IsSymm) (hV : V.IsSymm) (hERI : IsRealERI eri)
    (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hPos : (cphfMatrix ε eri).PosDef) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ, D 0 = occProj ∧
      (∀ p q, ContDiffAt ℝ 1 (fun t => D t p q) 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        IsRHFSolution (rhfFock h V eri t (D t)) (D t) (Fintype.card o) ∧
        ∀ᶠ Q in 𝓝 (D t), Q.IsSymm → Q * Q = Q → Q.trace = (Fintype.card o : ℝ) →
          Q ≠ D t → rhfEnergy h V eri t (D t) < rhfEnergy h V eri t Q) ∧
      ∀ p q, HasDerivAt (fun t => D t p q)
        (ovDensity (-((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V)) p q) 0 := by
  have hDet : (cphfMatrix ε eri).det ≠ 0 :=
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit))
  obtain ⟨D, hD0, hSmooth, hStationary, hResponse⟩ :=
    exists_rhf_stationary_branch_of_nonsingular_cphf h V eri ε hh hV hERI hCanon hDet
  have hDC : ContinuousAt D 0 :=
    continuousAt_pi.2 (fun p => continuousAt_pi.2 (fun q => (hSmooth p q).continuousAt))
  have hJoint := rhf_stationary_branch_strict_comparison h V eri ε hERI hCanon hPos D hD0 hDC
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
  obtain ⟨p₀, hp, q₀, hq, hComparison⟩ := hJoint
  obtain ⟨W, hW, hWO, hW0⟩ := mem_nhds_iff.mp hq
  have hDW : ∀ᶠ t in 𝓝 (0 : ℝ), D t ∈ W := hDC.tendsto.eventually
    (by rw [hD0]; exact hWO.mem_nhds hW0)
  refine ⟨D, hD0, hSmooth, ?_, hResponse⟩
  filter_upwards [hp, hDW, hStationary] with t ht htW hSol
  refine ⟨hSol, ?_⟩
  filter_upwards [hWO.mem_nhds htW] with Q hQW
  exact fun hSym hIdem _ hNe => hComparison ht (hW hQW) hSol hSym hIdem hNe

end Coelestis.Response
