import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# VR-02 · Eckart conditions (proof)

Proofs of the statements in `CoelestisStatements/VibrationRotation/EckartConditions.lean`, under
the same names. Catalogue id VR-02. See the statement file for the setting and for what is not
covered.

**Proof sketch.**
* *Translational condition.* `Σ m_α (r_α − R_cm) = Σ m_α r_α − (Σ m_α) R_cm = 0`.
* *Rotational condition ⇔ symmetry.* With `b_α = Cᵀ(r_α − R_cm)`, `Cᵀ A = Σ m_α b_α a_αᵀ`, and the
  three components of `Σ m_α a_α × b_α` are exactly the three antisymmetric combinations
  `(CᵀA)_{ji} − (CᵀA)_{ij}`.
* *Kabsch identity.* For orthogonal `C`, `|Cᵀd|² = |d|²` and `Σ m_α (Cᵀd_α)·a_α = tr(CᵀA)`, so
  `Σ m_α |Cᵀd_α − a_α|² = Σ m_α |d_α|² + Σ m_α |a_α|² − 2 tr(CᵀA)`: minimising the deviation is
  maximising `tr(CᵀA)`.
* *Existence.* `SO(3)` is closed and bounded (entries in `[-1, 1]`), hence compact, so the
  continuous `C ↦ tr(CᵀA)` has a maximiser. At a maximiser `C`, compose with the plane rotations
  `G(t)` with `cos = (1-t²)/(1+t²)`, `sin = 2t/(1+t²)`: `tr(G(t)ᵀ M) ≤ tr M` for `M = CᵀA` and every
  `t` forces `M_{ij} = M_{ji}` (first-order condition without derivatives).
* *Uniqueness.* If `P = C₀ᵀA` is positive definite and `H = CᵀC₀` is orthogonal, then
  `2 (tr P − tr(HP)) = tr((1−H) P (1−H)ᵀ) = Σ_i x_iᵀ P x_i` (rows `x_i` of `1 − H`), which is `> 0`
  unless `H = 1`, i.e. `C = C₀`.
* *Positivity at the maximiser when `det A > 0`.* Comparing with the half-turns `2uuᵀ − 1` gives
  `uᵀMu ≤ tr M` for unit `u`; on eigenvectors this says `λ_i ≤ λ_1 + λ_2 + λ_3`, so pairwise sums of
  eigenvalues are `≥ 0`. With `λ_1 λ_2 λ_3 = det A > 0` all eigenvalues are positive.
-/

namespace Coelestis.VibrationRotation

open Matrix

variable {N : ℕ}

/-- The rotation group `SO(3)` as a set of real `3 × 3` matrices. -/
abbrev SO3 : Set (Matrix (Fin 3) (Fin 3) ℝ) := (specialOrthogonalGroup (Fin 3) ℝ : Set _)

/-- Centre of mass `R_cm = (Σ_α m_α)⁻¹ Σ_α m_α r_α` of `N` atoms. -/
noncomputable def centreOfMass (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (∑ α, m α)⁻¹ • ∑ α, m α • r α

/-- Left-hand side of the rotational Eckart condition, `Σ_α m_α a_α × (Cᵀ (r_α − R_cm))`. -/
noncomputable def eckartRotationalSum (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ∑ α, m α • (a α ⨯₃ (Cᵀ *ᵥ (r α - centreOfMass m r)))

/-- The rotational Eckart condition for the body frame given by the rotation `C`. -/
def RotationalEckart (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  eckartRotationalSum m a r C = 0

/-- The Eckart matrix `A = Σ_α m_α (r_α − R_cm) a_αᵀ`. -/
noncomputable def eckartMatrix (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • vecMulVec (r α - centreOfMass m r) (a α)

/-- Mass-weighted squared deviation `Σ_α m_α |Cᵀ (r_α − R_cm) − a_α|²` of the rotated
instantaneous geometry from the reference geometry. -/
noncomputable def eckartDeviation (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ α, m α * ((Cᵀ *ᵥ (r α - centreOfMass m r) - a α) ⬝ᵥ (Cᵀ *ᵥ (r α - centreOfMass m r) - a α))

/-! ### Translational condition -/

/-- **Translational Eckart condition.** With the origin at the centre of mass,
`Σ_α m_α (r_α − R_cm) = 0`. -/
theorem sum_mass_smul_sub_centreOfMass (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (hM : ∑ α, m α ≠ 0) : ∑ α, m α • (r α - centreOfMass m r) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, centreOfMass, smul_smul, ← Finset.sum_mul,
    mul_inv_cancel₀ hM, one_smul, sub_self]

/-! ### Rotational condition as a symmetry condition -/

private lemma sum_cross_eq (m : Fin N → ℝ) (a b : Fin N → Fin 3 → ℝ) :
    ∑ α, m α • (a α ⨯₃ b α) =
      ![(∑ α, m α • vecMulVec (b α) (a α)) 2 1 - (∑ α, m α • vecMulVec (b α) (a α)) 1 2,
        (∑ α, m α • vecMulVec (b α) (a α)) 0 2 - (∑ α, m α • vecMulVec (b α) (a α)) 2 0,
        (∑ α, m α • vecMulVec (b α) (a α)) 1 0 - (∑ α, m α • vecMulVec (b α) (a α)) 0 1] := by
  funext k
  fin_cases k <;>
    simp [cross_apply, Finset.sum_apply, Matrix.sum_apply, vecMulVec_apply,
      ← Finset.sum_sub_distrib, mul_sub] <;>
    refine Finset.sum_congr rfl fun α _ => by ring

private lemma sum_cross_eq_zero_iff (m : Fin N → ℝ) (a b : Fin N → Fin 3 → ℝ) :
    ∑ α, m α • (a α ⨯₃ b α) = 0 ↔ (∑ α, m α • vecMulVec (b α) (a α)).IsSymm := by
  rw [sum_cross_eq]
  set M := ∑ α, m α • vecMulVec (b α) (a α)
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    refine Matrix.IsSymm.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro h
    have hs : ∀ i j, M j i = M i j := fun i j => h.apply i j
    funext k
    fin_cases k <;> simp [hs]

/-- **Rotational Eckart condition as a symmetry condition.** For any `3 × 3` matrix `C`,
`Σ_α m_α a_α × (Cᵀ (r_α − R_cm)) = 0` iff `Cᵀ A` is symmetric. -/
theorem rotationalEckart_iff_isSymm (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) :
    RotationalEckart m a r C ↔ (Cᵀ * eckartMatrix m a r).IsSymm := by
  have hA : Cᵀ * eckartMatrix m a r =
      ∑ α, m α • vecMulVec (Cᵀ *ᵥ (r α - centreOfMass m r)) (a α) := by
    simp [eckartMatrix, Matrix.mul_sum, mul_vecMulVec]
  rw [RotationalEckart, eckartRotationalSum, hA, sum_cross_eq_zero_iff]

/-! ### Existence via a maximiser of `tr(Cᵀ A)` on compact `SO(3)` -/

private lemma mem_SO3 {C : Matrix (Fin 3) (Fin 3) ℝ} : C ∈ SO3 ↔ C * Cᵀ = 1 ∧ C.det = 1 := by
  simp [SO3, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]

private lemma isCompact_SO3 : IsCompact SO3 := by
  have hcl : IsClosed SO3 := by
    have : SO3 = {C | C * Cᵀ = 1} ∩ {C | C.det = 1} := by
      ext C; simp only [mem_SO3, Set.mem_inter_iff]; rfl
    rw [this]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
      continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix (m := Fin 3) (n := Fin 3)).of_isClosed_subset
    hcl ?_
  intro C hC i j
  show C i j ∈ Set.Icc (-1) 1
  rw [Set.mem_Icc]
  have h : (C * Cᵀ) i i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i i := by rw [(mem_SO3.1 hC).1]
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, one_apply_eq] at h
  fin_cases j <;> simp <;> constructor <;>
    nlinarith [sq_nonneg (C i 0), sq_nonneg (C i 1), sq_nonneg (C i 2)]

private lemma exists_isMaxOn_trace (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ C ∈ SO3, IsMaxOn (fun C : Matrix (Fin 3) (Fin 3) ℝ => (Cᵀ * A).trace) SO3 C :=
  isCompact_SO3.exists_isMaxOn ⟨1, by simp⟩
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_trace.continuousOn

private lemma mem_SO3_of {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G * Gᵀ = 1) (hdet : G.det = 1) : G ∈ SO3 :=
  mem_SO3.2 ⟨hG, hdet⟩

/-- Rational parametrisation of plane rotations: `c = (1-t²)/(1+t²)`, `s = 2t/(1+t²)`. -/
private lemma cs_sq (t : ℝ) : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have hp : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma eq_zero_of_forall_le (α β : ℝ)
    (h : ∀ t : ℝ, (1 - t ^ 2) / (1 + t ^ 2) * α + 2 * t / (1 + t ^ 2) * β ≤ α) : β = 0 := by
  have h' : ∀ t : ℝ, t * β ≤ t ^ 2 * α := by
    intro t
    have hp : 0 < 1 + t ^ 2 := by positivity
    have := h t
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hp] at this
    nlinarith
  set K := |α| + 1 with hKdef
  have hK : 0 < K := by positivity
  have hu := h' (β / K)
  have e : β / K * K = β := div_mul_cancel₀ _ hK.ne'
  set u := β / K
  have hu0 : u = 0 := by
    have hα : α ≤ |α| := le_abs_self α
    rw [← e] at hu
    nlinarith [sq_nonneg u]
  rw [← e, hu0, zero_mul]

private lemma trace_le_of_isMaxOn {A C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3)
    (hmax : IsMaxOn (fun C : Matrix (Fin 3) (Fin 3) ℝ => (Cᵀ * A).trace) SO3 C)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G ∈ SO3) : (Gᵀ * (Cᵀ * A)).trace ≤ (Cᵀ * A).trace := by
  have hCG : C * G ∈ SO3 := (specialOrthogonalGroup (Fin 3) ℝ).mul_mem hC hG
  have := isMaxOn_iff.1 hmax _ hCG
  simpa [transpose_mul, Matrix.mul_assoc] using this

private lemma isSymm_of_forall_trace_le {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hle : ∀ G ∈ SO3, (Gᵀ * M).trace ≤ M.trace) : M.IsSymm := by
  have key : ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
      c * (M 0 0 + M 1 1) + s * (M 1 0 - M 0 1) ≤ M 0 0 + M 1 1 ∧
      c * (M 0 0 + M 2 2) + s * (M 2 0 - M 0 2) ≤ M 0 0 + M 2 2 ∧
      c * (M 1 1 + M 2 2) + s * (M 2 1 - M 1 2) ≤ M 1 1 + M 2 2 := by
    intro c s hcs
    have h1 := hle (!![c, -s, 0; s, c, 0; 0, 0, 1]) (mem_SO3_of (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] <;> simp <;>
        first | ring1 | linear_combination hcs) (by simp [det_fin_three]; linear_combination hcs))
    have h2 := hle (!![c, 0, -s; 0, 1, 0; s, 0, c]) (mem_SO3_of (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] <;> simp <;>
        first | ring1 | linear_combination hcs) (by simp [det_fin_three]; linear_combination hcs))
    have h3 := hle (!![1, 0, 0; 0, c, -s; 0, s, c]) (mem_SO3_of (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] <;> simp <;>
        first | ring1 | linear_combination hcs) (by simp [det_fin_three]; linear_combination hcs))
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] at h1 h2 h3
    simp at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  have e01 : M 1 0 = M 0 1 := by
    have := eq_zero_of_forall_le (M 0 0 + M 1 1) (M 1 0 - M 0 1) fun t => (key _ _ (cs_sq t)).1
    linarith
  have e02 : M 2 0 = M 0 2 := by
    have := eq_zero_of_forall_le (M 0 0 + M 2 2) (M 2 0 - M 0 2) fun t => (key _ _ (cs_sq t)).2.1
    linarith
  have e12 : M 2 1 = M 1 2 := by
    have := eq_zero_of_forall_le (M 1 1 + M 2 2) (M 2 1 - M 1 2) fun t => (key _ _ (cs_sq t)).2.2
    linarith
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [e01, e02, e12]

private lemma isSymm_of_isMaxOn {A C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3)
    (hmax : IsMaxOn (fun C : Matrix (Fin 3) (Fin 3) ℝ => (Cᵀ * A).trace) SO3 C) :
    (Cᵀ * A).IsSymm :=
  isSymm_of_forall_trace_le fun _ hG => trace_le_of_isMaxOn hC hmax hG

/-! ### The Kabsch characterisation -/

/-- **Kabsch identity.** For orthogonal `C`,
`Σ m |Cᵀd − a|² = Σ m |d|² + Σ m |a|² − 2 tr(Cᵀ A)` with `d_α = r_α − R_cm`. -/
theorem eckartDeviation_eq (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ orthogonalGroup (Fin 3) ℝ) :
    eckartDeviation m a r C =
      ∑ α, m α * ((r α - centreOfMass m r) ⬝ᵥ (r α - centreOfMass m r)) +
        ∑ α, m α * (a α ⬝ᵥ a α) - 2 * (Cᵀ * eckartMatrix m a r).trace := by
  have hCC : C * Cᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).1 hC
  have hnorm : ∀ d : Fin 3 → ℝ, (Cᵀ *ᵥ d) ⬝ᵥ (Cᵀ *ᵥ d) = d ⬝ᵥ d := by
    intro d
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hCC,
      one_mulVec]
  have htr : (Cᵀ * eckartMatrix m a r).trace =
      ∑ α, m α * ((Cᵀ *ᵥ (r α - centreOfMass m r)) ⬝ᵥ a α) := by
    simp [eckartMatrix, Matrix.mul_sum, mul_vecMulVec, trace_sum]
  rw [htr, eckartDeviation, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← hnorm (r α - centreOfMass m r)]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (a α)]
  ring

/-- **Kabsch characterisation.** A rotation minimises the mass-weighted deviation over `SO(3)`
iff it maximises `tr(Cᵀ A)` over `SO(3)`. -/
theorem isMinOn_eckartDeviation_iff (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3) :
    IsMinOn (eckartDeviation m a r) SO3 C ↔
      IsMaxOn (fun C : Matrix (Fin 3) (Fin 3) ℝ => (Cᵀ * eckartMatrix m a r).trace) SO3 C := by
  have hO : ∀ {D : Matrix (Fin 3) (Fin 3) ℝ}, D ∈ SO3 → D ∈ orthogonalGroup (Fin 3) ℝ :=
    fun hD => (mem_specialOrthogonalGroup_iff.1 hD).1
  rw [isMinOn_iff, isMaxOn_iff]
  constructor
  · intro h D hD
    have := h D hD
    rw [eckartDeviation_eq m a r (hO hC), eckartDeviation_eq m a r (hO hD)] at this
    linarith
  · intro h D hD
    have := h D hD
    rw [eckartDeviation_eq m a r (hO hC), eckartDeviation_eq m a r (hO hD)]
    linarith

/-- **Existence of a best-fit rotation.** The deviation has a minimiser on `SO(3)`. -/
theorem exists_isMinOn_eckartDeviation (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ) :
    ∃ C ∈ SO3, IsMinOn (eckartDeviation m a r) SO3 C := by
  obtain ⟨C, hC, hmax⟩ := exists_isMaxOn_trace (eckartMatrix m a r)
  exact ⟨C, hC, (isMinOn_eckartDeviation_iff m a r hC).2 hmax⟩

/-- **The best-fit frame is an Eckart frame.** A minimiser of the deviation over `SO(3)`
satisfies the rotational Eckart condition. -/
theorem rotationalEckart_of_isMinOn (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3)
    (hmin : IsMinOn (eckartDeviation m a r) SO3 C) : RotationalEckart m a r C :=
  (rotationalEckart_iff_isSymm m a r C).2
    (isSymm_of_isMaxOn hC ((isMinOn_eckartDeviation_iff m a r hC).1 hmin))

/-- **Existence of an Eckart frame.** For every configuration some rotation satisfies the
rotational Eckart condition. -/
theorem exists_rotationalEckart (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ) :
    ∃ C ∈ SO3, RotationalEckart m a r C := by
  obtain ⟨C, hC, hmin⟩ := exists_isMinOn_eckartDeviation m a r
  exact ⟨C, hC, rotationalEckart_of_isMinOn m a r hC hmin⟩

/-! ### Uniqueness of the positive-definite (polar) Eckart frame -/

private lemma transpose_eq_of_posDef {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef) : Pᵀ = P := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.1

private lemma trace_lt_of_posDef' {P H : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef) (hH : Hᵀ * H = 1)
    (hne : H ≠ 1) : (H * P).trace < P.trace := by
  set X := 1 - H with hX
  have hPt := transpose_eq_of_posDef hP
  have h2 : 2 * (P.trace - (H * P).trace) = (X * P * Xᵀ).trace := by
    have e1 : (H * P * Hᵀ).trace = P.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hH, Matrix.one_mul]
    have e2 : (P * Hᵀ).trace = (H * P).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose, hPt]
    simp only [hX, transpose_sub, transpose_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      trace_sub, e1, e2]
    ring
  have hdiag : (X * P * Xᵀ).trace = ∑ i, X i ⬝ᵥ (P *ᵥ X i) := by
    simp only [trace, diag, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have hnn : ∀ i, 0 ≤ X i ⬝ᵥ (P *ᵥ X i) := fun i => by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (X i)
  have hX0 : X ≠ 0 := by
    intro h0; apply hne
    have : 1 - H = 0 := h0
    exact (sub_eq_zero.1 this).symm
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hX0 (funext hall)
  have hpos : 0 < X i ⬝ᵥ (P *ᵥ X i) := by simpa using hP.dotProduct_mulVec_pos hi
  have hsum : 0 < ∑ j, X j ⬝ᵥ (P *ᵥ X j) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  linarith

private lemma trace_lt_of_posDef_gen {A C₀ C : Matrix (Fin 3) (Fin 3) ℝ} (hC₀ : C₀ ∈ SO3)
    (hP : (C₀ᵀ * A).PosDef) (hC : C ∈ SO3) (hne : C ≠ C₀) :
    (Cᵀ * A).trace < (C₀ᵀ * A).trace := by
  have hC₀' : C₀ * C₀ᵀ = 1 := (mem_SO3.1 hC₀).1
  have hC₀'' : C₀ᵀ * C₀ = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1
    (mem_specialOrthogonalGroup_iff.1 hC₀).1
  have hC' : C * Cᵀ = 1 := (mem_SO3.1 hC).1
  have hA : Cᵀ * A = (Cᵀ * C₀) * (C₀ᵀ * A) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C₀, hC₀', Matrix.one_mul]
  have hH : (Cᵀ * C₀)ᵀ * (Cᵀ * C₀) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc C, hC',
      Matrix.one_mul, hC₀'']
  have hne' : Cᵀ * C₀ ≠ 1 := by
    intro h; apply hne
    rw [← Matrix.one_mul C₀, ← hC', Matrix.mul_assoc, h, Matrix.mul_one]
  rw [hA]
  exact trace_lt_of_posDef' hP hH hne'

/-- The half-turn `2 u uᵀ − 1` (rotation by `π` about the unit vector `u`) lies in `SO(3)`. -/
private lemma halfTurn_mem {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    (2 : ℝ) • vecMulVec u u - 1 ∈ SO3 := by
  have hVV : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec, hu, one_smul]
  refine mem_SO3_of ?_ ?_
  · rw [transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      smul_mul_smul_comm, hVV]
    module
  · simp only [dotProduct, Fin.sum_univ_three] at hu
    simp [det_fin_three, vecMulVec_apply]
    linear_combination 2 * hu

private lemma quad_le_trace {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hle : ∀ G ∈ SO3, (Gᵀ * M).trace ≤ M.trace) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ (M *ᵥ u) ≤ M.trace := by
  have h := hle _ (halfTurn_mem hu)
  rw [transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one, sub_mul, smul_mul,
    Matrix.one_mul, trace_sub, trace_smul, vecMulVec_mul, trace_vecMulVec, smul_eq_mul] at h
  rw [dotProduct_mulVec, dotProduct_comm]
  linarith

private lemma posDef_of_isMaxOn {A C : Matrix (Fin 3) (Fin 3) ℝ} (hdet : 0 < A.det) (hC : C ∈ SO3)
    (hmax : IsMaxOn (fun C : Matrix (Fin 3) (Fin 3) ℝ => (Cᵀ * A).trace) SO3 C) :
    (Cᵀ * A).PosDef := by
  have hle : ∀ G ∈ SO3, (Gᵀ * (Cᵀ * A)).trace ≤ (Cᵀ * A).trace :=
    fun _ hG => trace_le_of_isMaxOn hC hmax hG
  have hsym := isSymm_of_isMaxOn hC hmax
  set M := Cᵀ * A with hM
  have hH : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym
  have hdetM : M.det = A.det := by
    rw [hM, det_mul, det_transpose, (mem_SO3.1 hC).2, one_mul]
  have hprod : M.det = ∏ i, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  have htr : M.trace = ∑ i, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  have hev : ∀ i, hH.eigenvalues i ≤ M.trace := by
    intro i
    have hv : (⇑(hH.eigenvectorBasis i) : Fin 3 → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
      have h1 := real_inner_self_eq_norm_sq (hH.eigenvectorBasis i)
      rw [hH.eigenvectorBasis.orthonormal.1 i, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    rw [hH.eigenvalues_eq i]
    simpa using quad_le_trace hle hv
  rw [hH.posDef_iff_eigenvalues_pos]
  rw [Fin.sum_univ_three] at htr
  rw [Fin.prod_univ_three] at hprod
  have h0 := hev 0
  have h1 := hev 1
  have h2 := hev 2
  have hp : 0 < hH.eigenvalues 0 * hH.eigenvalues 1 * hH.eigenvalues 2 := by
    rw [← hprod, hdetM]; exact hdet
  set x := hH.eigenvalues 0
  set y := hH.eigenvalues 1
  set z := hH.eigenvalues 2
  intro i
  fin_cases i
  · show 0 < x
    by_contra hx; push Not at hx
    have hy0 : 0 ≤ y := by linarith
    have hz0 : 0 ≤ z := by linarith
    nlinarith [mul_nonneg hy0 hz0]
  · show 0 < y
    by_contra hy; push Not at hy
    have hx0 : 0 ≤ x := by linarith
    have hz0 : 0 ≤ z := by linarith
    nlinarith [mul_nonneg hx0 hz0]
  · show 0 < z
    by_contra hz; push Not at hz
    have hx0 : 0 ≤ x := by linarith
    have hy0 : 0 ≤ y := by linarith
    nlinarith [mul_nonneg hx0 hy0]

/-- **Strict optimality of the positive-definite frame.** If `C₀ᵀ A` is positive definite, every
other rotation gives a strictly smaller `tr(Cᵀ A)`. -/
theorem trace_lt_of_posDef (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC₀ : C₀ ∈ SO3) (hP : (C₀ᵀ * eckartMatrix m a r).PosDef)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3) (hne : C ≠ C₀) :
    (Cᵀ * eckartMatrix m a r).trace < (C₀ᵀ * eckartMatrix m a r).trace :=
  trace_lt_of_posDef_gen hC₀ hP hC hne

/-- **Strict Kabsch optimality.** If `C₀ᵀ A` is positive definite, every other rotation gives a
strictly larger mass-weighted deviation. -/
theorem eckartDeviation_lt_of_posDef (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC₀ : C₀ ∈ SO3) (hP : (C₀ᵀ * eckartMatrix m a r).PosDef)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3) (hne : C ≠ C₀) :
    eckartDeviation m a r C₀ < eckartDeviation m a r C := by
  have h := trace_lt_of_posDef m a r hC₀ hP hC hne
  rw [eckartDeviation_eq m a r (mem_specialOrthogonalGroup_iff.1 hC₀).1,
    eckartDeviation_eq m a r (mem_specialOrthogonalGroup_iff.1 hC).1]
  linarith

/-- **Positivity at the best fit.** If `det A > 0`, a minimiser `C` of the deviation has `Cᵀ A`
positive definite. -/
theorem posDef_of_isMinOn (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (hdet : 0 < (eckartMatrix m a r).det) {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3)
    (hmin : IsMinOn (eckartDeviation m a r) SO3 C) : (Cᵀ * eckartMatrix m a r).PosDef :=
  posDef_of_isMaxOn hdet hC ((isMinOn_eckartDeviation_iff m a r hC).1 hmin)

/-- **Uniqueness of the best-fit Eckart frame.** If `det A > 0`, the deviation has exactly one
minimiser on `SO(3)`. -/
theorem existsUnique_isMinOn_eckartDeviation (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (hdet : 0 < (eckartMatrix m a r).det) :
    ∃! C, C ∈ SO3 ∧ IsMinOn (eckartDeviation m a r) SO3 C := by
  obtain ⟨C, hC, hmin⟩ := exists_isMinOn_eckartDeviation m a r
  refine ⟨C, ⟨hC, hmin⟩, fun D ⟨hD, hminD⟩ => ?_⟩
  by_contra hne
  have hP := posDef_of_isMinOn m a r hdet hC hmin
  have hlt := eckartDeviation_lt_of_posDef m a r hC hP hD hne
  have := isMinOn_iff.1 hminD C hC
  linarith

/-- **Uniqueness of the polar rotation.** If `det A > 0`, exactly one rotation `C` makes `Cᵀ A`
positive definite. -/
theorem existsUnique_posDef (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (hdet : 0 < (eckartMatrix m a r).det) :
    ∃! C, C ∈ SO3 ∧ (Cᵀ * eckartMatrix m a r).PosDef := by
  obtain ⟨C, hC, hmin⟩ := exists_isMinOn_eckartDeviation m a r
  refine ⟨C, ⟨hC, posDef_of_isMinOn m a r hdet hC hmin⟩, fun D ⟨hD, hPD⟩ => ?_⟩
  by_contra hne
  have hlt := eckartDeviation_lt_of_posDef m a r hD hPD hC (Ne.symm hne)
  have := isMinOn_iff.1 hmin D hD
  linarith

end Coelestis.VibrationRotation
