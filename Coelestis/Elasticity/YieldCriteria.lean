import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

/-!
# EA-40 · von Mises (J₂) and Tresca yield criteria (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/YieldCriteria.lean`, under the same
names. Catalogue id EA-40 (proposed). See the statement file for the theory, the setting and what
is not covered.

**Proof sketch.**
* *Frame invariance.* For `Qᵀ Q = 1` also `Q Qᵀ = 1`, so `tr(Q σ Qᵀ) = tr σ`, the deviator of
  `Q σ Qᵀ` is `Q s Qᵀ`, and `tr(Q s Qᵀ Q s Qᵀ) = tr(s s)`. For Tresca, `uᵀ(Q σ Qᵀ)u = (Qᵀu)ᵀ σ (Qᵀu)`
  and `u ↦ Qᵀ u` is a bijection of the unit sphere (inverse `u ↦ Q u`), so the two sets whose
  supremum is taken coincide.
* *Hydrostatic invariance.* `tr(σ + c 1) = tr σ + 3c`, so the deviator is unchanged; for unit `u`,
  `uᵀ(σ + c 1)u = uᵀσu + c`, and the constant cancels in a difference.
* *Diagonal stress.* `J₂(diag p)` is computed entrywise. For Tresca, `uᵀ diag(p) u = Σ pᵢ uᵢ²`, and
  for unit `u, v`, `Σ pᵢuᵢ² − Σ pⱼvⱼ² = Σᵢⱼ uᵢ² vⱼ² (pᵢ − pⱼ) ≤ T Σᵢⱼ uᵢ² vⱼ² = T`; the value
  `T = pᵢ − pⱼ` is attained at the basis vectors `u = eᵢ`, `v = eⱼ` (`IsGreatest.csSup_eq`).
* *Principal frame.* Mathlib's spectral theorem with the eigenvector unitary, whose `star` is the
  transpose over `ℝ`.
* *Bounds.* With `dᵢ` the three principal differences (`Σ dᵢ = 0`) and `V = Σ dᵢ²`:
  `V − (3/2) d₁² = ½ (d₂ − d₃)²` for each `i`, and `T² = dₖ²` for some `k`, giving `(3/2) T² ≤ V`.
  For the upper bound, order the principal stresses `a ≤ b ≤ c`: `2 (c − a)² − V = 2 (b − a)(c − b)`
  and `(c − a)² ≤ T²`, giving `V ≤ 2 T²`. Since `σ_vM = √(V / 2)`, this is
  `(√3/2) T ≤ σ_vM ≤ T`.
-/

namespace Coelestis.Elasticity

open Matrix

/-- Stress deviator `s = σ − (tr σ / 3) 1`. -/
noncomputable def stressDeviator (σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σ - (trace σ / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Second deviatoric invariant `J₂ = ½ tr(s s)`. -/
noncomputable def deviatoricJ2 (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  trace (stressDeviator σ * stressDeviator σ) / 2

/-- von Mises equivalent stress `σ_vM = √(3 J₂)`. -/
noncomputable def vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (3 * deviatoricJ2 σ)

/-- Normal stress `uᵀ σ u` on the plane with unit normal `u`. -/
noncomputable def normalStress (σ : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  u ⬝ᵥ (σ *ᵥ u)

/-- Tresca equivalent stress: the largest difference of normal stresses on two planes,
`sup {uᵀσu − vᵀσv | ‖u‖ = ‖v‖ = 1}`. For symmetric `σ` this is `σ_max − σ_min`
(`trescaStress_of_principal_frame`). -/
noncomputable def trescaStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ u v : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
    t = normalStress σ u - normalStress σ v}

/-- Tresca equivalent stress of the principal stresses `p₀, p₁, p₂`:
the largest principal stress difference `max(|p₀ − p₁|, |p₁ − p₂|, |p₂ − p₀|)`. -/
noncomputable def principalTresca (p : Fin 3 → ℝ) : ℝ :=
  max (max |p 0 - p 1| |p 1 - p 2|) |p 2 - p 0|

/-! ### Auxiliary lemmas -/

private theorem trace_conj_orthogonal (A Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    trace (Q * A * Qᵀ) = trace A := by
  rw [trace_mul_comm, ← mul_assoc, hOrth, one_mul]

private theorem stressDeviator_conj (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    stressDeviator (Q * σ * Qᵀ) = Q * stressDeviator σ * Qᵀ := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.1 hOrth
  simp only [stressDeviator]
  rw [trace_conj_orthogonal σ Q hOrth, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
    hQQt]

private theorem trace_conj_sq (s Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    trace (Q * s * Qᵀ * (Q * s * Qᵀ)) = trace (s * s) := by
  have h : Q * s * Qᵀ * (Q * s * Qᵀ) = Q * (s * s) * Qᵀ := by
    calc Q * s * Qᵀ * (Q * s * Qᵀ) = Q * s * (Qᵀ * Q) * s * Qᵀ := by simp only [mul_assoc]
      _ = Q * (s * s) * Qᵀ := by rw [hOrth, mul_one, mul_assoc Q s s]
  rw [h, trace_conj_orthogonal (s * s) Q hOrth]

private theorem stressDeviator_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    stressDeviator (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = stressDeviator σ := by
  have htr : trace (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = trace σ + 3 * c := by
    rw [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  simp only [stressDeviator]
  rw [htr, show (trace σ + 3 * c) / 3 = trace σ / 3 + c by ring, add_smul]
  abel

private theorem normalStress_conj (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    normalStress (Q * σ * Qᵀ) u = normalStress σ (Qᵀ *ᵥ u) := by
  simp only [normalStress]
  rw [← mulVec_mulVec u (Q * σ) Qᵀ, ← mulVec_mulVec (Qᵀ *ᵥ u) Q σ,
    dotProduct_mulVec u Q (σ *ᵥ (Qᵀ *ᵥ u)), ← mulVec_transpose Q u]

/-- An orthogonal map keeps unit vectors unit. -/
private theorem dotProduct_mulVec_self (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ)
    (hOrth : Aᵀ * A = 1) : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
  rw [dotProduct_mulVec (A *ᵥ u) A u, ← mulVec_transpose A (A *ᵥ u), mulVec_mulVec u Aᵀ A, hOrth,
    one_mulVec]

private theorem normalStress_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    normalStress (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) u = normalStress σ u + c := by
  simp only [normalStress]
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, hu, smul_eq_mul,
    mul_one]

private theorem normalStress_diagonal (p u : Fin 3 → ℝ) :
    normalStress (diagonal p) u = p 0 * u 0 ^ 2 + p 1 * u 1 ^ 2 + p 2 * u 2 ^ 2 := by
  simp only [normalStress, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  ring

private theorem unit_sum_sq (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [← hu]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

private theorem abs_sub_le_principalTresca (p : Fin 3 → ℝ) :
    |p 0 - p 1| ≤ principalTresca p ∧ |p 1 - p 2| ≤ principalTresca p ∧
      |p 2 - p 0| ≤ principalTresca p := by
  unfold principalTresca
  exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_max_right _ _⟩

private theorem principalTresca_nonneg (p : Fin 3 → ℝ) : 0 ≤ principalTresca p :=
  (abs_nonneg _).trans (abs_sub_le_principalTresca p).1

private theorem principalTresca_attained (p : Fin 3 → ℝ) :
    ∃ i j : Fin 3, principalTresca p = p i - p j := by
  have key : ∀ a b : Fin 3, ∃ i j : Fin 3, |p a - p b| = p i - p j := fun a b => by
    rcases le_total 0 (p a - p b) with h | h
    · exact ⟨a, b, abs_of_nonneg h⟩
    · exact ⟨b, a, by rw [abs_of_nonpos h]; ring⟩
  unfold principalTresca
  rcases max_choice (max |p 0 - p 1| |p 1 - p 2|) |p 2 - p 0| with h | h <;> rw [h]
  · rcases max_choice |p 0 - p 1| |p 1 - p 2| with h' | h' <;> rw [h']
    · exact key 0 1
    · exact key 1 2
  · exact key 2 0

/-! ### Invariance under a change of orthonormal frame -/

/-- `J₂` is unchanged by `σ ↦ Q σ Qᵀ` for orthogonal `Q`. -/
theorem deviatoricJ2_conj_orthogonal (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    deviatoricJ2 (Q * σ * Qᵀ) = deviatoricJ2 σ := by
  simp only [deviatoricJ2]
  rw [stressDeviator_conj σ Q hOrth, trace_conj_sq _ Q hOrth]

/-- The von Mises stress is unchanged by `σ ↦ Q σ Qᵀ` for orthogonal `Q`. -/
theorem vonMisesStress_conj_orthogonal (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    vonMisesStress (Q * σ * Qᵀ) = vonMisesStress σ := by
  simp only [vonMisesStress]
  rw [deviatoricJ2_conj_orthogonal σ Q hOrth]

/-- The Tresca stress is unchanged by `σ ↦ Q σ Qᵀ` for orthogonal `Q`. -/
theorem trescaStress_conj_orthogonal (σ Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    trescaStress (Q * σ * Qᵀ) = trescaStress σ := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.1 hOrth
  have hQt : Qᵀᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact hQQt
  have hback : ∀ w : Fin 3 → ℝ, Qᵀ *ᵥ (Q *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec w Qᵀ Q, hOrth, one_mulVec]
  unfold trescaStress
  congr 1
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨Qᵀ *ᵥ u, Qᵀ *ᵥ v, ?_, ?_, ?_⟩
    · rw [dotProduct_mulVec_self Qᵀ u hQt, hu]
    · rw [dotProduct_mulVec_self Qᵀ v hQt, hv]
    · rw [normalStress_conj, normalStress_conj]
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨Q *ᵥ u, Q *ᵥ v, ?_, ?_, ?_⟩
    · rw [dotProduct_mulVec_self Q u hOrth, hu]
    · rw [dotProduct_mulVec_self Q v hOrth, hv]
    · rw [normalStress_conj, normalStress_conj, hback u, hback v]

/-! ### Invariance under a superposed hydrostatic stress -/

/-- `J₂` is unchanged by `σ ↦ σ + c 1`. -/
theorem deviatoricJ2_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    deviatoricJ2 (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = deviatoricJ2 σ := by
  simp only [deviatoricJ2]
  rw [stressDeviator_add_hydrostatic σ c]

/-- The von Mises stress is unchanged by `σ ↦ σ + c 1`. -/
theorem vonMisesStress_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    vonMisesStress (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = vonMisesStress σ := by
  simp only [vonMisesStress]
  rw [deviatoricJ2_add_hydrostatic σ c]

/-- The Tresca stress is unchanged by `σ ↦ σ + c 1`. -/
theorem trescaStress_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    trescaStress (σ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = trescaStress σ := by
  unfold trescaStress
  congr 1
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨u, v, hu, hv, ?_⟩
    rw [normalStress_add_hydrostatic σ c u hu, normalStress_add_hydrostatic σ c v hv]
    ring
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨u, v, hu, hv, ?_⟩
    rw [normalStress_add_hydrostatic σ c u hu, normalStress_add_hydrostatic σ c v hv]
    ring

/-! ### Principal stresses -/

/-- Principal frame (Mathlib spectral theorem): a symmetric stress is `Q diag(p) Qᵀ` with
`Qᵀ Q = 1`; `p` are the principal stresses, the columns of `Q` the principal directions. -/
theorem exists_principal_frame (σ : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : σᵀ = σ) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ σ = Q * diagonal p * Qᵀ := by
  have hHerm : σ.IsHermitian := by
    show σᴴ = σ
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  refine ⟨(hHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ), hHerm.eigenvalues, ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · conv_lhs => rw [hHerm.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp]

/-- `J₂` of principal stresses: `J₂ = ((p₀ − p₁)² + (p₁ − p₂)² + (p₂ − p₀)²) / 6`. -/
theorem deviatoricJ2_diagonal (p : Fin 3 → ℝ) :
    deviatoricJ2 (diagonal p) = ((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 6 := by
  simp only [deviatoricJ2, stressDeviator, trace_diagonal, Fin.sum_univ_three, smul_one_eq_diagonal,
    diagonal_sub, diagonal_mul_diagonal]
  ring

/-- von Mises stress of principal stresses: `σ_vM = √(((p₀ − p₁)² + (p₁ − p₂)² + (p₂ − p₀)²) / 2)`. -/
theorem vonMisesStress_diagonal (p : Fin 3 → ℝ) :
    vonMisesStress (diagonal p) =
      Real.sqrt (((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 2) := by
  simp only [vonMisesStress]
  rw [deviatoricJ2_diagonal]
  congr 1
  ring

/-- The basis-free Tresca stress of a diagonal stress is the largest principal stress difference. -/
theorem trescaStress_diagonal (p : Fin 3 → ℝ) :
    trescaStress (diagonal p) = principalTresca p := by
  obtain ⟨i, j, hij⟩ := principalTresca_attained p
  obtain ⟨h01, h12, h20⟩ := abs_sub_le_principalTresca p
  obtain ⟨h01a, h01b⟩ := abs_le.1 h01
  obtain ⟨h12a, h12b⟩ := abs_le.1 h12
  obtain ⟨h20a, h20b⟩ := abs_le.1 h20
  have hT0 := principalTresca_nonneg p
  unfold trescaStress
  apply IsGreatest.csSup_eq
  constructor
  · rw [Set.mem_setOf_eq]
    refine ⟨Pi.single i 1, Pi.single j 1, by simp, by simp, ?_⟩
    rw [hij]
    simp [normalStress, diagonal_mulVec_single]
  · rintro t ⟨u, v, hu, hv, rfl⟩
    rw [normalStress_diagonal, normalStress_diagonal]
    have hu' := unit_sum_sq u hu
    have hv' := unit_sum_sq v hv
    set T := principalTresca p with hT
    have e1 : T * ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) = T := by
      rw [hu', hv']; ring
    have e2 : (p 0 * u 0 ^ 2 + p 1 * u 1 ^ 2 + p 2 * u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
        p 0 * u 0 ^ 2 + p 1 * u 1 ^ 2 + p 2 * u 2 ^ 2 := by
      rw [hv']; ring
    have e3 : (p 0 * v 0 ^ 2 + p 1 * v 1 ^ 2 + p 2 * v 2 ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) =
        p 0 * v 0 ^ 2 + p 1 * v 1 ^ 2 + p 2 * v 2 ^ 2 := by
      rw [hu']; ring
    have w : ∀ a b : Fin 3, 0 ≤ u a ^ 2 * v b ^ 2 := fun a b =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [mul_nonneg (w 0 0) hT0, mul_nonneg (w 1 1) hT0, mul_nonneg (w 2 2) hT0,
      mul_nonneg (w 0 1) (by linarith : (0 : ℝ) ≤ T - (p 0 - p 1)),
      mul_nonneg (w 1 0) (by linarith : (0 : ℝ) ≤ T - (p 1 - p 0)),
      mul_nonneg (w 1 2) (by linarith : (0 : ℝ) ≤ T - (p 1 - p 2)),
      mul_nonneg (w 2 1) (by linarith : (0 : ℝ) ≤ T - (p 2 - p 1)),
      mul_nonneg (w 2 0) (by linarith : (0 : ℝ) ≤ T - (p 2 - p 0)),
      mul_nonneg (w 0 2) (by linarith : (0 : ℝ) ≤ T - (p 0 - p 2))]

/-- von Mises stress in terms of the principal stresses of `σ = Q diag(p) Qᵀ`. -/
theorem vonMisesStress_of_principal_frame (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ)
    (hOrth : Qᵀ * Q = 1) :
    vonMisesStress (Q * diagonal p * Qᵀ) =
      Real.sqrt (((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 2) := by
  rw [vonMisesStress_conj_orthogonal _ Q hOrth, vonMisesStress_diagonal]

/-- Tresca stress in terms of the principal stresses of `σ = Q diag(p) Qᵀ`. -/
theorem trescaStress_of_principal_frame (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ)
    (hOrth : Qᵀ * Q = 1) :
    trescaStress (Q * diagonal p * Qᵀ) = principalTresca p := by
  rw [trescaStress_conj_orthogonal _ Q hOrth, trescaStress_diagonal]

/-! ### Uniaxial stress -/

private theorem uniaxial_vec0 (s : ℝ) : (![s, 0, 0] : Fin 3 → ℝ) 0 = s := rfl
private theorem uniaxial_vec1 (s : ℝ) : (![s, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
private theorem uniaxial_vec2 (s : ℝ) : (![s, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl

/-- Uniaxial stress `s` along the first axis of an orthonormal frame: `σ_vM = |s|`. -/
theorem vonMisesStress_uniaxial (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    vonMisesStress (Q * diagonal ![s, 0, 0] * Qᵀ) = |s| := by
  rw [vonMisesStress_of_principal_frame Q _ hOrth, uniaxial_vec0, uniaxial_vec1, uniaxial_vec2,
    show ((s - 0) ^ 2 + (0 - 0) ^ 2 + (0 - s) ^ 2) / 2 = s ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- Uniaxial stress `s` along the first axis of an orthonormal frame: `σ_T = |s|`. -/
theorem trescaStress_uniaxial (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hOrth : Qᵀ * Q = 1) :
    trescaStress (Q * diagonal ![s, 0, 0] * Qᵀ) = |s| := by
  rw [trescaStress_of_principal_frame Q _ hOrth]
  unfold principalTresca
  rw [uniaxial_vec0, uniaxial_vec1, uniaxial_vec2]
  simp only [sub_zero, sub_self, zero_sub, abs_zero, abs_neg]
  rw [max_eq_left (abs_nonneg s), max_self]

/-! ### Bounds between the two criteria -/

/-- Real-number core of the bounds: with `T = max(|x − y|, |y − z|, |z − x|)`,
`(3/2) T² ≤ (x − y)² + (y − z)² + (z − x)² ≤ 2 T²`. -/
theorem principal_gap_bounds (x y z : ℝ) :
    3 / 2 * (max (max |x - y| |y - z|) |z - x|) ^ 2 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ∧
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ≤ 2 * (max (max |x - y| |y - z|) |z - x|) ^ 2 := by
  have hA : |x - y| ≤ max (max |x - y| |y - z|) |z - x| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hB : |y - z| ≤ max (max |x - y| |y - z|) |z - x| :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hC : |z - x| ≤ max (max |x - y| |y - z|) |z - x| := le_max_right _ _
  have hSq : (max (max |x - y| |y - z|) |z - x|) ^ 2 = (x - y) ^ 2 ∨
      (max (max |x - y| |y - z|) |z - x|) ^ 2 = (y - z) ^ 2 ∨
      (max (max |x - y| |y - z|) |z - x|) ^ 2 = (z - x) ^ 2 := by
    rcases max_choice (max |x - y| |y - z|) |z - x| with h | h <;> rw [h]
    · rcases max_choice |x - y| |y - z| with h' | h' <;> rw [h', sq_abs] <;> simp
    · rw [sq_abs]; simp
  generalize max (max |x - y| |y - z|) |z - x| = T at hA hB hC hSq ⊢
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  obtain ⟨hB1, hB2⟩ := abs_le.1 hB
  obtain ⟨hC1, hC2⟩ := abs_le.1 hC
  constructor
  · rcases hSq with h | h | h
    · rw [h]; nlinarith [sq_nonneg (x + y - 2 * z)]
    · rw [h]; nlinarith [sq_nonneg (y + z - 2 * x)]
    · rw [h]; nlinarith [sq_nonneg (z + x - 2 * y)]
  · rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
      rcases le_total z x with h3 | h3 <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
        mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hA2),
        mul_nonneg (sub_nonneg.2 hB1) (sub_nonneg.2 hB2),
        mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hC2)]

private theorem principalTresca_bounds (p : Fin 3 → ℝ) :
    3 / 2 * principalTresca p ^ 2 ≤ (p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2 ∧
      (p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2 ≤ 2 * principalTresca p ^ 2 := by
  unfold principalTresca
  exact principal_gap_bounds (p 0) (p 1) (p 2)

/-- **Upper bound.** For symmetric stress, `σ_vM ≤ σ_T` (equality in uniaxial stress). -/
theorem vonMisesStress_le_trescaStress (σ : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : σᵀ = σ) :
    vonMisesStress σ ≤ trescaStress σ := by
  obtain ⟨Q, p, hOrth, rfl⟩ := exists_principal_frame σ hSymm
  rw [vonMisesStress_of_principal_frame Q p hOrth, trescaStress_of_principal_frame Q p hOrth]
  obtain ⟨-, hup⟩ := principalTresca_bounds p
  calc Real.sqrt (((p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2) / 2)
      ≤ Real.sqrt (principalTresca p ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = principalTresca p := Real.sqrt_sq (principalTresca_nonneg p)

/-- **Lower bound.** For symmetric stress, `(√3 / 2) σ_T ≤ σ_vM` (equality in pure shear). -/
theorem sqrt_three_div_two_mul_trescaStress_le_vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : σᵀ = σ) :
    Real.sqrt 3 / 2 * trescaStress σ ≤ vonMisesStress σ := by
  obtain ⟨Q, p, hOrth, rfl⟩ := exists_principal_frame σ hSymm
  rw [vonMisesStress_of_principal_frame Q p hOrth, trescaStress_of_principal_frame Q p hOrth]
  obtain ⟨hlow, -⟩ := principalTresca_bounds p
  have hT0 := principalTresca_nonneg p
  have hsq : (Real.sqrt 3 / 2 * principalTresca p) ^ 2 = 3 / 4 * principalTresca p ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [Real.le_sqrt (mul_nonneg (by positivity) hT0) (by positivity), hsq]
  linarith

end Coelestis.Elasticity
