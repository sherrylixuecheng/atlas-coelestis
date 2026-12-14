import Coelestis.QuantumDynamics.MCTDH

/-!
# Tests for QD-07 · The MCTDH equations of motion (two modes)

1. **The hypotheses can hold together** (the statements are not vacuous).
   * QD-07.5/07.6: for every Hamiltonian and configuration, velocities solving the MCTDH equations
     exist (`exists_mctdhEq`); with `A = [[1]]` and one SPF `e₀` per mode on the `2 × 2` grid the SPFs
     are orthonormal and the density matrices are `[[1]]`, so QD-07.5 applies to every `H`.
   * QD-07.7: a genuine moving solution: `H = 1`, constant SPFs `e₀`, `A(t) = [[e^{−i t}]]` on
     `[0, 1]` satisfies all hypotheses (derivatives, orthonormality, invertible density matrices,
     MCTDH equations), and QD-07.7 gives constant norm and energy.
2. **Known answers.**
   * The Hartree product of primitive basis vectors is the product-grid basis vector:
     `e₀ ⊗ e₁ = e_{(0,1)}`.
   * For `H = 1` the mean fields are `⟨1⟩⁽¹⁾_{jk} = ρ⁽¹⁾_{jk} · 1` and `⟨1⟩⁽²⁾_{lm} = ρ⁽²⁾_{lm} · 1`
     (QD-07.2), so the SPF forces lie in the span of the SPFs and the SPFs do not move.
   * With `A = [[a]]`, `|a| = 1`, one SPF per mode, the density matrices are `[[1]]`.
-/

namespace Coelestis.QuantumDynamics.MCTDHTest

open scoped InnerProductSpace
open Set

/-- The two-point primitive grid of each mode. -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- The primitive basis vectors `e₀`, `e₁`. -/
noncomputable abbrev e (i : Fin 2) : C2 := EuclideanSpace.single i 1

/-- The inner product of Hartree products factorizes. -/
theorem inner_hartreeProduct {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u u' : EuclideanSpace ℂ ι₁) (w w' : EuclideanSpace ℂ ι₂) :
    ⟪hartreeProduct u w, hartreeProduct u' w'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪w, w'⟫_ℂ := by
  simp only [hartreeProduct, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Known answer: the Hartree product of two primitive basis vectors is the basis vector of the
product grid, `e₀ ⊗ e₁ = e_{(0,1)}`. -/
example : hartreeProduct (e 0) (e 1) = EuclideanSpace.single ((0 : Fin 2), (1 : Fin 2)) 1 := by
  ext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [hartreeProduct, PiLp.single_apply]

/-- Test 1 (QD-07.5, QD-07.6): for every Hamiltonian and every MCTDH configuration there are
velocities solving the MCTDH equations (set `dA = −i · (right-hand side)`, and likewise for the
SPFs), so the hypothesis `MCTDHEq` is never vacuous. -/
theorem exists_mctdhEq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n₁ n₂ : ℕ}
    (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) : ∃ dA dφ dχ, MCTDHEq H A φ χ dA dφ dχ := by
  refine ⟨fun j l => -Complex.I *
      ∑ k, ∑ m, ⟪hartreeProduct (φ j) (χ l), H (hartreeProduct (φ k) (χ m))⟫_ℂ * A k m,
    fun j => -(Complex.I • (mctdhForce₁ H A φ χ j -
      (Submodule.span ℂ (Set.range φ)).starProjection (mctdhForce₁ H A φ χ j))),
    fun l => -(Complex.I • (mctdhForce₂ H A φ χ l -
      (Submodule.span ℂ (Set.range χ)).starProjection (mctdhForce₂ H A φ χ l))), ?_, ?_, ?_⟩
  · intro j l
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  · intro j
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · intro l
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- One SPF per mode, `φ₀ = χ₀ = e₀`. -/
noncomputable def φe : Fin 1 → C2 := ![e 0]

theorem orthonormal_φe : Orthonormal ℂ φe := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i; fin_cases j
  simp [φe]

/-- The `1 × 1` coefficient matrix `[[a]]`. -/
def A1 (a : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => a

/-- With one SPF per mode and `A = [[a]]`, `|a| = 1`, the density matrices are `[[1]]`. -/
theorem density_one {a : ℂ} (ha : ‖a‖ = 1) :
    (mctdhDensity₁ (A1 a) φe).det = 1 ∧
      (mctdhDensity₂ (A1 a) φe).det = 1 := by
  constructor <;>
  simp [Matrix.det_unique, mctdhDensity₁, mctdhDensity₂, singleHole₁, singleHole₂, φe, A1,
    norm_smul, ha]

/-- Test 1 continued: the hypotheses of QD-07.5 hold together for any Hamiltonian on the
`2 × 2` grid, with `A = [[1]]` and one SPF `e₀` per mode, so QD-07.5 gives a Dirac–Frenkel
velocity. -/
example (H : EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ∃ dA dφ dχ, mctdhTangentVector (A1 1) φe φe dA dφ dχ ∈
        mctdhTangentSpace (A1 1) φe φe ∧
      DiracFrenkel ((mctdhTangentSpace (A1 1) φe φe).restrictScalars ℝ)
        H (mctdhState (A1 1) φe φe)
        (mctdhTangentVector (A1 1) φe φe dA dφ dχ) := by
  obtain ⟨dA, dφ, dχ, hEq⟩ := exists_mctdhEq H (A1 1) φe φe
  have hd := density_one (a := 1) (by simp)
  exact ⟨dA, dφ, dχ, mctdh_diracFrenkel H _ _ _ _ _ _ orthonormal_φe orthonormal_φe
    (by rw [hd.1]; exact one_ne_zero) (by rw [hd.2]; exact one_ne_zero) hEq⟩

/-- Known answer (QD-07.2): for `H = 1` the mode-1 mean field is the density-matrix element times
the identity, `⟨u|⟨1⟩⁽¹⁾_{jk}|v⟩ = ρ⁽¹⁾_{jk} ⟨u|v⟩`. -/
example {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → C2) (χ : Fin n₂ → C2)
    (j k : Fin n₁) (u v : C2) :
    ⟪u, mctdhMeanField₁ LinearMap.id A χ j k v⟫_ℂ = mctdhDensity₁ A χ j k * ⟪u, v⟫_ℂ := by
  rw [(inner_mctdhMeanField LinearMap.id A φ χ).1, LinearMap.id_apply, inner_hartreeProduct,
    mctdhDensity₁, Matrix.of_apply, mul_comm]

/-- The Hamiltonian `H = 1` on the `2 × 2` grid. -/
noncomputable abbrev Hid : EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  LinearMap.id

/-- For `H = 1` the mean fields are multiples of the identity: `⟨1⟩⁽¹⁾_{jk} = ρ⁽¹⁾_{jk} · 1` and
`⟨1⟩⁽²⁾_{lm} = ρ⁽²⁾_{lm} · 1`. -/
theorem meanField_id {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → C2)
    (χ : Fin n₂ → C2) :
    (∀ j k (v : C2), mctdhMeanField₁ Hid A χ j k v = mctdhDensity₁ A χ j k • v) ∧
      (∀ l m (v : C2), mctdhMeanField₂ Hid A φ l m v = mctdhDensity₂ A φ l m • v) := by
  constructor
  · intro j k v
    refine ext_inner_left ℂ fun u => ?_
    rw [(inner_mctdhMeanField Hid A φ χ).1, LinearMap.id_apply, inner_hartreeProduct,
      inner_smul_right, mctdhDensity₁, Matrix.of_apply, mul_comm]
  · intro l m v
    refine ext_inner_left ℂ fun u => ?_
    rw [(inner_mctdhMeanField Hid A φ χ).2, LinearMap.id_apply, inner_hartreeProduct,
      inner_smul_right, mctdhDensity₂, Matrix.of_apply]

/-- For `H = 1` the SPF forces lie in the span of the SPFs, so the SPF equations hold with
`φ̇ = 0`, `χ̇ = 0`. -/
theorem spfEq_id {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → C2)
    (χ : Fin n₂ → C2) :
    MCTDHSPFEq₁ Hid A φ χ 0 ∧ MCTDHSPFEq₂ Hid A φ χ 0 := by
  constructor
  · intro j
    have hmem : mctdhForce₁ Hid A φ χ j ∈ Submodule.span ℂ (Set.range φ) := by
      rw [mctdhForce₁]
      refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
      rw [(meanField_id A φ χ).1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self l)))
    rw [Submodule.starProjection_eq_self_iff.2 hmem, sub_self, Pi.zero_apply, smul_zero]
  · intro l
    have hmem : mctdhForce₂ Hid A φ χ l ∈ Submodule.span ℂ (Set.range χ) := by
      rw [mctdhForce₂]
      refine Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun p _ => ?_
      rw [(meanField_id A φ χ).2]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self p)))
    rw [Submodule.starProjection_eq_self_iff.2 hmem, sub_self, Pi.zero_apply, smul_zero]

/-- Test 2 (QD-07.7): a genuine moving MCTDH solution. For `H = 1` on the `2 × 2` grid, one SPF
`e₀` per mode (constant) and `A(t) = [[e^{−i t}]]`, the MCTDH equations hold on `[0, 1]`; QD-07.7
then gives orthonormal SPFs and constant norm and energy. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, Orthonormal ℂ φe ∧ Orthonormal ℂ φe ∧
    ‖mctdhState (A1 (Complex.exp (-(Complex.I * t)))) φe φe‖ =
      ‖mctdhState (A1 (Complex.exp (-(Complex.I * (0 : ℝ))))) φe φe‖ ∧
    ⟪mctdhState (A1 (Complex.exp (-(Complex.I * t)))) φe φe,
        Hid (mctdhState (A1 (Complex.exp (-(Complex.I * t)))) φe φe)⟫_ℂ =
      ⟪mctdhState (A1 (Complex.exp (-(Complex.I * (0 : ℝ))))) φe φe,
        Hid (mctdhState (A1 (Complex.exp (-(Complex.I * (0 : ℝ))))) φe φe)⟫_ℂ := by
  have hE : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => Complex.exp (-(Complex.I * τ)))
      (-Complex.I * Complex.exp (-(Complex.I * t))) t := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ => -(Complex.I * τ)) (-(Complex.I * 1)) t :=
      (((hasDerivAt_id t).ofReal_comp).const_mul Complex.I).neg
    convert h1.cexp using 1
    ring
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(Complex.I * t))‖ = 1 := by
    intro t
    rw [show -(Complex.I * t) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine mctdh_conservation (A := fun t => A1 (Complex.exp (-(Complex.I * t))))
    (A' := fun t => A1 (-Complex.I * Complex.exp (-(Complex.I * t))))
    (φ := fun _ => φe) (φ' := fun _ => 0) (χ := fun _ => φe) (χ' := fun _ => 0)
    Hid LinearMap.IsSymmetric.id ?_ ?_ ?_ orthonormal_φe orthonormal_φe ?_ ?_ ?_
  · intro t _ j l
    exact (hE t).hasDerivWithinAt
  · intro t _ j
    exact hasDerivWithinAt_const _ _ _
  · intro t _ l
    exact hasDerivWithinAt_const _ _ _
  · intro t _
    rw [(density_one (hnorm t)).1]; exact one_ne_zero
  · intro t _
    rw [(density_one (hnorm t)).2]; exact one_ne_zero
  · intro t _
    refine ⟨?_, (spfEq_id _ φe φe).1, (spfEq_id _ φe φe).2⟩
    intro j l
    rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero l]
    have h00 : ⟪hartreeProduct (e 0) (e 0), hartreeProduct (e 0) (e 0)⟫_ℂ = 1 := by
      rw [inner_hartreeProduct]; simp
    simp only [Fin.sum_univ_one, A1, φe, Matrix.of_apply, Matrix.cons_val_zero, Hid,
      LinearMap.id_apply, h00]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

end Coelestis.QuantumDynamics.MCTDHTest
