import Coelestis.QuantumDynamics.DiracFrenkel

/-!
# QD-07 · The MCTDH equations of motion (two modes)

**Theory.** The multi-configuration time-dependent Hartree (MCTDH) method of Meyer, Manthe and
Cederbaum (1990) writes the wavefunction of a system of two degrees of freedom (two *modes*) as a
linear combination of Hartree products of time-dependent single-particle functions (SPFs):

  `Ψ = Σ_{j,l} A_{jl} φ_j ⊗ χ_l`,  with `(φ ⊗ χ)(x₁, x₂) = φ(x₁) χ(x₂)`,

with `n₁` SPFs `φ_j` for mode 1 and `n₂` SPFs `χ_l` for mode 2 (a Tucker format). Both the
coefficients `A` and the SPFs move in time. The equations of motion follow from the Dirac–Frenkel
principle (QD-04) on the set of such states. With orthonormal SPFs and the gauge condition
`⟨φ_j|φ̇_k⟩ = 0`, `⟨χ_l|χ̇_m⟩ = 0`, they are

  `i Ȧ_{jl} = Σ_{k,m} ⟨φ_j χ_l| H |φ_k χ_m⟩ A_{km}`                 (coefficients),
  `i φ̇_j = (1 − P⁽¹⁾) Σ_k (ρ⁽¹⁾⁻¹)_{jk} Σ_l ⟨H⟩⁽¹⁾_{kl} φ_l`           (mode-1 SPFs),
  `i χ̇_l = (1 − P⁽²⁾) Σ_m (ρ⁽²⁾⁻¹)_{lm} Σ_p ⟨H⟩⁽²⁾_{mp} χ_p`           (mode-2 SPFs).

Here `P⁽¹⁾` is the orthogonal projector onto the span of the mode-1 SPFs; `ψ_j = Σ_l A_{jl} χ_l`
are the single-hole functions of mode 1; `ρ⁽¹⁾_{jk} = ⟨ψ_j|ψ_k⟩` is the mode-1 density matrix; and
the mean field `⟨H⟩⁽¹⁾_{jk}` is the operator on mode 1 obtained by taking the matrix element of `H`
between `ψ_j` and `ψ_k` over mode 2 only: `⟨u|⟨H⟩⁽¹⁾_{jk}|v⟩ = ⟨u ⊗ ψ_j| H |v ⊗ ψ_k⟩`. Mode 2 is the
mirror image, with single-hole functions `ψ'_l = Σ_j A_{jl} φ_j`.

**Setting.** This file treats **two modes** (not `f` modes). Each mode has a finite primitive basis
(grid or DVR) labelled by a finite type `ι₁`, `ι₂`; single-particle functions are vectors of
`EuclideanSpace ℂ ι₁`, `EuclideanSpace ℂ ι₂`, and the full space is `EuclideanSpace ℂ (ι₁ × ι₂)`
with the Hartree product `hartreeProduct u w = (u(x₁) w(x₂))`. ħ = 1. `H` is any complex-linear map
of the full space, time independent; it must be self-adjoint (`H.IsSymmetric`) only for the
conservation laws. The SPFs are indexed by `Fin n₁`, `Fin n₂` and the coefficients form a matrix
`A : Matrix (Fin n₁) (Fin n₂) ℂ`. The tangent space of the MCTDH states at `(A, φ, χ)` is the
complex span of all first-order variations
`δΨ = Σ δA_{jl} φ_j ⊗ χ_l + Σ A_{jl} δφ_j ⊗ χ_l + Σ A_{jl} φ_j ⊗ δχ_l` (the set of these is already a
subspace). The mean field is defined as `J_{ψ_j}† ∘ H ∘ J_{ψ_k}` with `J_w u = u ⊗ w` and `†` the
adjoint (`LinearMap.adjoint`). **The density matrices are assumed invertible** (explicit hypotheses
`det ρ ≠ 0`); the equations use the matrix inverse `ρ⁻¹`. The Dirac–Frenkel condition `DiracFrenkel`
and residual `i v − H Ψ` are those of QD-05, and QD-04 gives the projected form.

**Statements.**
* QD-07.1 `hasDerivWithinAt_mctdhState`: if `A`, the `φ_j` and the `χ_l` are differentiable curves,
  then `Ψ(t)` is differentiable with velocity `Σ Ȧ φ ⊗ χ + Σ A φ̇ ⊗ χ + Σ A φ ⊗ χ̇`, which lies in the
  MCTDH tangent space (the tangent space is the set of velocities of MCTDH curves).
* QD-07.2 `inner_mctdhMeanField`: the mean fields are the partial matrix elements
  `⟨u|⟨H⟩⁽¹⁾_{jk}|v⟩ = ⟨u ⊗ ψ_j|H|v ⊗ ψ_k⟩` and `⟨u|⟨H⟩⁽²⁾_{lm}|v⟩ = ⟨ψ'_l ⊗ u|H|ψ'_m ⊗ v⟩`.
* QD-07.3 `mctdh_gauge`: SPF velocities obeying the SPF equations satisfy the gauge condition
  `⟨φ_j|φ̇_k⟩ = 0`, `⟨χ_l|χ̇_m⟩ = 0` (their right-hand sides lie in the range of `1 − P`).
* QD-07.4 `orthonormal_of_gauge`: the gauge condition preserves orthonormality: SPFs that are
  orthonormal at time `a` and satisfy `⟨φ_j|φ̇_k⟩ = 0` on `[a, b]` stay orthonormal on `[a, b]`.
* QD-07.5 `mctdh_diracFrenkel`: at an instant with orthonormal SPFs and invertible density matrices,
  the velocity `δΨ` built from `(Ȧ, φ̇, χ̇)` solving the MCTDH equations lies in the tangent space and
  satisfies the Dirac–Frenkel condition `⟨δΨ', i Ψ̇ − H Ψ⟩ = 0` for every tangent vector `δΨ'`.
* QD-07.6 `mctdh_eq_projection`: under the same hypotheses, `Ψ̇ = −i P_T H Ψ`, with `P_T` the
  orthogonal projector onto the MCTDH tangent space (by QD-04.1).
* QD-07.7 `mctdh_conservation`: along curves `(A, φ, χ)` on `[a, b]` solving the MCTDH equations,
  with orthonormal SPFs at `a` and invertible density matrices on `[a, b]`, for self-adjoint `H` the
  SPFs stay orthonormal, and the norm `‖Ψ‖` and the energy `⟨Ψ|H|Ψ⟩` are constant.

**Not covered here.** More than two modes (the `f`-mode Tucker form) and multilayer MCTDH;
non-invertible (singular) density matrices and their regularization; other gauges
(`i⟨φ_j|φ̇_k⟩ = g_{jk}` with a nonzero constraint operator `g`); the converse statement that every
Dirac–Frenkel velocity can be written with `(Ȧ, φ̇, χ̇)` satisfying the MCTDH equations; existence
and uniqueness of solutions of the MCTDH equations (a nonlinear ODE); time-dependent `H`; continuous
(infinite-dimensional) single-particle spaces.

**Proof sketch.** QD-07.1 is the product rule for the bilinear Hartree product. QD-07.2 is the
defining property of the adjoint. QD-07.3: `⟨φ_j|(1 − P)x⟩ = 0` because `φ_j` lies in the range of
`P`. QD-07.4: `d/dt ⟨φ_j|φ_k⟩ = ⟨φ_j|φ̇_k⟩ + conj ⟨φ_k|φ̇_j⟩ = 0`, and a function with zero derivative on
`[a, b]` is constant. QD-07.5: the tangent space is spanned by the configurations `φ_j ⊗ χ_l`, by
`u ⊗ ψ_j` and by `ψ'_l ⊗ w`, so it suffices that the residual `R = i Ψ̇ − H Ψ` is orthogonal to each.
For `φ_j ⊗ χ_l` orthonormality and the gauge leave `i Ȧ_{jl} − ⟨φ_j χ_l|H|Ψ⟩`, which is zero by the
coefficient equation. For `u ⊗ ψ_j`, split `u` into its part in the span of the `φ`'s (handled by
the previous case) and a part `u'` orthogonal to them; then `⟨u' ⊗ ψ_j|R⟩ = Σ_k ρ⁽¹⁾_{jk}⟨u'|i φ̇_k⟩ −
Σ_k ⟨u'|⟨H⟩⁽¹⁾_{jk} φ_k⟩`, which is zero by the SPF equation because `ρ⁽¹⁾ ρ⁽¹⁾⁻¹ = 1`. Mode 2 is the
mirror image. QD-07.6 follows from QD-04.1. QD-07.7 combines QD-07.1, QD-07.3–07.5 with the
norm and energy arguments of QD-04.3 and QD-04.4 (QD-05.7, QD-05.8), using that `Ψ` lies in its own
tangent space.

Catalogue id QD-07 (propositions QD-07.1–QD-07.7).
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace
open Set

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n₁ n₂ : ℕ}

/-- The **Hartree product** of a mode-1 function `u` and a mode-2 function `w` on the product
primitive grid: `(u ⊗ w)(x₁, x₂) = u(x₁) w(x₂)`. -/
noncomputable def hartreeProduct (u : EuclideanSpace ℂ ι₁) (w : EuclideanSpace ℂ ι₂) :
    EuclideanSpace ℂ (ι₁ × ι₂) :=
  WithLp.toLp 2 fun p => u p.1 * w p.2

/-- The Hartree product as a complex-bilinear map. -/
noncomputable def hartreeProductₗ :
    EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂) :=
  LinearMap.mk₂ ℂ hartreeProduct
    (fun _ _ _ => by ext; simp [hartreeProduct, add_mul])
    (fun _ _ _ => by ext; simp [hartreeProduct, mul_assoc])
    (fun _ _ _ => by ext; simp [hartreeProduct, mul_add])
    (fun _ _ _ => by ext; simp [hartreeProduct, mul_left_comm])

/-- The inner product between two Hartree products factors into the two mode overlaps. -/
theorem inner_hartree (u u' : EuclideanSpace ℂ ι₁) (w w' : EuclideanSpace ℂ ι₂) :
    ⟪hartreeProduct u w, hartreeProduct u' w'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪w, w'⟫_ℂ := by
  simp only [hartreeProduct, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

example (u : EuclideanSpace ℂ ι₁) : hartreeProduct u (0 : EuclideanSpace ℂ ι₂) = 0 := by
  ext; simp [hartreeProduct]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem sum_hartree {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι₁)
    (w : EuclideanSpace ℂ ι₂) :
    hartreeProduct (∑ i ∈ s, f i) w = ∑ i ∈ s, hartreeProduct (f i) w := by
  ext; simp [hartreeProduct, Finset.sum_mul]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem hartree_sum {α : Type*} (s : Finset α) (u : EuclideanSpace ℂ ι₁)
    (f : α → EuclideanSpace ℂ ι₂) :
    hartreeProduct u (∑ i ∈ s, f i) = ∑ i ∈ s, hartreeProduct u (f i) := by
  ext; simp [hartreeProduct, Finset.mul_sum]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem smul_hartree (c : ℂ) (u : EuclideanSpace ℂ ι₁) (w : EuclideanSpace ℂ ι₂) :
    hartreeProduct (c • u) w = c • hartreeProduct u w := by
  ext; simp [hartreeProduct, mul_assoc]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem hartree_smul (c : ℂ) (u : EuclideanSpace ℂ ι₁) (w : EuclideanSpace ℂ ι₂) :
    hartreeProduct u (c • w) = c • hartreeProduct u w := by
  ext; simp [hartreeProduct, mul_left_comm]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem add_hartree (u u' : EuclideanSpace ℂ ι₁) (w : EuclideanSpace ℂ ι₂) :
    hartreeProduct (u + u') w = hartreeProduct u w + hartreeProduct u' w := by
  ext; simp [hartreeProduct, add_mul]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem hartree_add (u : EuclideanSpace ℂ ι₁) (w w' : EuclideanSpace ℂ ι₂) :
    hartreeProduct u (w + w') = hartreeProduct u w + hartreeProduct u w' := by
  ext; simp [hartreeProduct, mul_add]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem hartree_zero (u : EuclideanSpace ℂ ι₁) :
    hartreeProduct u (0 : EuclideanSpace ℂ ι₂) = 0 := by
  ext; simp [hartreeProduct]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem zero_hartree (w : EuclideanSpace ℂ ι₂) :
    hartreeProduct (0 : EuclideanSpace ℂ ι₁) w = 0 := by
  ext; simp [hartreeProduct]

section Defs

variable (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
  (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
  (χ : Fin n₂ → EuclideanSpace ℂ ι₂)

/-- The **MCTDH wavefunction** `Ψ = Σ_{j,l} A_{jl} φ_j ⊗ χ_l`. -/
noncomputable def mctdhState : EuclideanSpace ℂ (ι₁ × ι₂) :=
  ∑ j, ∑ l, A j l • hartreeProduct (φ j) (χ l)

/-- The first-order variation of `Ψ` along `(δA, δφ, δχ)`:
`Σ δA_{jl} φ_j ⊗ χ_l + Σ A_{jl} δφ_j ⊗ χ_l + Σ A_{jl} φ_j ⊗ δχ_l`. -/
noncomputable def mctdhTangentVector (dA : Matrix (Fin n₁) (Fin n₂) ℂ)
    (dφ : Fin n₁ → EuclideanSpace ℂ ι₁) (dχ : Fin n₂ → EuclideanSpace ℂ ι₂) :
    EuclideanSpace ℂ (ι₁ × ι₂) :=
  mctdhState dA φ χ + mctdhState A dφ χ + mctdhState A φ dχ

/-- The **MCTDH tangent space** at `(A, φ, χ)`: the complex span of all first-order variations
`mctdhTangentVector A φ χ δA δφ δχ` (this set is already a complex subspace). -/
noncomputable def mctdhTangentSpace : Submodule ℂ (EuclideanSpace ℂ (ι₁ × ι₂)) :=
  Submodule.span ℂ {w | ∃ dA dφ dχ, w = mctdhTangentVector A φ χ dA dφ dχ}

/-- Mode-1 **single-hole functions** `ψ_j = Σ_l A_{jl} χ_l` (functions of mode 2), so that
`Ψ = Σ_j φ_j ⊗ ψ_j`. -/
noncomputable def singleHole₁ (j : Fin n₁) : EuclideanSpace ℂ ι₂ := ∑ l, A j l • χ l

/-- Mode-2 single-hole functions `ψ'_l = Σ_j A_{jl} φ_j` (functions of mode 1), so that
`Ψ = Σ_l ψ'_l ⊗ χ_l`. -/
noncomputable def singleHole₂ (l : Fin n₂) : EuclideanSpace ℂ ι₁ := ∑ j, A j l • φ j

/-- Mode-1 **density matrix** `ρ⁽¹⁾_{jk} = ⟨ψ_j|ψ_k⟩`. -/
noncomputable def mctdhDensity₁ : Matrix (Fin n₁) (Fin n₁) ℂ :=
  Matrix.of fun j k => ⟪singleHole₁ A χ j, singleHole₁ A χ k⟫_ℂ

/-- Mode-2 density matrix `ρ⁽²⁾_{lm} = ⟨ψ'_l|ψ'_m⟩`. -/
noncomputable def mctdhDensity₂ : Matrix (Fin n₂) (Fin n₂) ℂ :=
  Matrix.of fun l m => ⟪singleHole₂ A φ l, singleHole₂ A φ m⟫_ℂ

/-- Mode-1 **mean field** `⟨H⟩⁽¹⁾_{jk} = J_{ψ_j}† ∘ H ∘ J_{ψ_k}` (an operator on mode 1), where
`J_w u = u ⊗ w`; equivalently `⟨u|⟨H⟩⁽¹⁾_{jk}|v⟩ = ⟨u ⊗ ψ_j|H|v ⊗ ψ_k⟩` (QD-07.2). -/
noncomputable def mctdhMeanField₁ (j k : Fin n₁) : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₁ :=
  LinearMap.adjoint (hartreeProductₗ.flip (singleHole₁ A χ j)) ∘ₗ H ∘ₗ
    hartreeProductₗ.flip (singleHole₁ A χ k)

/-- Mode-2 mean field `⟨H⟩⁽²⁾_{lm} = K_{ψ'_l}† ∘ H ∘ K_{ψ'_m}` with `K_w v = w ⊗ v`. -/
noncomputable def mctdhMeanField₂ (l m : Fin n₂) : EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ ι₂ :=
  LinearMap.adjoint (hartreeProductₗ (singleHole₂ A φ l)) ∘ₗ H ∘ₗ
    hartreeProductₗ (singleHole₂ A φ m)

/-- The mode-1 SPF force `Σ_k (ρ⁽¹⁾⁻¹)_{jk} Σ_l ⟨H⟩⁽¹⁾_{kl} φ_l` (before projection). -/
noncomputable def mctdhForce₁ (j : Fin n₁) : EuclideanSpace ℂ ι₁ :=
  ∑ k, ∑ l, (mctdhDensity₁ A χ)⁻¹ j k • mctdhMeanField₁ H A χ k l (φ l)

/-- The mode-2 SPF force `Σ_m (ρ⁽²⁾⁻¹)_{lm} Σ_p ⟨H⟩⁽²⁾_{mp} χ_p` (before projection). -/
noncomputable def mctdhForce₂ (l : Fin n₂) : EuclideanSpace ℂ ι₂ :=
  ∑ m, ∑ p, (mctdhDensity₂ A φ)⁻¹ l m • mctdhMeanField₂ H A φ m p (χ p)

/-- The **coefficient equation** `i Ȧ_{jl} = Σ_{k,m} ⟨φ_j ⊗ χ_l|H|φ_k ⊗ χ_m⟩ A_{km}` for the
coefficient velocity `dA`. -/
def MCTDHCoefficientEq (dA : Matrix (Fin n₁) (Fin n₂) ℂ) : Prop :=
  ∀ j l, Complex.I * dA j l =
    ∑ k, ∑ m, ⟪hartreeProduct (φ j) (χ l), H (hartreeProduct (φ k) (χ m))⟫_ℂ * A k m

/-- The **mode-1 SPF equation** `i φ̇_j = (1 − P⁽¹⁾) Σ_k (ρ⁽¹⁾⁻¹)_{jk} Σ_l ⟨H⟩⁽¹⁾_{kl} φ_l` for the SPF
velocities `dφ`, with `P⁽¹⁾` the orthogonal projector onto the span of the `φ_j`. -/
def MCTDHSPFEq₁ (dφ : Fin n₁ → EuclideanSpace ℂ ι₁) : Prop :=
  ∀ j, Complex.I • dφ j = mctdhForce₁ H A φ χ j -
    (Submodule.span ℂ (Set.range φ)).starProjection (mctdhForce₁ H A φ χ j)

/-- The mode-2 SPF equation `i χ̇_l = (1 − P⁽²⁾) Σ_m (ρ⁽²⁾⁻¹)_{lm} Σ_p ⟨H⟩⁽²⁾_{mp} χ_p`. -/
def MCTDHSPFEq₂ (dχ : Fin n₂ → EuclideanSpace ℂ ι₂) : Prop :=
  ∀ l, Complex.I • dχ l = mctdhForce₂ H A φ χ l -
    (Submodule.span ℂ (Set.range χ)).starProjection (mctdhForce₂ H A φ χ l)

/-- The **MCTDH equations of motion** (coefficient equation and both SPF equations) for the
velocities `(dA, dφ, dχ)` at `(A, φ, χ)`. -/
def MCTDHEq (dA : Matrix (Fin n₁) (Fin n₂) ℂ) (dφ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (dχ : Fin n₂ → EuclideanSpace ℂ ι₂) : Prop :=
  MCTDHCoefficientEq H A φ χ dA ∧ MCTDHSPFEq₁ H A φ χ dφ ∧ MCTDHSPFEq₂ H A φ χ dχ

end Defs

/-! ### Proofs -/

private noncomputable def hartreeProductℝ :
    EuclideanSpace ℂ ι₁ →L[ℝ] EuclideanSpace ℂ ι₂ →L[ℝ] EuclideanSpace ℂ (ι₁ × ι₂) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ hartreeProduct
      (fun _ _ _ => add_hartree _ _ _)
      (fun c u w => by
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_hartree])
      (fun _ _ _ => by ext; simp [hartreeProduct, mul_add])
      (fun c u w => by simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), hartree_smul]))
    1 (fun u w => by
      simp only [LinearMap.mk₂_apply, one_mul]
      have h := inner_hartree u u w w
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K] at h
      have h' : ‖hartreeProduct u w‖ ^ 2 = (‖u‖ * ‖w‖) ^ 2 := by
        rw [mul_pow]; exact_mod_cast h
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h'))

/-- **QD-07.1. Velocities of MCTDH curves are tangent vectors.** If the coefficients `A`, the
mode-1 SPFs `φ_j` and the mode-2 SPFs `χ_l` have derivatives `A'`, `φ'`, `χ'` within `s` at `t`,
then `Ψ(τ) = Σ A_{jl}(τ) φ_j(τ) ⊗ χ_l(τ)` has derivative
`Σ A'_{jl} φ_j ⊗ χ_l + Σ A_{jl} φ'_j ⊗ χ_l + Σ A_{jl} φ_j ⊗ χ'_l` there, and this velocity lies in the
MCTDH tangent space. -/
theorem hasDerivWithinAt_mctdhState {A A' : ℝ → Matrix (Fin n₁) (Fin n₂) ℂ}
    {φ φ' : ℝ → Fin n₁ → EuclideanSpace ℂ ι₁} {χ χ' : ℝ → Fin n₂ → EuclideanSpace ℂ ι₂}
    {s : Set ℝ} {t : ℝ}
    (hA : ∀ j l, HasDerivWithinAt (fun τ => A τ j l) (A' t j l) s t)
    (hφ : ∀ j, HasDerivWithinAt (fun τ => φ τ j) (φ' t j) s t)
    (hχ : ∀ l, HasDerivWithinAt (fun τ => χ τ l) (χ' t l) s t) :
    HasDerivWithinAt (fun τ => mctdhState (A τ) (φ τ) (χ τ))
        (mctdhTangentVector (A t) (φ t) (χ t) (A' t) (φ' t) (χ' t)) s t ∧
      mctdhTangentVector (A t) (φ t) (χ t) (A' t) (φ' t) (χ' t) ∈
        mctdhTangentSpace (A t) (φ t) (χ t) := by
  refine ⟨?_, Submodule.subset_span ⟨_, _, _, rfl⟩⟩
  have hT : ∀ j l, HasDerivWithinAt (fun τ => hartreeProduct (φ τ j) (χ τ l))
      (hartreeProduct (φ t j) (χ' t l) + hartreeProduct (φ' t j) (χ t l)) s t := by
    intro j l
    have h := (hartreeProductℝ (ι₁ := ι₁) (ι₂ := ι₂)).hasDerivWithinAt_of_bilinear (hφ j) (hχ l)
    simpa [hartreeProductℝ] using h
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
    HasDerivWithinAt.sum (u := Finset.univ) fun l _ => (hA j l).smul (hT j l)
  convert hsum using 1
  · ext1 τ; simp [mctdhState]
  · simp only [mctdhTangentVector, mctdhState, smul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    abel


private theorem inner_mctdhMeanField₁
    (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (χ : Fin n₂ → EuclideanSpace ℂ ι₂) (j k : Fin n₁)
    (u v : EuclideanSpace ℂ ι₁) :
    ⟪u, mctdhMeanField₁ H A χ j k v⟫_ℂ =
      ⟪hartreeProduct u (singleHole₁ A χ j), H (hartreeProduct v (singleHole₁ A χ k))⟫_ℂ := by
  simp only [mctdhMeanField₁, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

private theorem inner_mctdhMeanField₂
    (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁) (l m : Fin n₂)
    (u v : EuclideanSpace ℂ ι₂) :
    ⟪u, mctdhMeanField₂ H A φ l m v⟫_ℂ =
      ⟪hartreeProduct (singleHole₂ A φ l) u, H (hartreeProduct (singleHole₂ A φ m) v)⟫_ℂ := by
  simp only [mctdhMeanField₂, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

private theorem gauge_of_spfEq₁ {H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂)}
    {A : Matrix (Fin n₁) (Fin n₂) ℂ} {φ dφ : Fin n₁ → EuclideanSpace ℂ ι₁}
    {χ : Fin n₂ → EuclideanSpace ℂ ι₂} (h : MCTDHSPFEq₁ H A φ χ dφ) (j k : Fin n₁) :
    ⟪φ j, dφ k⟫_ℂ = 0 := by
  have h0 : ⟪φ j, Complex.I • dφ k⟫_ℂ = 0 := by
    rw [h k]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j))
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_smul_right] at h0
  exact (mul_eq_zero.1 h0).resolve_left Complex.I_ne_zero

private theorem gauge_of_spfEq₂ {H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂)}
    {A : Matrix (Fin n₁) (Fin n₂) ℂ} {φ : Fin n₁ → EuclideanSpace ℂ ι₁}
    {χ dχ : Fin n₂ → EuclideanSpace ℂ ι₂} (h : MCTDHSPFEq₂ H A φ χ dχ) (l m : Fin n₂) :
    ⟪χ l, dχ m⟫_ℂ = 0 := by
  have h0 : ⟪χ l, Complex.I • dχ m⟫_ℂ = 0 := by
    rw [h m]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self l))
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_smul_right] at h0
  exact (mul_eq_zero.1 h0).resolve_left Complex.I_ne_zero

/-- **QD-07.2. Mean fields are partial matrix elements.** For all mode functions `u`, `v`:
`⟨u|⟨H⟩⁽¹⁾_{jk}|v⟩ = ⟨u ⊗ ψ_j|H|v ⊗ ψ_k⟩` and `⟨u|⟨H⟩⁽²⁾_{lm}|v⟩ = ⟨ψ'_l ⊗ u|H|ψ'_m ⊗ v⟩`. -/
theorem inner_mctdhMeanField (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) :
    (∀ (j k : Fin n₁) (u v : EuclideanSpace ℂ ι₁),
      ⟪u, mctdhMeanField₁ H A χ j k v⟫_ℂ =
        ⟪hartreeProduct u (singleHole₁ A χ j), H (hartreeProduct v (singleHole₁ A χ k))⟫_ℂ) ∧
    (∀ (l m : Fin n₂) (u v : EuclideanSpace ℂ ι₂),
      ⟪u, mctdhMeanField₂ H A φ l m v⟫_ℂ =
        ⟪hartreeProduct (singleHole₂ A φ l) u, H (hartreeProduct (singleHole₂ A φ m) v)⟫_ℂ) :=
  ⟨inner_mctdhMeanField₁ H A χ, inner_mctdhMeanField₂ H A φ⟩

/-- **QD-07.3. The SPF equations imply the gauge condition.** If the SPF velocities satisfy the SPF
equations, then `⟨φ_j|φ̇_k⟩ = 0` and `⟨χ_l|χ̇_m⟩ = 0` for all indices. -/
theorem mctdh_gauge {H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂)}
    {A : Matrix (Fin n₁) (Fin n₂) ℂ} {φ dφ : Fin n₁ → EuclideanSpace ℂ ι₁}
    {χ dχ : Fin n₂ → EuclideanSpace ℂ ι₂} (h₁ : MCTDHSPFEq₁ H A φ χ dφ)
    (h₂ : MCTDHSPFEq₂ H A φ χ dχ) :
    (∀ j k, ⟪φ j, dφ k⟫_ℂ = 0) ∧ (∀ l m, ⟪χ l, dχ m⟫_ℂ = 0) :=
  ⟨gauge_of_spfEq₁ h₁, gauge_of_spfEq₂ h₂⟩

private lemma const_of_hasDerivWithinAt_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : E)) (C := 0) hf
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- **QD-07.4. The gauge condition preserves orthonormality.** If single-particle functions
`φ_j(t)` (in any complex inner product space) have derivatives `φ'_j(t)` within `[a, b]`, satisfy the
gauge condition `⟨φ_j|φ'_k⟩ = 0` on `[a, b]` and are orthonormal at `a`, they are orthonormal at
every `t ∈ [a, b]`. -/
theorem orthonormal_of_gauge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    {φ φ' : ℝ → Fin n → V} {a b : ℝ}
    (hφ : ∀ t ∈ Icc a b, ∀ j, HasDerivWithinAt (fun τ => φ τ j) (φ' t j) (Icc a b) t)
    (hgauge : ∀ t ∈ Icc a b, ∀ j k, ⟪φ t j, φ' t k⟫_ℂ = 0) (h0 : Orthonormal ℂ (φ a)) :
    ∀ t ∈ Icc a b, Orthonormal ℂ (φ t) := by
  intro t ht
  rw [orthonormal_iff_ite] at h0 ⊢
  intro j k
  have hc : ∀ s ∈ Icc a b, ⟪φ s j, φ s k⟫_ℂ = ⟪φ a j, φ a k⟫_ℂ := by
    refine const_of_hasDerivWithinAt_zero' fun s hs => ?_
    have h := (hφ s hs j).inner ℂ (hφ s hs k)
    have hz : ⟪φ s j, φ' s k⟫_ℂ + ⟪φ' s j, φ s k⟫_ℂ = 0 := by
      rw [hgauge s hs j k, ← inner_conj_symm, hgauge s hs k j]; simp
    rwa [hz] at h
  rw [hc t ht, h0]


section Main

open scoped Matrix

variable {H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂)}
  {A : Matrix (Fin n₁) (Fin n₂) ℂ} {φ : Fin n₁ → EuclideanSpace ℂ ι₁}
  {χ : Fin n₂ → EuclideanSpace ℂ ι₂}

omit [Fintype ι₁] [Fintype ι₂] in
private lemma state_eq₁ (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) :
    mctdhState A φ χ = ∑ j, hartreeProduct (φ j) (singleHole₁ A χ j) := by
  simp [mctdhState, singleHole₁, hartree_sum, hartree_smul]

omit [Fintype ι₁] [Fintype ι₂] in
private lemma state_eq₂ (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) :
    mctdhState A φ χ = ∑ l, hartreeProduct (singleHole₂ A φ l) (χ l) := by
  rw [mctdhState, Finset.sum_comm]; simp [singleHole₂, sum_hartree, smul_hartree]

private lemma inner_hartree_state (A : Matrix (Fin n₁) (Fin n₂) ℂ)
    (φ : Fin n₁ → EuclideanSpace ℂ ι₁) (χ : Fin n₂ → EuclideanSpace ℂ ι₂)
    (u : EuclideanSpace ℂ ι₁) (w : EuclideanSpace ℂ ι₂) :
    ⟪hartreeProduct u w, mctdhState A φ χ⟫_ℂ = ∑ j, ∑ l, A j l * (⟪u, φ j⟫_ℂ * ⟪w, χ l⟫_ℂ) := by
  simp [mctdhState, inner_sum, inner_smul_right, inner_hartree]

private lemma inner_H_state (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ)
    (φ : Fin n₁ → EuclideanSpace ℂ ι₁) (χ : Fin n₂ → EuclideanSpace ℂ ι₂)
    (x : EuclideanSpace ℂ (ι₁ × ι₂)) :
    ⟪x, H (mctdhState A φ χ)⟫_ℂ = ∑ j, ∑ l, A j l * ⟪x, H (hartreeProduct (φ j) (χ l))⟫_ℂ := by
  simp [mctdhState, map_sum, map_smul, inner_sum, inner_smul_right]

omit [Fintype ι₂] in
private lemma singleHole₁_mem (A : Matrix (Fin n₁) (Fin n₂) ℂ) (χ : Fin n₂ → EuclideanSpace ℂ ι₂)
    (j : Fin n₁) : singleHole₁ A χ j ∈ Submodule.span ℂ (Set.range χ) :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self l))

omit [Fintype ι₁] in
private lemma singleHole₂_mem (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (l : Fin n₂) : singleHole₂ A φ l ∈ Submodule.span ℂ (Set.range φ) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))

/-- **QD-07.5. The MCTDH equations satisfy the Dirac–Frenkel principle.** At `(A, φ, χ)` with
orthonormal SPFs `φ`, `χ` and invertible density matrices `ρ⁽¹⁾`, `ρ⁽²⁾`, let `(dA, dφ, dχ)` satisfy the
MCTDH equations. Then the velocity `δΨ = Σ dA φ ⊗ χ + Σ A dφ ⊗ χ + Σ A φ ⊗ dχ` lies in the MCTDH tangent
space and the residual `i δΨ − H Ψ` is orthogonal to every tangent vector. -/
theorem mctdh_diracFrenkel (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) (dA : Matrix (Fin n₁) (Fin n₂) ℂ)
    (dφ : Fin n₁ → EuclideanSpace ℂ ι₁) (dχ : Fin n₂ → EuclideanSpace ℂ ι₂)
    (hφ : Orthonormal ℂ φ) (hχ : Orthonormal ℂ χ)
    (hρ₁ : (mctdhDensity₁ A χ).det ≠ 0) (hρ₂ : (mctdhDensity₂ A φ).det ≠ 0)
    (hEq : MCTDHEq H A φ χ dA dφ dχ) :
    mctdhTangentVector A φ χ dA dφ dχ ∈ mctdhTangentSpace A φ χ ∧
      DiracFrenkel ((mctdhTangentSpace A φ χ).restrictScalars ℝ) H (mctdhState A φ χ)
        (mctdhTangentVector A φ χ dA dφ dχ) := by
  obtain ⟨hC, hS₁, hS₂⟩ := hEq
  refine ⟨Submodule.subset_span ⟨_, _, _, rfl⟩, ?_⟩
  have hON₁ := orthonormal_iff_ite.1 hφ
  have hON₂ := orthonormal_iff_ite.1 hχ
  have hg₁ := gauge_of_spfEq₁ hS₁
  have hg₂ := gauge_of_spfEq₂ hS₂
  set R := residual H (mctdhState A φ χ) (mctdhTangentVector A φ χ dA dφ dχ) with hR
  -- (a) configurations
  have ha : ∀ j l, ⟪hartreeProduct (φ j) (χ l), R⟫_ℂ = 0 := by
    intro j l
    rw [hR, residual, inner_sub_right, inner_smul_right]
    simp only [mctdhTangentVector, inner_add_right, inner_hartree_state, hON₁, hON₂, hg₁, hg₂,
      inner_H_state]
    simp [mul_ite, Finset.sum_ite_eq]
    rw [hC j l, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  -- (a') products of vectors in the spans of the single-particle functions
  have ha' : ∀ x ∈ Submodule.span ℂ (Set.range φ), ∀ y ∈ Submodule.span ℂ (Set.range χ),
      ⟪hartreeProduct x y, R⟫_ℂ = 0 := by
    intro x hx y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
    simp [sum_hartree, hartree_sum, smul_hartree, hartree_smul, sum_inner, inner_smul_left, ha]
  -- (b) mode-1 variations
  have hb : ∀ (u : EuclideanSpace ℂ ι₁) j, ⟪hartreeProduct u (singleHole₁ A χ j), R⟫_ℂ = 0 := by
    intro u j
    set K := Submodule.span ℂ (Set.range φ)
    have hsplit : u = K.starProjection u + (u - K.starProjection u) := by abel
    rw [hsplit, add_hartree, inner_add_left,
      ha' _ (K.starProjection_apply_mem u) _ (singleHole₁_mem A χ j), zero_add]
    set u' := u - K.starProjection u
    have hu' : u' ∈ Kᗮ := K.sub_starProjection_mem_orthogonal u
    have hu'φ : ∀ k, ⟪u', φ k⟫_ℂ = 0 := fun k =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (mem_range_self k)) hu'
    set ρ := mctdhDensity₁ A χ
    set c : Fin n₁ → ℂ := fun m => ∑ l, ⟪u', mctdhMeanField₁ H A χ m l (φ l)⟫_ℂ
    have hk : ∀ k, Complex.I * ⟪u', dφ k⟫_ℂ = (ρ⁻¹ *ᵥ c) k := by
      intro k
      rw [← inner_smul_right, hS₁ k, inner_sub_right,
        Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hu', sub_zero,
        mctdhForce₁]
      simp [inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, c, ρ, Finset.mul_sum]
    have hinv : ρ *ᵥ (ρ⁻¹ *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hρ₁),
        Matrix.one_mulVec]
    rw [hR, residual, inner_sub_right, inner_smul_right]
    simp only [mctdhTangentVector, inner_add_right]
    rw [state_eq₁ A dφ χ, state_eq₁ A φ χ, map_sum, inner_sum, inner_sum]
    simp only [inner_hartree_state, hu'φ, inner_hartree, ← inner_mctdhMeanField₁, zero_mul,
      mul_zero,
      Finset.sum_const_zero, zero_add, add_zero]
    have h2 : Complex.I * ∑ k, ⟪u', dφ k⟫_ℂ * ⟪singleHole₁ A χ j, singleHole₁ A χ k⟫_ℂ = c j := by
      calc Complex.I * ∑ k, ⟪u', dφ k⟫_ℂ * ⟪singleHole₁ A χ j, singleHole₁ A χ k⟫_ℂ
          = ∑ k, ρ j k * (Complex.I * ⟪u', dφ k⟫_ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [ρ, mctdhDensity₁, Matrix.of_apply]; ring
        _ = (ρ *ᵥ (ρ⁻¹ *ᵥ c)) j := by simp only [hk]; rfl
        _ = c j := by rw [hinv]
    rw [h2, sub_eq_zero]
  -- (c) mode-2 variations
  have hc : ∀ (w : EuclideanSpace ℂ ι₂) l, ⟪hartreeProduct (singleHole₂ A φ l) w, R⟫_ℂ = 0 := by
    intro w l
    set Q := Submodule.span ℂ (Set.range χ)
    have hsplit : w = Q.starProjection w + (w - Q.starProjection w) := by abel
    rw [hsplit, hartree_add, inner_add_left,
      ha' _ (singleHole₂_mem A φ l) _ (Q.starProjection_apply_mem w), zero_add]
    set w' := w - Q.starProjection w
    have hw' : w' ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal w
    have hw'χ : ∀ m, ⟪w', χ m⟫_ℂ = 0 := fun m =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (mem_range_self m)) hw'
    set ρ := mctdhDensity₂ A φ
    set c : Fin n₂ → ℂ := fun m => ∑ p, ⟪w', mctdhMeanField₂ H A φ m p (χ p)⟫_ℂ
    have hk : ∀ m, Complex.I * ⟪w', dχ m⟫_ℂ = (ρ⁻¹ *ᵥ c) m := by
      intro m
      rw [← inner_smul_right, hS₂ m, inner_sub_right,
        Submodule.inner_left_of_mem_orthogonal (Q.starProjection_apply_mem _) hw', sub_zero,
        mctdhForce₂]
      simp [inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, c, ρ, Finset.mul_sum]
    have hinv : ρ *ᵥ (ρ⁻¹ *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hρ₂),
        Matrix.one_mulVec]
    rw [hR, residual, inner_sub_right, inner_smul_right]
    simp only [mctdhTangentVector, inner_add_right]
    rw [state_eq₂ A φ dχ, state_eq₂ A φ χ, map_sum, inner_sum, inner_sum]
    simp only [inner_hartree_state, hw'χ, inner_hartree, ← inner_mctdhMeanField₂, mul_zero,
      Finset.sum_const_zero, zero_add]
    have h2 : Complex.I * ∑ m, ⟪singleHole₂ A φ l, singleHole₂ A φ m⟫_ℂ * ⟪w', dχ m⟫_ℂ = c l := by
      calc Complex.I * ∑ m, ⟪singleHole₂ A φ l, singleHole₂ A φ m⟫_ℂ * ⟪w', dχ m⟫_ℂ
          = ∑ m, ρ l m * (Complex.I * ⟪w', dχ m⟫_ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [ρ, mctdhDensity₂, Matrix.of_apply]; ring
        _ = (ρ *ᵥ (ρ⁻¹ *ᵥ c)) l := by simp only [hk]; rfl
        _ = c l := by rw [hinv]
    rw [h2, sub_eq_zero]
  -- every tangent vector is orthogonal to the residual
  intro w hw
  have hle : mctdhTangentSpace A φ χ ≤ (ℂ ∙ R)ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨eA, eφ, eχ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, mctdhTangentVector,
      inner_add_left, inner_add_left, state_eq₂ A φ eχ, state_eq₁ A eφ χ]
    simp [mctdhState, sum_inner, inner_smul_left, ha, hb, hc]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hw)

/-- **QD-07.6. Projected form.** Under the hypotheses of QD-07.5, the MCTDH velocity is
`δΨ = −i P_T (H Ψ)`, with `P_T` the orthogonal projector onto the MCTDH tangent space. -/
theorem mctdh_eq_projection (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) (dA : Matrix (Fin n₁) (Fin n₂) ℂ)
    (dφ : Fin n₁ → EuclideanSpace ℂ ι₁) (dχ : Fin n₂ → EuclideanSpace ℂ ι₂)
    (hφ : Orthonormal ℂ φ) (hχ : Orthonormal ℂ χ)
    (hρ₁ : (mctdhDensity₁ A χ).det ≠ 0) (hρ₂ : (mctdhDensity₂ A φ).det ≠ 0)
    (hEq : MCTDHEq H A φ χ dA dφ dχ) :
    mctdhTangentVector A φ χ dA dφ dχ =
      -(Complex.I • (mctdhTangentSpace A φ χ).starProjection (H (mctdhState A φ χ))) :=
  (diracFrenkel_iff_eq_projection _ H _ _).1
    (mctdh_diracFrenkel H A φ χ dA dφ dχ hφ hχ hρ₁ hρ₂ hEq)

/-- **QD-07.7. Conservation laws along MCTDH solutions.** Let `A`, `φ`, `χ` be curves on `[a, b]`
with derivatives `A'`, `φ'`, `χ'` within `[a, b]` (entrywise) solving the MCTDH equations at every
`t ∈ [a, b]`, with orthonormal SPFs at `a` and invertible density matrices on `[a, b]`. For
self-adjoint `H`, at every `t ∈ [a, b]` the SPFs are orthonormal, and the norm `‖Ψ(t)‖` and the energy
`⟨Ψ(t)|H|Ψ(t)⟩` equal their values at `a`. -/
theorem mctdh_conservation (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (hH : H.IsSymmetric) {A A' : ℝ → Matrix (Fin n₁) (Fin n₂) ℂ}
    {φ φ' : ℝ → Fin n₁ → EuclideanSpace ℂ ι₁} {χ χ' : ℝ → Fin n₂ → EuclideanSpace ℂ ι₂}
    {a b : ℝ}
    (hA : ∀ t ∈ Icc a b, ∀ j l, HasDerivWithinAt (fun τ => A τ j l) (A' t j l) (Icc a b) t)
    (hφd : ∀ t ∈ Icc a b, ∀ j, HasDerivWithinAt (fun τ => φ τ j) (φ' t j) (Icc a b) t)
    (hχd : ∀ t ∈ Icc a b, ∀ l, HasDerivWithinAt (fun τ => χ τ l) (χ' t l) (Icc a b) t)
    (hφ₀ : Orthonormal ℂ (φ a)) (hχ₀ : Orthonormal ℂ (χ a))
    (hρ₁ : ∀ t ∈ Icc a b, (mctdhDensity₁ (A t) (χ t)).det ≠ 0)
    (hρ₂ : ∀ t ∈ Icc a b, (mctdhDensity₂ (A t) (φ t)).det ≠ 0)
    (hEq : ∀ t ∈ Icc a b, MCTDHEq H (A t) (φ t) (χ t) (A' t) (φ' t) (χ' t)) :
    ∀ t ∈ Icc a b, Orthonormal ℂ (φ t) ∧ Orthonormal ℂ (χ t) ∧
      ‖mctdhState (A t) (φ t) (χ t)‖ = ‖mctdhState (A a) (φ a) (χ a)‖ ∧
      ⟪mctdhState (A t) (φ t) (χ t), H (mctdhState (A t) (φ t) (χ t))⟫_ℂ =
        ⟪mctdhState (A a) (φ a) (χ a), H (mctdhState (A a) (φ a) (χ a))⟫_ℂ := by
  have hONφ : ∀ t ∈ Icc a b, Orthonormal ℂ (φ t) :=
    orthonormal_of_gauge hφd (fun t ht => gauge_of_spfEq₁ (hEq t ht).2.1) hφ₀
  have hONχ : ∀ t ∈ Icc a b, Orthonormal ℂ (χ t) :=
    orthonormal_of_gauge hχd (fun t ht => gauge_of_spfEq₂ (hEq t ht).2.2) hχ₀
  set Ψ : ℝ → EuclideanSpace ℂ (ι₁ × ι₂) := fun τ => mctdhState (A τ) (φ τ) (χ τ) with hΨ
  set v : ℝ → EuclideanSpace ℂ (ι₁ × ι₂) :=
    fun τ => mctdhTangentVector (A τ) (φ τ) (χ τ) (A' τ) (φ' τ) (χ' τ) with hv
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt Ψ (v t) (Icc a b) t := fun t ht =>
    (hasDerivWithinAt_mctdhState (hA t ht) (hφd t ht) (hχd t ht)).1
  have hDF : ∀ t ∈ Icc a b, v t ∈ mctdhTangentSpace (A t) (φ t) (χ t) ∧
      DiracFrenkel ((mctdhTangentSpace (A t) (φ t) (χ t)).restrictScalars ℝ) H (Ψ t) (v t) :=
    fun t ht => mctdh_diracFrenkel H _ _ _ _ _ _ (hONφ t ht) (hONχ t ht) (hρ₁ t ht) (hρ₂ t ht)
      (hEq t ht)
  have hΨT : ∀ t, Ψ t ∈ mctdhTangentSpace (A t) (φ t) (χ t) := fun t =>
    Submodule.subset_span ⟨A t, 0, 0, by
      simp [hΨ, mctdhTangentVector, mctdhState, zero_hartree, hartree_zero]⟩
  -- norm
  have hnorm : ∀ t ∈ Icc a b, ⟪Ψ t, Ψ t⟫_ℂ = ⟪Ψ a, Ψ a⟫_ℂ := by
    refine const_of_hasDerivWithinAt_zero' fun t ht => ?_
    obtain ⟨hm, hDFt⟩ := hDF t ht
    have hstat := ((mcLachlan_tfae (mctdhTangentSpace (A t) (φ t) (χ t)) H hm).out 2 4).2 hDFt
    have hre := re_inner_eq_zero_of_mcLachlanStationary _ hH (hΨT t) hstat
    have h0 : ⟪Ψ t, v t⟫_ℂ + ⟪v t, Ψ t⟫_ℂ = 0 := by
      have hc : ⟪v t, Ψ t⟫_ℂ = (starRingEnd ℂ) ⟪Ψ t, v t⟫_ℂ := (inner_conj_symm _ _).symm
      rw [hc, Complex.add_conj, hre]
      simp
    simpa [h0] using (hd t ht).inner ℂ (hd t ht)
  -- energy
  have hen : ∀ t ∈ Icc a b, ⟪Ψ t, H (Ψ t)⟫_ℂ = ⟪Ψ a, H (Ψ a)⟫_ℂ := by
    refine const_of_hasDerivWithinAt_zero' fun t ht => ?_
    obtain ⟨hm, hDFt⟩ := hDF t ht
    have hact := ((mcLachlan_tfae (mctdhTangentSpace (A t) (φ t) (χ t)) H hm).out 3 4).2 hDFt
    have hre := re_inner_H_eq_zero_of_actionStationary _ H hm hact
    have hHd : HasDerivWithinAt (fun s => H (Ψ s)) (H (v t)) (Icc a b) t := by
      have h := ((LinearMap.toContinuousLinearMap H).restrictScalars ℝ).hasFDerivAt
        |>.comp_hasDerivWithinAt t (hd t ht)
      simp only [ContinuousLinearMap.coe_restrictScalars',
        LinearMap.coe_toContinuousLinearMap'] at h
      exact h
    have h0 : ⟪Ψ t, H (v t)⟫_ℂ + ⟪v t, H (Ψ t)⟫_ℂ = 0 := by
      have hc : ⟪v t, H (Ψ t)⟫_ℂ = (starRingEnd ℂ) ⟪H (Ψ t), v t⟫_ℂ := (inner_conj_symm _ _).symm
      rw [← hH (Ψ t) (v t), hc, Complex.add_conj, hre]
      simp
    simpa [h0] using (hd t ht).inner ℂ hHd
  intro t ht
  refine ⟨hONφ t ht, hONχ t ht, ?_, hen t ht⟩
  have h := hnorm t ht
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Ψ t‖ ^ 2 = ‖Ψ a‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- Every two-mode configuration has instantaneous velocities solving the algebraic MCTDH
equations. This assertion imposes no regularity in time and constructs no trajectory. -/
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

/-- For `H = 1` the mean fields are multiples of the identity: `⟨1⟩⁽¹⁾_{jk} = ρ⁽¹⁾_{jk} · 1` and
`⟨1⟩⁽²⁾_{lm} = ρ⁽²⁾_{lm} · 1`. -/
theorem mctdhMeanField_id {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) :
    (∀ j k (v : EuclideanSpace ℂ ι₁), mctdhMeanField₁ LinearMap.id A χ j k v = mctdhDensity₁ A χ j k • v) ∧
      (∀ l m (v : EuclideanSpace ℂ ι₂), mctdhMeanField₂ LinearMap.id A φ l m v = mctdhDensity₂ A φ l m • v) := by
  constructor
  · intro j k v
    refine ext_inner_left ℂ fun u => ?_
    rw [(inner_mctdhMeanField LinearMap.id A φ χ).1, LinearMap.id_apply, inner_hartree,
      inner_smul_right, mctdhDensity₁, Matrix.of_apply, mul_comm]
  · intro l m v
    refine ext_inner_left ℂ fun u => ?_
    rw [(inner_mctdhMeanField LinearMap.id A φ χ).2, LinearMap.id_apply, inner_hartree,
      inner_smul_right, mctdhDensity₂, Matrix.of_apply]

end Main

end Coelestis.QuantumDynamics
