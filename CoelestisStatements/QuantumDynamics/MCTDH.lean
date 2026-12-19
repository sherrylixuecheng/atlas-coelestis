import CoelestisStatements.QuantumDynamics.DiracFrenkel

/-!
# QD-07 · The MCTDH equations of motion (two modes) (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumDynamics/MCTDH.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QD-07
(propositions QD-07.1–QD-07.7).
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

/-- The inner product between two Hartree products factors into the two mode overlaps. -/
theorem inner_hartree (u u' : EuclideanSpace ℂ ι₁) (w w' : EuclideanSpace ℂ ι₂) :
    ⟪hartreeProduct u w, hartreeProduct u' w'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪w, w'⟫_ℂ := by
  sorry

end Defs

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
  sorry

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
        ⟪hartreeProduct (singleHole₂ A φ l) u, H (hartreeProduct (singleHole₂ A φ m) v)⟫_ℂ) := by
  sorry

/-- **QD-07.3. The SPF equations imply the gauge condition.** If the SPF velocities satisfy the SPF
equations, then `⟨φ_j|φ̇_k⟩ = 0` and `⟨χ_l|χ̇_m⟩ = 0` for all indices. -/
theorem mctdh_gauge {H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂)}
    {A : Matrix (Fin n₁) (Fin n₂) ℂ} {φ dφ : Fin n₁ → EuclideanSpace ℂ ι₁}
    {χ dχ : Fin n₂ → EuclideanSpace ℂ ι₂} (h₁ : MCTDHSPFEq₁ H A φ χ dφ)
    (h₂ : MCTDHSPFEq₂ H A φ χ dχ) :
    (∀ j k, ⟪φ j, dφ k⟫_ℂ = 0) ∧ (∀ l m, ⟪χ l, dχ m⟫_ℂ = 0) := by
  sorry

/-- **QD-07.4. The gauge condition preserves orthonormality.** If single-particle functions
`φ_j(t)` (in any complex inner product space) have derivatives `φ'_j(t)` within `[a, b]`, satisfy the
gauge condition `⟨φ_j|φ'_k⟩ = 0` on `[a, b]` and are orthonormal at `a`, they are orthonormal at
every `t ∈ [a, b]`. -/
theorem orthonormal_of_gauge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    {φ φ' : ℝ → Fin n → V} {a b : ℝ}
    (hφ : ∀ t ∈ Icc a b, ∀ j, HasDerivWithinAt (fun τ => φ τ j) (φ' t j) (Icc a b) t)
    (hgauge : ∀ t ∈ Icc a b, ∀ j k, ⟪φ t j, φ' t k⟫_ℂ = 0) (h0 : Orthonormal ℂ (φ a)) :
    ∀ t ∈ Icc a b, Orthonormal ℂ (φ t) := by
  sorry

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
  sorry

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
      -(Complex.I • (mctdhTangentSpace A φ χ).starProjection (H (mctdhState A φ χ))) := by
  sorry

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
  sorry

/-- Every two-mode configuration has instantaneous velocities solving the algebraic MCTDH
equations. This assertion imposes no regularity in time and constructs no trajectory. -/
theorem exists_mctdhEq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n₁ n₂ : ℕ}
    (H : EuclideanSpace ℂ (ι₁ × ι₂) →ₗ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) : ∃ dA dφ dχ, MCTDHEq H A φ χ dA dφ dχ := by
  sorry

/-- For `H = 1` the mean fields are multiples of the identity: `⟨1⟩⁽¹⁾_{jk} = ρ⁽¹⁾_{jk} · 1` and
`⟨1⟩⁽²⁾_{lm} = ρ⁽²⁾_{lm} · 1`. -/
theorem mctdhMeanField_id {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℂ) (φ : Fin n₁ → EuclideanSpace ℂ ι₁)
    (χ : Fin n₂ → EuclideanSpace ℂ ι₂) :
    (∀ j k (v : EuclideanSpace ℂ ι₁), mctdhMeanField₁ LinearMap.id A χ j k v = mctdhDensity₁ A χ j k • v) ∧
      (∀ l m (v : EuclideanSpace ℂ ι₂), mctdhMeanField₂ LinearMap.id A φ l m v = mctdhDensity₂ A φ l m • v) := by
  sorry

end Coelestis.QuantumDynamics
