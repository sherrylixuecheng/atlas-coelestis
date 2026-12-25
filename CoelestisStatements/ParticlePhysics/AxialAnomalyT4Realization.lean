import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2

/-!
# Realizing the two-plane tensor product as spinor fields on `T⁴` (PP-10)

Theory: the algebraic tensor product of the two smooth magnetic-torus spinor spaces is a space
of four-component spinor fields on `ℝ⁴` with the magnetic boundary conditions in each plane.
On it, `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` is the four-dimensional Euclidean Dirac differential operator.

Setting.
* A field is `Ψ((i, x₀, x₁), (j, x₂, x₃))`, with spinor indices `i, j ∈ {0, 1}` and chirality
  `+` at index `0`.
* `t4Field` sends `u ⊗ v` to the product field `u_i(x₀, x₁) v_j(x₂, x₃)`.
* `dirac4Field K₁ K₂` is the four-dimensional Dirac operator in the Kronecker basis
  `γ_μ ⊗ 1` (`μ = 0, 1`) and `γ⁵ ⊗ γ_ν` (`ν = 2, 3`):
  `(D̸₄Ψ)_{ij} = (D̸^{(1)}Ψ_{·j})_i + s_i (D̸^{(2)}Ψ_{i·})_j`, with `s = (1, −1)` the first-plane
  chirality.
  * `D̸^{(1)} = σ₁(−i∂₀) + σ₂(−i∂₁ − K₁x₀)` acts on `(x₀, x₁)` and the first index.
  * `D̸^{(2)}` is the same operator in `(x₂, x₃)` with `K₂`.
  * Partial derivatives are taken along coordinate lines (`partialX`, `partialY`).

Results.
* `funTensor_injective`: for injective linear maps of vector spaces into function spaces, the
  product map `M ⊗ N → functions on α × β` is injective. The proof uses a basis of `N` and its
  linear independence.
* `t4Field_injective`: `t4Field` is injective, so the algebraic tensor product is identified with
  its image, the space of finite sums of product fields.
* `t4Field_dirac4`: `t4Field ∘ D̸₄ = dirac4Field ∘ t4Field`, so on that image `D̸₄` is the
  differential operator.
* `t4_field_zero_modes`: a finite sum of product fields solves `dirac4Field Ψ = 0` iff it is a sum
  of products of planar zero modes. These solutions form a space of dimension `N₁N₂`.

Not covered: fields on `T⁴` that are not finite sums of products. Reaching them needs the
`L²(T⁴)` closure; see `AxialAnomalyTorusL2`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex TensorProduct

noncomputable section

/-! ## Tensor products of function spaces -/

section FunTensor

variable {M N α β : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- `m ⊗ n ↦ ((a, b) ↦ f m a · g n b)`. -/
def funTensor (f : M →ₗ[ℂ] (α → ℂ)) (g : N →ₗ[ℂ] (β → ℂ)) : M ⊗[ℂ] N →ₗ[ℂ] (α × β → ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun m n p => f m p.1 * g n p.2)
    (fun m₁ m₂ n => by funext p; simp only [map_add, Pi.add_apply, add_mul])
    (fun c m n => by funext p; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun m n₁ n₂ => by funext p; simp only [map_add, Pi.add_apply, mul_add])
    (fun c m n => by funext p; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring))

theorem funTensor_tmul (f : M →ₗ[ℂ] (α → ℂ)) (g : N →ₗ[ℂ] (β → ℂ)) (m : M) (n : N) :
    funTensor f g (m ⊗ₜ n) = fun p => f m p.1 * g n p.2 := by
  sorry

/-- Over a field, the product realization of a tensor product of function spaces is
injective. -/
theorem funTensor_injective (f : M →ₗ[ℂ] (α → ℂ)) (g : N →ₗ[ℂ] (β → ℂ))
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (funTensor f g) := by
  sorry

end FunTensor

/-! ## Spinor fields -/

section Fields

variable {K Lx Ly : ℝ}

/-- A smooth torus spinor as a function of `(i, x, y)`. -/
def spinorFun (K Lx Ly : ℝ) : TorusSpinor K Lx Ly →ₗ[ℂ] (Fin 2 × ℝ × ℝ → ℂ) where
  toFun ψ q := ![(ψ.1 : ℝ → ℝ → ℂ), ψ.2] q.1 q.2.1 q.2.2
  map_add' ψ φ := by
    funext ⟨i, x, y⟩
    fin_cases i <;> rfl
  map_smul' c ψ := by
    funext ⟨i, x, y⟩
    fin_cases i <;> rfl

theorem spinorFun_injective : Function.Injective (spinorFun K Lx Ly) := by
  sorry

/-- `spinorFun` on `TorusL2`. -/
def l2SpinorFun (K Lx Ly : ℝ) : TorusL2 K Lx Ly →ₗ[ℂ] (Fin 2 × ℝ × ℝ → ℂ) := spinorFun K Lx Ly

/-- The first-plane chirality `s_i = (1, −1)`. -/
def chiralSign (i : Fin 2) : ℂ := ![1, -1] i

theorem spinorFun_dirac (ψ : TorusSpinor K Lx Ly) (i : Fin 2) (x y : ℝ) :
    spinorFun K Lx Ly (smoothDirac K Lx Ly ψ) (i, x, y) =
      torusDirac K ![(ψ.1 : ℝ → ℝ → ℂ), ψ.2] i x y := by
  sorry

theorem spinorFun_chirality (ψ : TorusSpinor K Lx Ly) (i : Fin 2) (x y : ℝ) :
    spinorFun K Lx Ly (smoothChirality K Lx Ly ψ) (i, x, y) =
      chiralSign i * spinorFun K Lx Ly ψ (i, x, y) := by
  sorry

theorem l2SpinorFun_dirac (ψ : TorusL2 K Lx Ly) (i : Fin 2) (x y : ℝ) :
    l2SpinorFun K Lx Ly (l2Dirac K Lx Ly ψ) (i, x, y) =
      torusDirac K (fun j a b => l2SpinorFun K Lx Ly ψ (j, a, b)) i x y := by
  sorry

theorem l2SpinorFun_chirality (ψ : TorusL2 K Lx Ly) (i : Fin 2) (x y : ℝ) :
    l2SpinorFun K Lx Ly (l2Chirality K Lx Ly ψ) (i, x, y) =
      chiralSign i * l2SpinorFun K Lx Ly ψ (i, x, y) := by
  sorry

theorem differentiable_spinorFun (ψ : TorusSpinor K Lx Ly) (i : Fin 2) :
    Differentiable ℝ (Function.uncurry fun x y => spinorFun K Lx Ly ψ (i, x, y)) := by
  sorry

end Fields

/-! ## The planar Dirac operator on products and sums -/

section DiracLinear

variable {K : ℝ}

theorem torusDirac_mul_const (c : ℂ) (f : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (fun i a b => f i a b * c) = fun i a b => torusDirac K f i a b * c := by
  sorry

theorem torusDirac_const_mul (c : ℂ) (f : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (fun i a b => c * f i a b) = fun i a b => c * torusDirac K f i a b := by
  sorry

theorem torusDirac_add {f g : Fin 2 → ℝ → ℝ → ℂ}
    (hf : ∀ j, Differentiable ℝ (Function.uncurry (f j)))
    (hg : ∀ j, Differentiable ℝ (Function.uncurry (g j))) :
    torusDirac K (fun i a b => f i a b + g i a b) =
      fun i a b => torusDirac K f i a b + torusDirac K g i a b := by
  sorry

end DiracLinear

/-! ## Four-dimensional fields and the four-dimensional Dirac operator -/

section FourDim

/-- Four-component spinor fields on `ℝ⁴`: `Ψ((i, x₀, x₁), (j, x₂, x₃))`. -/
abbrev Field4 := (Fin 2 × ℝ × ℝ) × (Fin 2 × ℝ × ℝ) → ℂ

/-- The four-dimensional Euclidean Dirac operator in the Kronecker basis:
`(D̸₄Ψ)_{ij} = (D̸^{(1)}Ψ_{·j})_i + s_i (D̸^{(2)}Ψ_{i·})_j`. -/
def dirac4Field (K₁ K₂ : ℝ) (Ψ : Field4) : Field4 := fun q =>
  torusDirac K₁ (fun i a b => Ψ ((i, a, b), q.2)) q.1.1 q.1.2.1 q.1.2.2 +
    chiralSign q.1.1 * torusDirac K₂ (fun j c d => Ψ (q.1, (j, c, d))) q.2.1 q.2.2.1 q.2.2.2

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ}

/-- Realization of `TorusL2 ⊗ TorusL2` as spinor fields on `ℝ⁴`:
`u ⊗ v ↦ u_i(x₀, x₁) v_j(x₂, x₃)`. -/
def t4Field (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ) :
    TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃ →ₗ[ℂ] Field4 :=
  funTensor (l2SpinorFun K₁ L₀ L₁) (l2SpinorFun K₂ L₂ L₃)

/-- **The realization is injective**: the algebraic tensor product is identified with the space
of finite sums of product fields on `ℝ⁴`. -/
theorem t4Field_injective : Function.Injective (t4Field K₁ L₀ L₁ K₂ L₂ L₃) := by
  sorry

/-- **`D̸₄` is the four-dimensional Dirac differential operator** on the realized fields:
`t4Field (D̸₄ w) = dirac4Field (t4Field w)`. -/
theorem t4Field_dirac4 (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    t4Field K₁ L₀ L₁ K₂ L₂ L₃
        (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) w) =
      dirac4Field K₁ K₂ (t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) := by
  sorry

set_option synthInstance.maxHeartbeats 400000 in
/-- **Zero modes of the four-dimensional Dirac equation on `T² × T²`.** A finite sum of product
fields `Ψ = t4Field w` solves `D̸₄Ψ = 0` iff `w` is a sum of products of planar zero modes;
these solutions form an `N₁N₂`-dimensional space of fields. -/
theorem t4_field_zero_modes [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    (∀ w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃,
        dirac4Field K₁ K₂ (t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) = 0 ↔
          w ∈ productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)) ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
        (t4Field K₁ L₀ L₁ K₂ L₂ L₃)) = N₁ * N₂ := by
  sorry

end FourDim

end

end Coelestis.ParticlePhysics

