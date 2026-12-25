import Coelestis.ParticlePhysics.AxialAnomalyTorusL2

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
  simp [funTensor]

/-- Over a field, the product realization of a tensor product of function spaces is
injective. -/
theorem funTensor_injective (f : M →ₗ[ℂ] (α → ℂ)) (g : N →ₗ[ℂ] (β → ℂ))
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (funTensor f g) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Free.chooseBasis ℂ N
  set c := TensorProduct.equivFinsuppOfBasisRight b t with hc
  have ht' : t = c.sum fun i m => m ⊗ₜ b i := by
    rw [hc, ← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
  have hval : ∀ a y, (c.sum fun i m => f m a * g (b i) y) = 0 := by
    intro a y
    have h := congrFun ht (a, y)
    rw [ht', map_finsuppSum] at h
    simpa [Finsupp.sum, Finset.sum_apply, funTensor_tmul] using h
  have hcoef : ∀ i a, f (c i) a = 0 := by
    intro i a
    let l := c.mapRange (fun m => f m a) (by simp)
    have hl : Finsupp.linearCombination ℂ b l = 0 := by
      apply hg
      rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum,
        Finsupp.sum_mapRange_index (by simp)]
      funext y
      simpa [Finsupp.sum, Finset.sum_apply, map_smul] using hval a y
    have h := congrArg (fun l : _ →₀ ℂ => l i)
      ((linearIndependent_iff.mp b.linearIndependent) l hl)
    simpa [l] using h
  have hc0 : c = 0 := by
    ext i
    exact hf (by rw [Finsupp.coe_zero, Pi.zero_apply, map_zero]; exact funext (hcoef i))
  rw [ht', hc0, Finsupp.sum_zero_index]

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
  intro ψ φ h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · funext x y
    exact congrFun h (0, x, y)
  · funext x y
    exact congrFun h (1, x, y)

/-- `spinorFun` on `TorusL2`. -/
def l2SpinorFun (K Lx Ly : ℝ) : TorusL2 K Lx Ly →ₗ[ℂ] (Fin 2 × ℝ × ℝ → ℂ) := spinorFun K Lx Ly

/-- The first-plane chirality `s_i = (1, −1)`. -/
def chiralSign (i : Fin 2) : ℂ := ![1, -1] i

theorem spinorFun_dirac (ψ : TorusSpinor K Lx Ly) (i : Fin 2) (x y : ℝ) :
    spinorFun K Lx Ly (smoothDirac K Lx Ly ψ) (i, x, y) =
      torusDirac K ![(ψ.1 : ℝ → ℝ → ℂ), ψ.2] i x y :=
  congrFun (congrFun (congrFun (smoothDirac_eq_torusDirac ψ) i) x) y

theorem spinorFun_chirality (ψ : TorusSpinor K Lx Ly) (i : Fin 2) (x y : ℝ) :
    spinorFun K Lx Ly (smoothChirality K Lx Ly ψ) (i, x, y) =
      chiralSign i * spinorFun K Lx Ly ψ (i, x, y) := by
  fin_cases i
  · show (ψ.1 : ℝ → ℝ → ℂ) x y = 1 * (ψ.1 : ℝ → ℝ → ℂ) x y
    ring
  · show (-(ψ.2 : ℝ → ℝ → ℂ)) x y = -1 * (ψ.2 : ℝ → ℝ → ℂ) x y
    simp

theorem l2SpinorFun_dirac (ψ : TorusL2 K Lx Ly) (i : Fin 2) (x y : ℝ) :
    l2SpinorFun K Lx Ly (l2Dirac K Lx Ly ψ) (i, x, y) =
      torusDirac K (fun j a b => l2SpinorFun K Lx Ly ψ (j, a, b)) i x y :=
  spinorFun_dirac ψ i x y

theorem l2SpinorFun_chirality (ψ : TorusL2 K Lx Ly) (i : Fin 2) (x y : ℝ) :
    l2SpinorFun K Lx Ly (l2Chirality K Lx Ly ψ) (i, x, y) =
      chiralSign i * l2SpinorFun K Lx Ly ψ (i, x, y) :=
  spinorFun_chirality ψ i x y

theorem differentiable_spinorFun (ψ : TorusSpinor K Lx Ly) (i : Fin 2) :
    Differentiable ℝ (Function.uncurry fun x y => spinorFun K Lx Ly ψ (i, x, y)) := by
  fin_cases i
  · exact (torusSmooth_le ψ.1.2).1.differentiable one_ne_zero
  · exact (torusSmooth_le ψ.2.2).1.differentiable one_ne_zero

end Fields

/-! ## The planar Dirac operator on products and sums -/

section DiracLinear

variable {K : ℝ}

theorem torusDirac_mul_const (c : ℂ) (f : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (fun i a b => f i a b * c) = fun i a b => torusDirac K f i a b * c := by
  have hu : ∀ j, Function.uncurry (fun a b => f j a b * c) = c • Function.uncurry (f j) :=
    fun j => by funext ⟨a, b⟩; show f j a b * c = c * f j a b; ring
  funext i a b
  simp only [torusDirac, momentumX, momentumY, partialX, partialY, hu, fderiv_const_smul_field,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem torusDirac_const_mul (c : ℂ) (f : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (fun i a b => c * f i a b) = fun i a b => c * torusDirac K f i a b := by
  have h := torusDirac_mul_const (K := K) c f
  simp only [mul_comm c] at h ⊢
  exact h

theorem torusDirac_add {f g : Fin 2 → ℝ → ℝ → ℂ}
    (hf : ∀ j, Differentiable ℝ (Function.uncurry (f j)))
    (hg : ∀ j, Differentiable ℝ (Function.uncurry (g j))) :
    torusDirac K (fun i a b => f i a b + g i a b) =
      fun i a b => torusDirac K f i a b + torusDirac K g i a b := by
  have hu : ∀ j, Function.uncurry (fun a b => f j a b + g j a b) =
      Function.uncurry (f j) + Function.uncurry (g j) := fun j => rfl
  funext i a b
  simp only [torusDirac, momentumX, momentumY, partialX, partialY, hu,
    fderiv_add (hf _ (a, b)) (hg _ (a, b)), FunLike.coe_add, Pi.add_apply, Fin.sum_univ_two]
  ring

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
theorem t4Field_injective : Function.Injective (t4Field K₁ L₀ L₁ K₂ L₂ L₃) :=
  funTensor_injective _ _ spinorFun_injective spinorFun_injective

private theorem t4Field_intertwine_aux (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    (∀ q₂ i, Differentiable ℝ (Function.uncurry fun a b =>
        t4Field K₁ L₀ L₁ K₂ L₂ L₃ w ((i, a, b), q₂))) ∧
      (∀ q₁ j, Differentiable ℝ (Function.uncurry fun c d =>
        t4Field K₁ L₀ L₁ K₂ L₂ L₃ w (q₁, (j, c, d)))) ∧
      t4Field K₁ L₀ L₁ K₂ L₂ L₃
          (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) w) =
        dirac4Field K₁ K₂ (t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    have hR : t4Field K₁ L₀ L₁ K₂ L₂ L₃ (u ⊗ₜ v) =
        fun p => spinorFun K₁ L₀ L₁ u p.1 * spinorFun K₂ L₂ L₃ v p.2 :=
      funTensor_tmul _ _ u v
    refine ⟨fun q₂ i => ?_, fun q₁ j => ?_, ?_⟩
    · rw [hR]
      exact (differentiable_spinorFun u i).mul_const (spinorFun K₂ L₂ L₃ v q₂)
    · rw [hR]
      exact (differentiable_spinorFun v j).const_mul (spinorFun K₁ L₀ L₁ u q₁)
    · have hD : dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (u ⊗ₜ v) =
          (l2Dirac K₁ L₀ L₁ u) ⊗ₜ[ℂ] v + (l2Chirality K₁ L₀ L₁ u) ⊗ₜ[ℂ]
            (l2Dirac K₂ L₂ L₃ v) := by
        simp only [dirac4, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_eq_id, LinearMap.id_apply]
      rw [hD, map_add]
      simp only [t4Field, funTensor_tmul]
      funext ⟨⟨i, x₀, x₁⟩, ⟨j, x₂, x₃⟩⟩
      simp only [dirac4Field, Pi.add_apply]
      rw [torusDirac_mul_const, torusDirac_const_mul]
      simp only [l2SpinorFun_dirac, l2SpinorFun_chirality]
      ring
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨a₁, b₁, e₁⟩ := h₁
    obtain ⟨a₂, b₂, e₂⟩ := h₂
    refine ⟨fun q₂ i => ?_, fun q₁ j => ?_, ?_⟩
    · rw [map_add]
      exact (a₁ q₂ i).add (a₂ q₂ i)
    · rw [map_add]
      exact (b₁ q₁ j).add (b₂ q₁ j)
    · rw [map_add, map_add, e₁, e₂, map_add]
      funext q
      simp only [dirac4Field, Pi.add_apply]
      rw [torusDirac_add (fun i => a₁ q.2 i) (fun i => a₂ q.2 i),
        torusDirac_add (fun j => b₁ q.1 j) (fun j => b₂ q.1 j)]
      ring

/-- **`D̸₄` is the four-dimensional Dirac differential operator** on the realized fields:
`t4Field (D̸₄ w) = dirac4Field (t4Field w)`. -/
theorem t4Field_dirac4 (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    t4Field K₁ L₀ L₁ K₂ L₂ L₃
        (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) w) =
      dirac4Field K₁ K₂ (t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) :=
  (t4Field_intertwine_aux w).2.2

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
  obtain ⟨hker, hdim, -, -⟩ :=
    torus_four_dim_all_zero_modes hK₁ hK₂ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂
  refine ⟨fun w => ?_, ?_⟩
  · rw [← t4Field_dirac4, ← hker, LinearMap.mem_ker]
    constructor
    · intro h
      exact t4Field_injective (by rw [h, map_zero])
    · intro h
      rw [h, map_zero]
  · rw [← (Submodule.equivMapOfInjective _ t4Field_injective _).finrank_eq, ← hker, hdim]

end FourDim

end

end Coelestis.ParticlePhysics
