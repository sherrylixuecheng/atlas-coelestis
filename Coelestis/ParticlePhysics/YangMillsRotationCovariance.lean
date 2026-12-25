import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CoelestisShared.ParticlePhysics.RotationL2

set_option autoImplicit false

/-!
# PP-13: rotation covariance of the sector operator `-D² - e` on a `C² ∩ L²` core

Eighth step of the PP-13 derivation chain. It addresses the frame-covariance input at the level of
the differential operator: the rotation unitary of `L²(ℝⁿ)` intertwines `-D² - e` for a constant
field `F` with `-D² - e` for its rotation `QᵀFQ` on `C²` vectors. This is an intertwining on a core,
not a unitary equivalence of self-adjoint operators, and it is not linked to the heat trace
`sectorHeatTrace`, whose rotation invariance is proved separately from the field invariants.

* **The operator.** For a constant real field `F` on `ℝⁿ` the Fock–Schwinger gauge
  `A_ν(x) = -½ Σ_μ F_νμ x_μ` (`fockSchwingerPotential`) has field strength
  `∂_μ A_ν - ∂_ν A_μ = F_μν` when `F` is antisymmetric (`fockSchwinger_fieldStrength`). The
  covariant derivative is `D_v ψ = ∂_v ψ + i ⟨A, v⟩ ψ` (`ymCovDeriv`) and the sector operator is
  `-Σ_μ D_μ D_μ - e` (`covLaplacian`), acting on functions `ℝⁿ → ℂ`.
* **First-order covariance.** For orthogonal `Q`, `D^{QᵀFQ}_v (ψ ∘ Q) = (D^F_{Qv} ψ) ∘ Q` for every
  function `ψ` (`covDeriv_rotation`).
* **Second-order covariance.** For `C²` functions `D_v D_w ψ` is bilinear in `(v, w)`, and the sum
  over the rotated orthonormal frame equals the sum over the standard one, so
  `(-D² - e)_{QᵀFQ} (ψ ∘ Q) = ((-D² - e)_F ψ) ∘ Q` (`covLaplacian_rotation`); `ψ ∘ Q` is again
  `C²` (`contDiff_comp_rotation`).
* **The unitary.** An orthogonal rotation preserves Lebesgue measure
  (`rotation_measurePreserving`), so `(Uψ)(x) = ψ(Qx)` is a linear isometry equivalence of
  `L²(ℝⁿ)` with inverse the rotation by `Qᵀ` (`rotationL2`, `rotationL2_coeFn`,
  `rotation_comp_rotation`). `rotationL2` and the two lemmas it embeds live in
  `CoelestisShared.ParticlePhysics.RotationL2`, one copy for both trees. For each `C²` function
  `ψ` with `ψ, (-D² - e)_F ψ ∈ L²`, `U` carries `ψ` and `(-D² - e)_F ψ` to `ψ ∘ Q` and
  `(-D² - e)_{QᵀFQ}(ψ ∘ Q)`, both again in `L²`
  (`covLaplacian_rotation_intertwines_L2`).

Setting: flat Euclidean `ℝⁿ` (`Fin n → ℝ`) with Lebesgue measure, a constant field, Fock–Schwinger
gauge, natural units. Not covered: unitary equivalence of operators (no closures, domains or
self-adjointness are formalized; the intertwining is proved vector by vector on `C² ∩ L²`, and
that `U` maps this set onto the corresponding set for `QᵀFQ` is not stated as a theorem); other
gauges (gauge covariance is a separate statement); the heat semigroup of a closure, and any link
between `covLaplacian` or `rotationL2` and `sectorHeatTrace` or `torusEigenvalue`.
-/

namespace Coelestis.ParticlePhysics

open Matrix MeasureTheory

variable {n : ℕ}

/-- Fock–Schwinger gauge potential of a constant field `F`: `A_ν(x) = -½ Σ_μ F_νμ x_μ`. -/
noncomputable def fockSchwingerPotential (F : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  (-(1 / 2 : ℝ)) • (F *ᵥ x)

/-- Covariant derivative along `v` in the Fock–Schwinger gauge:
  `D_v ψ(x) = ∂_v ψ(x) + i ⟨A(x), v⟩ ψ(x)`. -/
noncomputable def ymCovDeriv (F : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  fun x => fderiv ℝ ψ x v + Complex.I * ((fockSchwingerPotential F x ⬝ᵥ v : ℝ) : ℂ) * ψ x

/-- The sector operator `-D² - e` (covariant Laplacian of the constant field `F`, shifted by the
  constant spin coupling `e`), acting on functions `ℝⁿ → ℂ`. -/
noncomputable def covLaplacian (F : Matrix (Fin n) (Fin n) ℝ) (e : ℝ) (ψ : (Fin n → ℝ) → ℂ) :
    (Fin n → ℝ) → ℂ :=
  fun x => -(∑ μ, ymCovDeriv F (Pi.single μ 1) (ymCovDeriv F (Pi.single μ 1) ψ) x) - (e : ℂ) * ψ x

/-- The rotation `x ↦ Qx` of `ℝⁿ` for an orthogonal matrix `Q`, as a continuous linear
  equivalence with inverse `x ↦ Qᵀx`. -/
noncomputable def rotationCLE (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.ofLinearMap Q.mulVecLin Qᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, mul_eq_one_comm.mp hQ, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hQ, Matrix.mulVecLin_one])).toContinuousLinearEquiv

theorem rotationCLE_apply (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (x : Fin n → ℝ) :
    rotationCLE Q hQ x = Q *ᵥ x := rfl

/-- **Field strength of the gauge.** For antisymmetric `F`, the Fock–Schwinger potential has
  `∂_μ A_ν - ∂_ν A_μ = F_μν`. -/
theorem fockSchwinger_fieldStrength (F : Matrix (Fin n) (Fin n) ℝ) (hAnti : Fᵀ = -F)
    (x : Fin n → ℝ) (μ ν : Fin n) :
    fderiv ℝ (fun y => fockSchwingerPotential F y ν) x (Pi.single μ 1) -
      fderiv ℝ (fun y => fockSchwingerPotential F y μ) x (Pi.single ν 1) = F μ ν := by
  have hLin : ∀ ρ : Fin n, HasFDerivAt (fun y => fockSchwingerPotential F y ρ)
      ((ContinuousLinearMap.proj ρ).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' ((-(1 / 2 : ℝ)) • F)))) x := by
    intro ρ
    have h := ((ContinuousLinearMap.proj ρ).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' ((-(1 / 2 : ℝ)) • F)))).hasFDerivAt
      (x := x)
    convert h using 1
    funext y
    simp [fockSchwingerPotential]
  rw [(hLin ν).fderiv, (hLin μ).fderiv]
  have hT : F ν μ = -F μ ν := by
    have := congrFun (congrFun hAnti μ) ν
    simpa using this
  simp [hT]
  ring

private lemma potential_rotation (F Q : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) :
    fockSchwingerPotential (Qᵀ * F * Q) x ⬝ᵥ v = fockSchwingerPotential F (Q *ᵥ x) ⬝ᵥ (Q *ᵥ v) := by
  simp only [fockSchwingerPotential, smul_dotProduct]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec]

/-- **First-order covariance** (no regularity needed): the covariant derivative of the rotated
  field acting on the rotated function is the rotated covariant derivative along the rotated
  direction, `D^{QᵀFQ}_v (ψ ∘ Q) = (D^F_{Qv} ψ) ∘ Q`. -/
theorem covDeriv_rotation (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (v : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) :
    ymCovDeriv (Qᵀ * F * Q) v (fun x => ψ (Q *ᵥ x)) = fun x => ymCovDeriv F (Q *ᵥ v) ψ (Q *ᵥ x) := by
  funext x
  have hComp : (fun x => ψ (Q *ᵥ x)) = ψ ∘ rotationCLE Q hQ := rfl
  have hD : fderiv ℝ (fun x => ψ (Q *ᵥ x)) x v = fderiv ℝ ψ (Q *ᵥ x) (Q *ᵥ v) := by
    rw [hComp, (rotationCLE Q hQ).comp_right_fderiv]
    rfl
  simp only [ymCovDeriv]
  rw [hD, potential_rotation]

/-- The derivative of a sum of finitely many differentiable functions, in one direction. -/
private lemma fderiv_finsetSum_apply {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (g : ι → (Fin n → ℝ) → ℂ) (x v : Fin n → ℝ) (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    fderiv ℝ (fun y => ∑ i ∈ s, c i * g i y) x v = ∑ i ∈ s, c i * fderiv ℝ (g i) x v := by
  have h : HasFDerivAt (fun y => ∑ i ∈ s, c i * g i y)
      (∑ i ∈ s, c i • fderiv ℝ (g i) x) x := by
    have := HasFDerivAt.fun_sum (u := s) (A := fun i y => c i * g i y)
      (A' := fun i => c i • fderiv ℝ (g i) x) fun i hi => ((hg i hi).hasFDerivAt.const_smul (c i))
    simpa [smul_eq_mul] using this
  rw [h.fderiv]
  simp

/-- Linearity of `D_v ψ` in the direction `v`, for any function. -/
private lemma covDeriv_linear (F : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    ymCovDeriv F v ψ x = ∑ α, (v α : ℂ) * ymCovDeriv F (Pi.single α 1) ψ x := by
  have hv : v = ∑ α, v α • (Pi.single α 1 : Fin n → ℝ) := by
    funext β; simp [Finset.sum_apply, Pi.single_apply]
  simp only [ymCovDeriv]
  conv_lhs => rw [hv]
  rw [map_sum, dotProduct_sum]
  simp only [map_smul, dotProduct_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Complex.real_smul]
  ring

private lemma contDiff_potential_dot (F : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun x => ((fockSchwingerPotential F x ⬝ᵥ v : ℝ) : ℂ)) := by
  simp only [fockSchwingerPotential, dotProduct, mulVec, Pi.smul_apply, smul_eq_mul]
  have h : ContDiff ℝ ⊤ (fun x : Fin n → ℝ => ∑ ρ, (-(1 / 2) * ∑ μ, F ρ μ * x μ) * v ρ) := by
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp h

/-- A `C²` function has `C¹` covariant derivatives. -/
private lemma contDiff_covDeriv (F : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (ymCovDeriv F v ψ) := by
  have h1 : ContDiff ℝ 1 (fun x => fderiv ℝ ψ x v) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : ContDiff ℝ 1 (fun x => Complex.I * ((fockSchwingerPotential F x ⬝ᵥ v : ℝ) : ℂ) * ψ x) :=
    (contDiff_const.mul ((contDiff_potential_dot F v).of_le le_top)).mul (hψ.of_le (by norm_num))
  exact h1.add h2

/-- `D_u` is additive over finite sums of differentiable functions. -/
private lemma covDeriv_finsetSum (F : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (c : Fin n → ℂ)
    (g : Fin n → (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    ymCovDeriv F u (fun y => ∑ i, c i * g i y) x = ∑ i, c i * ymCovDeriv F u (g i) x := by
  simp only [ymCovDeriv]
  rw [fderiv_finsetSum_apply _ _ _ x _ fun i _ => hg i, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Bilinearity of `D_v D_w ψ` in `(v, w)` for `C²` functions. -/
private lemma covDeriv_covDeriv_bilinear (F : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) (x : Fin n → ℝ) :
    ymCovDeriv F v (ymCovDeriv F w ψ) x = ∑ α, ∑ β, (v α : ℂ) * (w β : ℂ) *
      ymCovDeriv F (Pi.single α 1) (ymCovDeriv F (Pi.single β 1) ψ) x := by
  have hw : ymCovDeriv F w ψ = fun y => ∑ β, (w β : ℂ) * ymCovDeriv F (Pi.single β 1) ψ y :=
    funext fun y => covDeriv_linear F w ψ y
  rw [covDeriv_linear F v]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hw, covDeriv_finsetSum F _ _ _ x fun β =>
    ((contDiff_covDeriv F _ ψ hψ).differentiable one_ne_zero) x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- **Covariance of the sector operator** on `C²` functions: rotating the field by `Q` and the
  function by `Q` intertwines the operators, `(-D² - e)_{QᵀFQ} (ψ ∘ Q) = ((-D² - e)_F ψ) ∘ Q`. -/
theorem covLaplacian_rotation (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (e : ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) :
    covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x)) = fun x => covLaplacian F e ψ (Q *ᵥ x) := by
  funext x
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hTwo : ∀ μ, ymCovDeriv (Qᵀ * F * Q) (Pi.single μ 1)
      (ymCovDeriv (Qᵀ * F * Q) (Pi.single μ 1) fun x => ψ (Q *ᵥ x)) x =
      ymCovDeriv F (Q *ᵥ Pi.single μ 1) (ymCovDeriv F (Q *ᵥ Pi.single μ 1) ψ) (Q *ᵥ x) := by
    intro μ
    rw [covDeriv_rotation F Q hQ, covDeriv_rotation F Q hQ (Pi.single μ 1)
      (ymCovDeriv F (Q *ᵥ Pi.single μ 1) ψ)]
  have hOrth : ∀ α β, ∑ μ, ((Q α μ : ℝ) : ℂ) * ((Q β μ : ℝ) : ℂ) = if α = β then 1 else 0 := by
    intro α β
    have h := congrFun (congrFun hQQ α) β
    rw [Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply, Matrix.one_apply] at h
    have h' : ((∑ μ, Q α μ * Q β μ : ℝ) : ℂ) = ((if α = β then 1 else 0 : ℝ) : ℂ) := by rw [h]
    push_cast at h'
    rw [h']
    split_ifs <;> simp
  set y := Q *ᵥ x
  have hSum : ∑ μ, ymCovDeriv F (Q *ᵥ Pi.single μ 1) (ymCovDeriv F (Q *ᵥ Pi.single μ 1) ψ) y =
      ∑ α, ymCovDeriv F (Pi.single α 1) (ymCovDeriv F (Pi.single α 1) ψ) y := by
    calc ∑ μ, ymCovDeriv F (Q *ᵥ Pi.single μ 1) (ymCovDeriv F (Q *ᵥ Pi.single μ 1) ψ) y
        = ∑ μ, ∑ α, ∑ β, ((Q α μ : ℝ) : ℂ) * ((Q β μ : ℝ) : ℂ) *
            ymCovDeriv F (Pi.single α 1) (ymCovDeriv F (Pi.single β 1) ψ) y := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [covDeriv_covDeriv_bilinear F _ _ ψ hψ, Matrix.mulVec_single_one]
          rfl
      _ = ∑ α, ∑ β, (∑ μ, ((Q α μ : ℝ) : ℂ) * ((Q β μ : ℝ) : ℂ)) *
            ymCovDeriv F (Pi.single α 1) (ymCovDeriv F (Pi.single β 1) ψ) y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = ∑ α, ymCovDeriv F (Pi.single α 1) (ymCovDeriv F (Pi.single α 1) ψ) y := by
          simp only [hOrth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
  simp only [covLaplacian, hTwo, hSum, y]

/-- The `C²` core is carried onto itself: `ψ ∘ Q` is `C²` whenever `ψ` is. -/
theorem contDiff_comp_rotation (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (fun x => ψ (Q *ᵥ x)) :=
  hψ.comp (rotationCLE Q hQ).contDiff

theorem rotationL2_coeFn (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (g : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    rotationL2 Q hQ g =ᵐ[volume] fun x => g (Q *ᵥ x) :=
  Lp.coeFn_compMeasurePreserving g (rotation_measurePreserving Q hQ)

/-- **The rotation unitary intertwines the sector operators on a `C² ∩ L²` vector.** For one
  `C²` function `ψ` with `ψ, (-D² - e)_F ψ ∈ L²`, the functions `ψ ∘ Q` and
  `(-D² - e)_{QᵀFQ}(ψ ∘ Q)` are in `L²`, and the unitary `U` of the rotation carries the `L²`
  classes of `ψ` and `(-D² - e)_F ψ` to theirs: `U (-D² - e)_F ψ = (-D² - e)_{QᵀFQ} U ψ`. This is
  an intertwining on a core, not a unitary equivalence of operators: no closure or
  self-adjointness is involved. -/
theorem covLaplacian_rotation_intertwines_L2 (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (e : ℝ) (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) (hψL2 : MemLp ψ 2 volume)
    (hΔL2 : MemLp (covLaplacian F e ψ) 2 volume) :
    ∃ (hψL2' : MemLp (fun x => ψ (Q *ᵥ x)) 2 volume)
      (hΔL2' : MemLp (covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x))) 2 volume),
      rotationL2 Q hQ (hψL2.toLp ψ) = hψL2'.toLp _ ∧
      rotationL2 Q hQ (hΔL2.toLp _) = hΔL2'.toLp _ := by
  have hMP := rotation_measurePreserving Q hQ
  have hψ' : MemLp (fun x => ψ (Q *ᵥ x)) 2 volume := hψL2.comp_measurePreserving hMP
  have hΔ' : MemLp (covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x))) 2 volume := by
    rw [covLaplacian_rotation F Q hQ e ψ hψ]
    exact hΔL2.comp_measurePreserving hMP
  refine ⟨hψ', hΔ', ?_, ?_⟩
  · refine Lp.ext ((rotationL2_coeFn Q hQ _).trans ?_)
    refine ((hMP.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hψL2))).trans ?_
    exact (MemLp.coeFn_toLp hψ').symm
  · refine Lp.ext ((rotationL2_coeFn Q hQ _).trans ?_)
    refine ((hMP.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hΔL2))).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp hΔ').symm
    rw [covLaplacian_rotation F Q hQ e ψ hψ]
    rfl

end Coelestis.ParticlePhysics
