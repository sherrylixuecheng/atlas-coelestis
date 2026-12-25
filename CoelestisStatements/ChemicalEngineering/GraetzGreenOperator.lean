import CoelestisStatements.ChemicalEngineering.GraetzHilbertSchmidt
import ForMathlib.Analysis.SturmLiouville.Operator

/-!
# CE-10 · The Graetz Green operator on `L²(0,1)`: compact, symmetric, with the modes as eigenvectors

Theory. The radial Graetz problem `(r R')' = −q r (1 − r²) R`, regular at the axis, `R(1) = 0`,
is inverted by the logarithmic kernel `k(r,s) = −log max(r,s)` against the weight
`w(s) = s (1 − s²)` (`graetz_mode_kernel_identity`). Conjugating by `√w` gives the symmetric kernel
`K(r,s) = √w(r) · k(r,s) · √w(s)` acting on the plain space `L²(0,1)`; the map `R ↦ √w · R` is an
isometry from the weighted space onto `L²(0,1)`, so this is the weighted problem in other clothes.

Setting. `HL = L²(0,1)` (Lebesgue measure on `(0,1)`) and its embedding of continuous functions,
both taken from the vendored lean_dft Sturm–Liouville library (`ForMathlib`, Apache-2.0).

Results.
* `graetzSymKernel_continuousOn`: `K` is continuous on the closed square, including the corner
  `(0,0)`, where `|K(r,s)| ≤ |m log m|` with `m = max(r,s)`.
* `graetzOp : HL →L[ℝ] HL`, `f ↦ (r ↦ ∫ K(r,s) f(s) ds)`; `graetzOp_ae` identifies it pointwise.
* `graetzOp_isCompactOperator` (Arzelà–Ascoli: the operator factors through `C([0,1])` and maps
  the unit ball to a bounded equicontinuous family) and `graetzOp_isSymmetric` (Fubini).
* `graetzOp_eigenspaces_dense`: the spectral theorem for compact self-adjoint operators (Mathlib),
  so the eigenvectors of `graetzOp` span a dense subspace of `L²(0,1)`.
* `graetzOp_mode_eigen`, `graetzOp_hasEigenvalue`: for every regular eigenvalue `q`
  (`graetzSeries q 1 = 0`) the function `√w · R_q` is a nonzero eigenvector of `graetzOp`
  with eigenvalue `1/q`.

Not covered here. That every eigenvector of `graetzOp` with nonzero eigenvalue is some `√w · R_q`
(axis uniqueness for the regular singular point) and that `graetzOp` is injective. Together with
`graetzOp_eigenspaces_dense` these give completeness of the Graetz modes.

Proof sketch. Continuity at the corner by squeezing with `x log x → 0`; elsewhere `log max` is
continuous. Operator construction, compactness and symmetry follow the lean_dft `Operator.lean`
pattern with this kernel. The eigen identity is `graetz_mode_kernel_identity` multiplied by `√w(r)`,
using `√w · √w = w` on `[0,1]`.

Catalogue: CE-10 (propositions CE-10.19 – CE-10.23).
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology Metric BoundedContinuousFunction SturmLiouville

/-- The symmetrized Graetz kernel `√w(r) · (−log max(r,s)) · √w(s)`. -/
noncomputable def graetzSymKernel (r s : ℝ) : ℝ :=
  Real.sqrt (graetzRadialWeight r) * graetzLogKernel r s * Real.sqrt (graetzRadialWeight s)

theorem graetzSymKernel_symm (r s : ℝ) : graetzSymKernel r s = graetzSymKernel s r := by
  sorry

/-- **The symmetrized kernel is continuous on the closed unit square.** -/
theorem graetzSymKernel_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => graetzSymKernel p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  sorry

theorem graetzSymKernel_exists_bound :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |graetzSymKernel x y| ≤ C := by
  sorry

theorem graetzSymKernel_aestronglyMeasurable {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y => graetzSymKernel x y) vol01 := by
  sorry

/-- The kernel slice `K(x, ·)` in `L²(0,1)`. -/
noncomputable def graetzKsl (x : Icc (0 : ℝ) 1) : HL :=
  MemLp.toLp (fun y => graetzSymKernel x y)
    (MemLp.of_bound (graetzSymKernel_aestronglyMeasurable x.2)
      (Classical.choose graetzSymKernel_exists_bound)
      ((ae_mem_Icc).mono fun y hy => by
        rw [Real.norm_eq_abs]
        exact (Classical.choose_spec graetzSymKernel_exists_bound).2 x x.2 y hy))

theorem graetzKsl_continuous : Continuous graetzKsl := by
  sorry

theorem graetzKsl_norm_le : ∃ C, 0 ≤ C ∧ ∀ x : Icc (0 : ℝ) 1, ‖graetzKsl x‖ ≤ C := by
  sorry

/-- `f ↦ (x ↦ ⟪K(x,·), f⟫)` into bounded continuous functions on `[0,1]`. -/
noncomputable def graetzBop : HL →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => inner ℝ (graetzKsl x) f, graetzKsl_continuous.inner continuous_const⟩
      map_add' := fun f g => by ext x; simp [inner_add_right]
      map_smul' := fun r f => by ext x; simp [inner_smul_right] }
    (Classical.choose graetzKsl_norm_le) fun f => by
      have hC := Classical.choose_spec graetzKsl_norm_le
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hC.1 (norm_nonneg f))).2 fun x => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC.2 x) (norm_nonneg _))

/-- **The Graetz Green operator on `L²(0,1)`** (symmetrized kernel). -/
noncomputable def graetzOp : HL →L[ℝ] HL := Jop.comp graetzBop

/-- The operator acts by integration against the symmetrized kernel. -/
theorem graetzOp_ae (f : HL) :
    (graetzOp f : ℝ → ℝ) =ᵐ[vol01] fun x => ∫ y, graetzSymKernel x y * f y ∂vol01 := by
  sorry

/-- **The Graetz Green operator is compact** (Arzelà–Ascoli). -/
theorem graetzOp_isCompactOperator : IsCompactOperator graetzOp := by
  sorry

/-- **The Graetz Green operator is symmetric** (Fubini and `K(r,s) = K(s,r)`). -/
theorem graetzOp_symm (f g : HL) : inner ℝ (graetzOp f) g = inner ℝ f (graetzOp g) := by
  sorry

theorem graetzOp_isSymmetric : (graetzOp : HL →ₗ[ℝ] HL).IsSymmetric := by
  sorry

/-- **Spectral theorem for the Graetz operator**: its eigenspaces span a dense subspace
of `L²(0,1)` (trivial orthogonal complement). -/
theorem graetzOp_eigenspaces_dense :
    (⨆ μ, Module.End.eigenspace (graetzOp : Module.End ℝ HL) μ)ᗮ = ⊥ := by
  sorry

/-! ### The regular modes are eigenvectors -/

theorem graetzSymMode_memLp (q : ℝ) :
    MemLp (fun r => Real.sqrt (graetzRadialWeight r) * graetzMode q r) 2 vol01 := by
  sorry

/-- The symmetrized mode `√w · R_q` in `L²(0,1)`. -/
noncomputable def graetzSymMode (q : ℝ) : HL := (graetzSymMode_memLp q).toLp

/-- **Each regular mode is an eigenvector**: `graetzOp (√w R_q) = (1/q) • √w R_q`. -/
theorem graetzOp_mode_eigen (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    graetzOp (graetzSymMode q) = (1 / q) • graetzSymMode q := by
  sorry

/-- The symmetrized mode is nonzero: `⟪√w R_q, √w R_q⟫ = ∫₀¹ w R_q² > 0`. -/
theorem graetzSymMode_ne_zero (q : ℝ) : graetzSymMode q ≠ 0 := by
  sorry

/-- **Every regular Graetz eigenvalue `q` gives the eigenvalue `1/q` of `graetzOp`.** -/
theorem graetzOp_hasEigenvalue (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    Module.End.HasEigenvalue (graetzOp : Module.End ℝ HL) (1 / q) := by
  sorry

end Coelestis.ChemicalEngineering
