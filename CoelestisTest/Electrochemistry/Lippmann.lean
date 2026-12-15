import Coelestis.Electrochemistry.Lippmann
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for EC-19 · Lippmann electrocapillary equation

Model: an ideally polarizable interface with one adsorbing species (`κ = Unit`) whose surface
excess energy is that of a parallel-plate double layer of constant capacitance `C > 0` per area,
`U(S, A, (q, n)) = T₀ S + γ₀ A + μ₀ n + q² / (2 C A)` on the open set `A > 0`.

1. **The hypotheses can hold together** (Lippmann's equation is not vacuous): `U` is extensive and
   differentiable on `{A > 0}`, and the path `e ↦ (S₀, 1, (C e, n₀))` (unit area, charge `C e`)
   has, at every potential `e`, temperature `T₀`, chemical potential `μ₀`, electrode potential
   `e` and interfacial tension `γ₀ - C e² / 2`; so every hypothesis of `lippmann_equation` holds.
2. **Known answers**: the intensive variables of the model are `E = q / (C A)` and
   `γ = γ₀ - q² / (2 C A²)`; `lippmann_equation` then gives `dγ/dE = -C e = -σ_M`; and with
   `C = 0.2 F m⁻²` (20 μF cm⁻², typical of mercury) a potential `0.5 V` away from the potential of
   zero charge lowers `γ` by `0.025 J m⁻² = 25 mN m⁻¹` (EC-19.6).
-/

namespace Coelestis.Electrochemistry.Test

open Filter ChemPaperLib.Thermodynamics.GibbsDuhem
open scoped Topology

/-- Surface excess energy of a constant-capacitance double layer with one adsorbed species. -/
noncomputable def capU (T₀ γ₀ μ₀ C : ℝ) (y : State (Option Unit)) : ℝ :=
  T₀ * y.1 + γ₀ * y.2.1 + μ₀ * y.2.2 (some ()) + (y.2.2 none) ^ 2 / (2 * C * y.2.1)

/-- States of positive area. -/
def posArea : Set (State (Option Unit)) := {y | 0 < y.2.1}

theorem capU_extensive (T₀ γ₀ μ₀ C : ℝ) (hC : 0 < C) :
    ExtensiveOn (capU T₀ γ₀ μ₀ C) posArea where
  isOpen := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  smul_mem := fun y hy a ha => by
    have hy' : 0 < y.2.1 := hy
    show 0 < (a • y).2.1
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    positivity
  map_smul := fun y hy a ha => by
    have hy' : 0 < y.2.1 := hy
    simp only [capU, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have : y.2.1 ≠ 0 := hy'.ne'
    field_simp

theorem capU_hasFDerivAt (T₀ γ₀ μ₀ C : ℝ) (hC : 0 < C) (y : State (Option Unit))
    (hy : 0 < y.2.1) :
    HasFDerivAt (capU T₀ γ₀ μ₀ C)
      (T₀ • ContinuousLinearMap.fst ℝ ℝ _ +
        (γ₀ - (y.2.2 none) ^ 2 / (2 * C * y.2.1 ^ 2)) •
          ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)) +
        μ₀ • ((ContinuousLinearMap.proj (some ())).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))) +
        (y.2.2 none / (C * y.2.1)) • ((ContinuousLinearMap.proj none).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))) y := by
  have hA : y.2.1 ≠ 0 := hy.ne'
  have hC' : C ≠ 0 := hC.ne'
  let pS : State (Option Unit) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let pA : State (Option Unit) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let pn : State (Option Unit) →L[ℝ] ℝ := (ContinuousLinearMap.proj (some ())).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let pq : State (Option Unit) →L[ℝ] ℝ := (ContinuousLinearMap.proj none).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hq2 : HasFDerivAt (fun z : State (Option Unit) => (pq z) ^ 2) ((2 * pq y) • pq) y := by
    simpa using (pq.hasFDerivAt.pow 2)
  have hden : HasFDerivAt (fun z : State (Option Unit) => 2 * C * pA z) ((2 * C) • pA) y := by
    simpa using pA.hasFDerivAt.const_mul (2 * C)
  have hden0 : 2 * C * pA y ≠ 0 := by
    have : pA y = y.2.1 := rfl
    rw [this]; positivity
  have hinv := (hasFDerivAt_inv hden0).comp y hden
  have hdiv := hq2.mul hinv
  have hlin := (((pS.hasFDerivAt (x := y)).const_mul T₀).add ((pA.hasFDerivAt (x := y)).const_mul γ₀)).add
    ((pn.hasFDerivAt (x := y)).const_mul μ₀)
  have h := hlin.add hdiv
  convert h using 1
  · ext z; simp [capU, pS, pA, pn, pq, div_eq_mul_inv]
  · ext w
    · simp [pS, pA, pn, pq]
    · simp [pS, pA, pn, pq]
      field_simp
      ring
    · simp [pS, pA, pn, pq]
      field_simp

/-- Test 2a (known answer): the intensive variables of the constant-capacitance model are
`T = T₀`, `-γ = -(γ₀ - q² / (2 C A²))`, `E = q / (C A)` and `μ = μ₀`. -/
theorem capU_intensive (T₀ γ₀ μ₀ C : ℝ) (hC : 0 < C) (y : State (Option Unit))
    (hy : 0 < y.2.1) :
    intensiveVariables (capU T₀ γ₀ μ₀ C) y =
      (T₀, -(γ₀ - (y.2.2 none) ^ 2 / (2 * C * y.2.1 ^ 2)),
        fun o => o.elim (y.2.2 none / (C * y.2.1)) (fun _ => μ₀)) := by
  rw [intensiveVariables, (capU_hasFDerivAt T₀ γ₀ μ₀ C hC y hy).fderiv]
  ext o
  · simp
  · simp
  · rcases o with _ | ⟨⟩ <;> simp

/-- The equilibrium path at unit area: charge `C e` at electrode potential `e`. -/
def capPath (C S₀ n₀ : ℝ) (e : ℝ) : State (Option Unit) :=
  (S₀, 1, fun o => o.elim (C * e) (fun _ => n₀))

/-- The interfacial tension along the path. -/
noncomputable def capGamma (γ₀ C : ℝ) (e : ℝ) : ℝ := γ₀ - C / 2 * e ^ 2

theorem capPath_hasDerivAt (C S₀ n₀ e : ℝ) :
    HasDerivAt (capPath C S₀ n₀) ((0 : ℝ), (0 : ℝ), fun o => o.elim C (fun _ => 0)) e := by
  refine (hasDerivAt_const e S₀).prodMk ((hasDerivAt_const e (1 : ℝ)).prodMk ?_)
  rw [hasDerivAt_pi]
  intro o
  rcases o with _ | ⟨⟩
  · simpa using (hasDerivAt_id' e).const_mul C
  · simpa using hasDerivAt_const e n₀

theorem capPath_intensive (T₀ γ₀ μ₀ C S₀ n₀ : ℝ) (hC : 0 < C) (e : ℝ) :
    intensiveVariables (capU T₀ γ₀ μ₀ C) (capPath C S₀ n₀ e) =
      (T₀, -capGamma γ₀ C e, fun o => o.elim e (fun _ => μ₀)) := by
  rw [capU_intensive T₀ γ₀ μ₀ C hC _ (by simp [capPath])]
  have hC' : C ≠ 0 := hC.ne'
  ext o
  · rfl
  · simp only [capPath, capGamma, Option.elim]
    field_simp
  · rcases o with _ | ⟨⟩
    · simp only [capPath, Option.elim]
      field_simp
    · rfl

/-- Test 1: every hypothesis of `lippmann_equation` holds for the constant-capacitance model,
so the statement is not vacuous. -/
example (T₀ γ₀ μ₀ C S₀ n₀ E : ℝ) (hC : 0 < C) :
    ∃ (U : State (Option Unit) → ℝ) (D : Set (State (Option Unit)))
      (x : ℝ → State (Option Unit)) (γ : ℝ → ℝ) (v : State (Option Unit)),
      ExtensiveOn U D ∧ DifferentiableOn ℝ U D ∧ x E ∈ D ∧ 0 < (x E).2.1 ∧
      HasDerivAt x v E ∧ DifferentiableAt ℝ γ E ∧
      ∀ᶠ e in 𝓝 E, intensiveVariables U (x e) = (T₀, -γ e, fun o => o.elim e (fun _ => μ₀)) := by
  refine ⟨capU T₀ γ₀ μ₀ C, posArea, capPath C S₀ n₀, capGamma γ₀ C, _,
    capU_extensive T₀ γ₀ μ₀ C hC, ?_, by simp [posArea, capPath], by simp [capPath],
    capPath_hasDerivAt C S₀ n₀ E, ?_, Eventually.of_forall (capPath_intensive T₀ γ₀ μ₀ C S₀ n₀ hC)⟩
  · intro y hy
    exact (capU_hasFDerivAt T₀ γ₀ μ₀ C hC y hy).differentiableAt.differentiableWithinAt
  · unfold capGamma
    fun_prop

/-- Test 2b (known answer): Lippmann's equation for the model gives `dγ/dE = -C e`, the metal
charge density `σ_M = q / A = C e` with a minus sign. -/
example (T₀ γ₀ μ₀ C S₀ n₀ E : ℝ) (hC : 0 < C) :
    HasDerivAt (capGamma γ₀ C) (-(C * E)) E := by
  have h := lippmann_equation (capU_extensive T₀ γ₀ μ₀ C hC)
    (fun y hy => (capU_hasFDerivAt T₀ γ₀ μ₀ C hC y hy).differentiableAt.differentiableWithinAt)
    (x := capPath C S₀ n₀) (γ := capGamma γ₀ C) (μ₀ := fun _ => μ₀) (E := E)
    (by simp [posArea, capPath]) (by simp [capPath]) (capPath_hasDerivAt C S₀ n₀ E)
    (by unfold capGamma; fun_prop)
    (Eventually.of_forall (capPath_intensive T₀ γ₀ μ₀ C S₀ n₀ hC))
  simpa [capPath] using h

/-- Test 2c (known answer, EC-19.6): with `C = 0.2 F m⁻²` and `σ_M = C (E - E_pzc)`, the tension
`0.5 V` from the potential of zero charge is `0.025 J m⁻²` below its electrocapillary maximum. -/
example (γ : ℝ → ℝ) (Epzc : ℝ) (hLip : ∀ e, HasDerivAt γ (-((1 / 5 : ℝ) * (e - Epzc))) e) :
    γ (Epzc + 1 / 2) = γ Epzc - 1 / 40 := by
  rw [(parabolic_electrocapillary hLip).1 (Epzc + 1 / 2)]
  norm_num

/-- Test 2d: the potential of zero charge of the model (`E = 0`) is its electrocapillary maximum,
as EC-19.5 predicts from `C > 0`. -/
example (γ₀ C : ℝ) (hC : 0 < C) : IsLocalMax (capGamma γ₀ C) 0 := by
  refine pzc_isLocalMax (σ := fun e => C * e) (C := C) (Eventually.of_forall fun e => ?_)
    (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul C) hC (by simp)
  unfold capGamma
  convert ((hasDerivAt_id' e).pow 2).const_mul (C / 2) |>.const_sub γ₀ using 1
  ring

end Coelestis.Electrochemistry.Test
