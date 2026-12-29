import Coelestis.GeneralRelativity.NullCutVariableGraphAreaAssembly
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# GR-27 · Smooth fixed-level cuts from a transverse generator clock

A smooth clock on a regular null generator family defines a cut at a fixed
level. A nonzero time derivative makes the scalar right derivative invertible.
The implicit function theorem constructs a local C¹ hit-time branch, and
strict monotonicity identifies it with the specified hit on that generator.
Differentiating the level equation gives the hit-time derivative.

Applied to the ambient clock composed with the generator family, this
supplies the differentiable cut time in the existing graph pullback area
comparison. Coverage of the level, nonnegative hit time, and transversality
are hypotheses. This is a one-chart classical comparison with a prescribed
label measure. Global event-horizon construction, joins, and image-area
identification require additional geometry.

Hawking, *Black Holes in General Relativity*, Commun. Math. Phys. 25 (1972),
152–166, §2, doi:10.1007/BF01877517, provides the event-horizon context.

Catalogue id: GR-27.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix Lightlike Set
open scoped Topology ContDiff

namespace Coelestis.GeneralRelativity

/-- For a strictly monotone smooth clock, a supplied fixed-level hit function
is C¹ if the crossings are transverse. -/
theorem null_cut_fixed_clock_hit_contDiff {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] (clock : L × ℝ → ℝ)
    (hClock : ContDiff ℝ 1 clock) (b : ℝ) (hit : L → ℝ)
    (hStrict : ∀ y, StrictMono (fun s => clock (y, s)))
    (hHit : ∀ y, clock (y, hit y) = b)
    (hTransverse : ∀ y, fderiv ℝ clock (y, hit y) (0, 1) ≠ 0) :
    ContDiff ℝ 1 hit := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  let p := (y, hit y)
  let d := fderiv ℝ clock p (0, 1)
  let A : ℝ →L[ℝ] ℝ := fderiv ℝ clock p ∘L ContinuousLinearMap.inr ℝ L ℝ
  let e : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ d (hTransverse y)).toContinuousLinearEquiv
  have hInv : A.IsInvertible := by
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro s
    change d * s = fderiv ℝ clock p (0, s)
    rw [show ((0 : L), s) = s • ((0 : L), (1 : ℝ)) by simp,
      ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  have hAt : ContDiffAt ℝ 1 clock p := hClock.contDiffAt
  have hOne : (1 : ℕ∞ω) ≠ 0 := by decide
  let branch := hAt.implicitFunction hOne hInv
  have hBranch : ContDiffAt ℝ 1 branch y := hAt.contDiffAt_implicitFunction hOne hInv
  apply hBranch.congr_of_eventuallyEq
  filter_upwards [hAt.eventually_apply_implicitFunction hOne hInv] with z hz
  change clock (z, branch z) = clock (y, hit y) at hz
  exact (hStrict z).injective ((hHit z).trans ((hHit y).symm.trans hz.symm))

/-- The differential of the hit time is the negative label differential of
the clock divided by its affine-time derivative. -/
theorem null_cut_fixed_clock_hit_fderiv {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] (clock : L × ℝ → ℝ)
    (hClock : ContDiff ℝ 1 clock) (b : ℝ) (hit : L → ℝ)
    (hStrict : ∀ y, StrictMono (fun s => clock (y, s)))
    (hHit : ∀ y, clock (y, hit y) = b)
    (hTransverse : ∀ y, fderiv ℝ clock (y, hit y) (0, 1) ≠ 0) (y u : L) :
    fderiv ℝ hit y u =
      -fderiv ℝ clock (y, hit y) (u, 0) / fderiv ℝ clock (y, hit y) (0, 1) := by
  have hSmooth := null_cut_fixed_clock_hit_contDiff clock hClock b hit hStrict hHit hTransverse
  have hGraph : HasFDerivAt (fun z => (z, hit z))
      ((ContinuousLinearMap.id ℝ L).prod (fderiv ℝ hit y)) y :=
    (hasFDerivAt_id y).prodMk ((hSmooth.differentiable one_ne_zero y).hasFDerivAt)
  have hDeriv := (hClock.differentiable one_ne_zero (y, hit y)).hasFDerivAt.comp y hGraph
  have hConst : fderiv ℝ (fun z => clock (z, hit z)) y = 0 := by
    simp only [show (fun z => clock (z, hit z)) = fun _ => b from funext hHit,
      fderiv_fun_const, Pi.zero_apply]
  have hCLM : (fderiv ℝ clock (y, hit y)).comp
      ((ContinuousLinearMap.id ℝ L).prod (fderiv ℝ hit y)) = 0 := hDeriv.fderiv.symm.trans hConst
  have hZero := congrArg (fun D : L →L[ℝ] ℝ => D u) hCLM
  change fderiv ℝ clock (y, hit y) (u, fderiv ℝ hit y u) = 0 at hZero
  have hSplit :
      (u, fderiv ℝ hit y u) = (u, 0) + (fderiv ℝ hit y u) • ((0, 1) : L × ℝ) := by
    apply Prod.ext <;> simp
  rw [hSplit, map_add, map_smul, smul_eq_mul] at hZero
  exact (eq_div_iff (hTransverse y)).2 (by linarith)

/-- Actual cut area is nondecreasing from the first cut to a later fixed
ambient-clock level. Transversality gives smoothness of the hit time. -/
theorem null_cut_graph_area_le_of_fixed_clock {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    [MeasurableSpace (ι → ℝ)] (μ : Measure (ι → ℝ))
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (hF : ContDiff ℝ 2 F)
    (clock : (Fin n → ℝ) → ℝ) (hClock : ContDiff ℝ 1 clock)
    (b : ℝ) (t : (ι → ℝ) → ℝ)
    (hStrict : ∀ y, StrictMono (fun s => clock (F (y, s))))
    (hHit : ∀ y, clock (F (y, t y)) = b)
    (hTransverse : ∀ y, fderiv ℝ clock (F (y, t y)) (v (F (y, t y))) ≠ 0)
    (hLater : ∀ y, 0 ≤ t y)
    (hFU : ∀ y s, 0 ≤ s → F (y, s) ∈ U)
    (hFlow : ∀ y s, 0 ≤ s → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (hTangent : ∀ y s, 0 ≤ s → v (F (y, s)) ≠ 0)
    (hRotationFree : ∀ y s, 0 ≤ s → rotation g v (F (y, s)) = 0)
    (hNullEnergy : ∀ y s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (F (y, s)) * v (F (y, s)) a * v (F (y, s)) b)
    (hScreenNull : ∀ y A,
      v (F (y, 0)) ⬝ᵥ (g (F (y, 0)) *ᵥ fderiv ℝ F (y, 0) (Pi.single A 1, 0)) = 0)
    (hFirstPositive : ∀ y,
      0 < ((generatorScreenJacobian F (y, 0))ᵀ * g (F (y, 0)) *
        generatorScreenJacobian F (y, 0)).det)
    (hFirstArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric g (fun z => F (z, 0)) y).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric g (fun z => F (z, t z)) y).det) μ) :
    (∫ y, Real.sqrt (nullCutGraphMetric g (fun z => F (z, 0)) y).det ∂μ) ≤
      ∫ y, Real.sqrt (nullCutGraphMetric g (fun z => F (z, t z)) y).det ∂μ := by
  have hFone : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hFdiff := hFone.differentiable one_ne_zero
  have hClockDiff := hClock.differentiable one_ne_zero
  have hTime (y : ι → ℝ) : fderiv ℝ F (y, t y) (0, 1) = v (F (y, t y)) := by
    have hPath : HasDerivAt (fun r : ℝ => (y, r)) (0, 1) (t y) :=
      (hasDerivAt_const (t y) y).prodMk (hasDerivAt_id (t y))
    exact ((hFdiff (y, t y)).hasFDerivAt.comp_hasDerivAt (t y) hPath).unique
      (hFlow y (t y) (hLater y))
  have hNormal (y : ι → ℝ) : fderiv ℝ (clock ∘ F) (y, t y) (0, 1) ≠ 0 := by
    rw [fderiv_comp (y, t y) (hClockDiff _) (hFdiff _)]
    change fderiv ℝ clock (F (y, t y)) (fderiv ℝ F (y, t y) (0, 1)) ≠ 0
    rw [hTime]
    exact hTransverse y
  have ht := null_cut_fixed_clock_hit_contDiff (clock ∘ F) (hClock.comp hFone)
    b t hStrict hHit hNormal
  exact null_cut_graph_area_le_of_generator_family hgL hv hgeo hnull hn hDim μ F hF t
    (ht.differentiable one_ne_zero) hLater hFU hFlow hTangent hRotationFree hNullEnergy
    hScreenNull hFirstPositive hFirstArea hLaterArea

end Coelestis.GeneralRelativity
