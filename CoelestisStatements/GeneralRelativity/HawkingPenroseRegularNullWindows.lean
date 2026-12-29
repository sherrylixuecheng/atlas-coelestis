import CoelestisStatements.GeneralRelativity.HawkingPenroseIntrinsicScreen
import CoelestisStatements.GeneralRelativity.HawkingPenroseTransverse

/-!
# GR-14 · Closed-piece focusing witnesses on actual Lorentzian windows

Zero extension preserves the regularity of the explicit trapezoid-plus-bump
screen witness, admitting the two endpoints as additional breaks. On a
geodesic defined on all of `ℝ`, translate one parallel frame and its actual
tidal matrix to each window. The resulting witness has negative screen
index and meets the closed-piece regularity required for the fixed-endpoint
proper-time variation.

The global geodesic and parallel frame are inputs. Continuity, symmetry,
trace convergence and nonzero curvature somewhere are stated for the
actual tidal coefficients. The theorem establishes the strict-deficit
premise of compact-window extraction for such a candidate. Construction
of a compact family of candidates and of finite-window maximizers remains
an independent geometric step.

Written by GPT-6.2 Sol medium, using the GR-45 focusing estimate by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative Matrix
open scoped Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

/-- Every sufficiently long window carries a negative-index variation with
scalar components `C¹` on the closed pieces. -/
theorem vec_indexForm_neg_of_generic_long_closed_pieces
    {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hK : Continuous K) (hSymm : ∀ t, (K t)ᵀ = K t)
    (hConvergence : ∀ t, 0 ≤ trace (K t)) (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a₀ c₀, a₀ < c₀ ∧ ∀ a c, a ≤ a₀ → c₀ ≤ c → ∃ η η' : ℝ → Fin d → ℝ,
      VecAdmissibleVariation a c η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => η t i) a c) ∧
      vecIndexForm K a c η η' < 0 := by
  sorry

section Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {d : ℕ}

variable (γ : ℝ → M) (Y : Fin d → ∀ t, TangentSpace I (γ t))

local notation "tidal" => (fun t : ℝ ↦ (fun i j ↦
  -pseudoInner ℝ (cov.tidalMap (γ t) (TotalSpace.snd (velocity I γ t)) (Y j t)) (Y i t) :
  Matrix (Fin d) (Fin d) ℝ))

/-- A single global parallel frame gives the intrinsic time-separation
obstruction on all sufficiently long windows of the geodesic. -/
theorem hawking_penrose_eventually_length_lt_timeSeparation_of_parallel_screen
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : cov.IsGeodesicOn γ univ) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (hFuture : ∀ t, (velocity I γ t).2 ∈ o.coneStructure.cone (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ univ (Y i))
    (hGram : ∀ t i j, pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0)
    (hScreen : ∀ t i, pseudoInner ℝ (Y i t) (velocity I γ t).2 = 0)
    (hK : Continuous tidal) (hSymm : ∀ t, (tidal t)ᵀ = tidal t)
    (hConvergence : ∀ t, 0 ≤ trace (tidal t)) (hGeneric : ∃ t₀, tidal t₀ ≠ 0)
    (lo hi : ℕ → ℝ) (hLo : Tendsto lo atTop atBot) (hHi : Tendsto hi atTop atTop) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (lorentzianLength I (fun t : ℝ ↦ γ (lo j + t)) 0 (hi j - lo j)) <
        o.timeSeparation (γ (lo j)) (γ (hi j)) := by
  sorry

end Lorentzian

end Coelestis.GeneralRelativity
