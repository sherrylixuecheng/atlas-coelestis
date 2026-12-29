import CoelestisStatements.GeneralRelativity.HawkingPenroseNullScreen
import CoelestisStatements.GeneralRelativity.HawkingPenroseWindowLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Horismos
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HypersurfaceSeparation
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalLength

/-!
# GR-14 · Intrinsic time-separation obstruction for null windows

For a future null normal, a positive submanifold index direction makes the time
separation from the immersed source positive. For a maximizing window one must
instead keep both endpoints fixed. The prescribed-start variation with a
constant starting curve does this for a positive intrinsic fixed-endpoint index
direction. A future null segment then has strictly smaller proper time than a
timelike competitor between its endpoints.

The long-window result transfers the negative screen index direction produced
by the generic focusing argument to a positive intrinsic index direction
(the vendor uses the opposite metric signature). The identification of these
two index forms is an explicit premise. Constructing the parallel screen
frame, deriving the screen coefficients from the curvature, and constructing
the compact family and finite-window maximizing witnesses remain separate steps.
Given those witnesses, the compact-window argument applies directly to actual
proper times and time separations, including infinite separation.

The variation and time-separation APIs come from Matteo Cipollina and
contributors, or4nge19/pseudo-riemannian, Apache-2.0, pinned at
751b4067a720b412fc74e26d6fbdbc46fa408045.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative Matrix
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- A positive submanifold index direction along a future null normal gives
positive separation from the actual immersed source. -/
theorem hawking_penrose_timeSeparationFrom_pos_of_null_normal_index
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
    {ι : N → M} {p : N} {k : TangentSpace I (ι p)} {γ : ℝ → M} {b : ℝ}
    (h : IsIsometricImmersion J I 2 ι) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ Icc 0 b, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ (Icc 0 b)) (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (V : ∀ t, TangentSpace I (γ t)) (u : TangentSpace J p)
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (velocityWithin I γ (Icc 0 b) t).2 = 0)
    (hpos : 0 < h.submanifoldIndexForm cov p k γ 0 b u u V V) :
    0 < o.timeSeparationFrom (range ι) (γ b) := by
  sorry

/-- A positive fixed-endpoint index direction precludes proper-time
maximality for a future causal geodesic between the original endpoints. -/
theorem hawking_penrose_length_lt_timeSeparation_of_fixed_index
    {γ : ℝ → M} {b : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ Icc 0 b, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hFuture : (velocityWithin I γ (Icc 0 b) 0).2 ∈ o.coneStructure.cone (γ 0))
    (V : ∀ t, TangentSpace I (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : V 0 = 0) (hvb : V b = 0)
    (hperp : ∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (velocityWithin I γ (Icc 0 b) t).2 = 0)
    (hpos : 0 < cov.indexForm γ 0 b V V) :
    ENNReal.ofReal (lorentzianLength I γ 0 b) < o.timeSeparation (γ 0) (γ b) := by
  sorry

section ExpandingWindows

variable (line : ℝ → M) (lo hi : ℕ → ℝ)

local notation "winLength[" j "]" => (hi j - lo j)
local notation "winCurve[" j "]" => (fun t : ℝ ↦ line (lo j + t))
local notation "winInterval[" j "]" => Icc (0 : ℝ) (winLength[j])
local notation "winVelocity[" j "," t "]" => TotalSpace.snd (velocityWithin I (winCurve[j]) (winInterval[j]) t)

/-- For an actual geodesic, identifying the screen and intrinsic fixed-endpoint
index forms gives a strict proper-time deficit on all sufficiently long windows. -/
theorem hawking_penrose_eventually_length_lt_timeSeparation_of_screen_index
    {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hLo : Tendsto lo atTop atBot) (hHi : Tendsto hi atTop atTop)
    (hInterior : ∀ j, lo j < hi j → ∀ t ∈ winInterval[j], I.IsInteriorPoint (winCurve[j] t))
    (hGeodesic : ∀ j, lo j < hi j → cov.IsGeodesicOn (winCurve[j]) (winInterval[j]))
    (hFuture : ∀ j, lo j < hi j → winVelocity[j, 0] ∈ o.coneStructure.cone (line (lo j + 0)))
    (hK : Continuous K) (hSymm : ∀ t, (K t)ᵀ = K t)
    (hConvergence : ∀ t, 0 ≤ trace (K t)) (hGeneric : ∃ t₀, K t₀ ≠ 0)
    (hRealize : ∀ j, lo j < hi j → ∀ η η' : ℝ → Fin d → ℝ,
      VecAdmissibleVariation (lo j) (hi j) η η' →
      ∃ V : ∀ t, TangentSpace I (winCurve[j] t),
        IsPiecewiseContMDiffOn I.tangent 1
          (fun t ↦ (⟨winCurve[j] t, V t⟩ : TangentBundle I M)) 0 (winLength[j]) ∧
        V 0 = 0 ∧ V (winLength[j]) = 0 ∧
        (∀ t ∈ winInterval[j], pseudoInner ℝ (V t) (winVelocity[j, t]) = 0) ∧
        cov.indexForm (winCurve[j]) 0 (winLength[j]) V V =
          -vecIndexForm K (lo j) (hi j) η η') :
    ∀ᶠ j in atTop, ENNReal.ofReal (lorentzianLength I (winCurve[j]) 0 (winLength[j])) <
      o.timeSeparation (line (lo j)) (line (hi j)) := by
  sorry

end ExpandingWindows

section CompactWindows

variable {G : Type*} [TopologicalSpace G] (lines : G → ℝ → M) (lo hi : ℕ → ℝ)

local notation "lengthAt[" j "," g "]" =>
  ENNReal.ofReal (lorentzianLength I (fun t : ℝ ↦ lines g (lo j + t)) 0 (hi j - lo j))
local notation "separationAt[" j "," g "]" =>
  o.timeSeparation (lines g (lo j)) (lines g (hi j))

/-- Compact-window extraction for actual proper times. The bounded order
embedding of extended nonnegative reals supplies a continuous real deficit
even when a separation is infinite. -/
theorem hawking_penrose_incomplete_of_lorentzian_window_deficit
    {D : Set G} (hD : IsCompact D)
    (hLength : ∀ j, Continuous (fun g : G ↦ lengthAt[j, g]))
    (hSeparation : ∀ j, Continuous (fun g : G ↦ separationAt[j, g]))
    (hSegments : ∀ n : ℕ, ∃ g ∈ D, ∀ j ≤ n, lengthAt[j, g] = separationAt[j, g])
    (complete : G → Prop)
    (hFocus : ∀ g ∈ D, complete g → ∃ j, lengthAt[j, g] < separationAt[j, g]) :
    ∃ g ∈ D, (∀ j, lengthAt[j, g] = separationAt[j, g]) ∧ ¬ complete g := by
  sorry

end CompactWindows

end Coelestis.GeneralRelativity
