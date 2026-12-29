import Coelestis.GeneralRelativity.HawkingPenroseRiccatiExit
import Coelestis.GeneralRelativity.HawkingPenroseHorismosBottleneck
import Coelestis.GeneralRelativity.HawkingPenroseInitialData
import Coelestis.GeneralRelativity.HawkingPenroseWindowLimit

/-!
# GR-14 · Chaining the Hawking–Penrose components: trapped horismos to an incomplete maximizing line

The local GR-14 components were proved separately, each with its own explicit inputs. This module
connects them so that the output of one discharges an input of the next.

1. `hawking_penrose_horismos_compact_of_riccati`: the individual chronological entry `hEntry` of
   `hawking_penrose_horismos_compact_of_push_up` (GR-56.1) follows from the Raychaudhuri–Riccati
   exit `hawking_penrose_chronological_exit_of_riccati` (GR-52.1) applied to each generator, with
   generator-dependent focusing constants `m v`, `a v`. In the Penrose reading, `J` and `I` are the
   causal and chronological futures of a trapped set, the generators are the null geodesics of its
   horismos `J \ I`, `θ 0 ≤ -a v` is the trapped-surface condition and the Riccati inequality is
   the null Raychaudhuri equation under the null energy condition.
2. `hawking_penrose_bottleneck_of_riccati`: the compactness input `hCompact` of
   `hawking_penrose_horismos_bottleneck` is supplied by step 1, so the trapped horismos is a compact
   causal bottleneck (`CompactTimeBottleneck`) for escaping ordered endpoints.
3. `hawking_penrose_incomplete_of_trapped_riccati`: time-normalized causal initial data over that
   horismos are compact (`hawking_penrose_compact_chart_initial_data`), which supplies the
   compactness input of `hawking_penrose_incomplete_window_limit` (GR-53.2). Given window segments
   from the bottleneck, continuity of the window losses and strict loss on complete candidates, a
   maximizing candidate with incomplete geodesic results.

Inputs that stay explicit: the continuous generator family covering the horismos, causal
push-up, the Riccati inequality along each generator (its derivation from the Raychaudhuri
equation and the energy condition), the chart coefficient with a uniform positive bound, the
extraction of maximal window segments with initial data at the bottleneck (limit-curve and
Avez–Seifert arguments), continuity of the window losses (continuous dependence of geodesics),
and the conversion of conjugate points into a strict loss (focusing under the generic and
timelike convergence conditions, and the index-form obstruction). The general Hawking–Penrose
trichotomy (compact achronal set, trapped surface, or point with reconverging cone) is not
derived; only the trapped-set case is chained here.

Catalogue ID: GR-14 (assembly over GR-52.1, GR-53.2, GR-56.1 and the GR-14 draft modules).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set Filter

/-- Riccati focusing along every horismos generator gives individual chronological entry, hence a
compact horismos. The entry hypothesis of GR-56.1 is derived from GR-52.1. -/
theorem hawking_penrose_horismos_compact_of_riccati
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (causal : M → M → Prop) {I J : Set M} (hI : IsOpen I) (hJ : IsClosed J)
    {K : Set N} (hK : IsCompact K) (γ : N × ℝ → M) (hγ : Continuous γ)
    (hFuture : ∀ v ∈ K, ∀ t, 0 ≤ t → γ (v, t) ∈ J)
    (hCausal : ∀ v ∈ K, ∀ s t, 0 ≤ s → s ≤ t → causal (γ (v, s)) (γ (v, t)))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    (m a : N → ℝ) (hm : ∀ v ∈ K, 0 < m v) (ha : ∀ v ∈ K, 0 < a v)
    (hExpansion : ∀ v ∈ K, ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, γ (v, s) ∈ J \ I) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -a v ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s) ^ 2 / m v))
    (hCover : ∀ x ∈ J \ I, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ γ (v, t) = x) :
    IsCompact (J \ I) := by
  refine hawking_penrose_horismos_compact_of_push_up causal hI hJ hK γ hγ hFuture hCausal
    hPushUp ?_ hCover
  intro v hv
  have hBound : 0 ≤ m v / a v := (div_pos (hm v hv) (ha v hv)).le
  refine ⟨m v / a v + 1, by linarith, ?_⟩
  exact hawking_penrose_chronological_exit_of_riccati causal (fun u => γ (v, u))
    (hFuture v hv) (hCausal v hv) hPushUp (hm v hv) (ha v hv) (hExpansion v hv)
    (by linarith)

/-- A trapped horismos with Riccati focusing along its generators is a compact causal bottleneck
for escaping ordered endpoints that start outside the causal future and end inside the
chronological future. -/
theorem hawking_penrose_bottleneck_of_riccati
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (causal chronological : M → M → Prop) {I J : Set M} (hI : IsOpen I) (hJ : IsClosed J)
    (hSub : I ⊆ J)
    {K : Set N} (hK : IsCompact K) (γ : N × ℝ → M) (hγ : Continuous γ)
    (hFuture : ∀ v ∈ K, ∀ t, 0 ≤ t → γ (v, t) ∈ J)
    (hCausal : ∀ v ∈ K, ∀ s t, 0 ≤ s → s ≤ t → causal (γ (v, s)) (γ (v, t)))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    (m a : N → ℝ) (hm : ∀ v ∈ K, 0 < m v) (ha : ∀ v ∈ K, 0 < a v)
    (hExpansion : ∀ v ∈ K, ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, γ (v, s) ∈ J \ I) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -a v ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s) ^ 2 / m v))
    (hCover : ∀ x ∈ J \ I, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ γ (v, t) = x)
    (p q : ℕ → M) (hOrdered : ∀ n, chronological (p n) (q n))
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L)
    (hOutside : ∀ n, p n ∉ J) (hInside : ∀ n, q n ∈ I)
    (hPaths : ∀ n, Nonempty (Path (p n) (q n))) :
    CompactTimeBottleneck chronological (J \ I) :=
  hawking_penrose_horismos_bottleneck chronological hJ hI hSub
    (hawking_penrose_horismos_compact_of_riccati causal hI hJ hK γ hγ hFuture hCausal hPushUp
      m a hm ha hExpansion hCover)
    p q hOrdered hEscape hOutside hInside hPaths

/-- Trapped-set case of the Hawking–Penrose argument with the components chained: compact
horismos from Riccati focusing, the bottleneck it forms, compact time-normalized initial data over
it, and compact-window extraction. The extracted maximizing candidate is not complete. -/
theorem hawking_penrose_incomplete_of_trapped_riccati
    {N M E : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (causal chronological : M → M → Prop) {I J : Set M} (hI : IsOpen I) (hJ : IsClosed J)
    (hSub : I ⊆ J)
    {K : Set N} (hK : IsCompact K) (γ : N × ℝ → M) (hγ : Continuous γ)
    (hFuture : ∀ v ∈ K, ∀ t, 0 ≤ t → γ (v, t) ∈ J)
    (hCausal : ∀ v ∈ K, ∀ s t, 0 ≤ s → s ≤ t → causal (γ (v, s)) (γ (v, t)))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    (m a : N → ℝ) (hm : ∀ v ∈ K, 0 < m v) (ha : ∀ v ∈ K, 0 < a v)
    (hExpansion : ∀ v ∈ K, ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, γ (v, s) ∈ J \ I) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -a v ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s) ^ 2 / m v))
    (hCover : ∀ x ∈ J \ I, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ γ (v, t) = x)
    (p q : ℕ → M) (hOrdered : ∀ n, chronological (p n) (q n))
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L)
    (hOutside : ∀ n, p n ∉ J) (hInside : ∀ n, q n ∈ I)
    (hPaths : ∀ n, Nonempty (Path (p n) (q n)))
    (coeff : M → ℝ) (hCoeff : Continuous coeff) (c : ℝ) (hc : 0 < c)
    (hLower : ∀ x ∈ J \ I, c ≤ coeff x)
    (loss : ℕ → M × E → ℝ) (hLoss : ∀ n, Continuous (loss n))
    (hSegments : CompactTimeBottleneck chronological (J \ I) →
      ∀ n : ℕ, ∃ g ∈ {x : M × E | x.1 ∈ J \ I ∧ coeff x.1 * ‖x.2‖ ^ 2 ≤ 1},
        ∀ j ≤ n, loss j g = 0)
    (complete : M × E → Prop)
    (hFocus : ∀ g ∈ {x : M × E | x.1 ∈ J \ I ∧ coeff x.1 * ‖x.2‖ ^ 2 ≤ 1},
      complete g → ∃ j, 0 < loss j g) :
    ∃ g ∈ {x : M × E | x.1 ∈ J \ I ∧ coeff x.1 * ‖x.2‖ ^ 2 ≤ 1},
      (∀ j, loss j g = 0) ∧ ¬ complete g := by
  have hHorismos : IsCompact (J \ I) :=
    hawking_penrose_horismos_compact_of_riccati causal hI hJ hK γ hγ hFuture hCausal hPushUp
      m a hm ha hExpansion hCover
  have hBottleneck : CompactTimeBottleneck chronological (J \ I) :=
    hawking_penrose_bottleneck_of_riccati causal chronological hI hJ hSub hK γ hγ hFuture
      hCausal hPushUp m a hm ha hExpansion hCover p q hOrdered hEscape hOutside hInside hPaths
  have hData : IsCompact {x : M × E | x.1 ∈ J \ I ∧ coeff x.1 * ‖x.2‖ ^ 2 ≤ 1} :=
    hawking_penrose_compact_chart_initial_data (J \ I) hHorismos coeff hCoeff c hc hLower
  exact hawking_penrose_incomplete_window_limit hData loss hLoss (hSegments hBottleneck)
    complete hFocus

end Coelestis.GeneralRelativity
