import Lightlike.Spacetime.RiccatiFocusing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
# GR-13 · Penrose singularity theorem through a causal-geometric interface

The normalized future null normals of the trapped surface form a nonempty compact type `N`.
Their initial null expansions are continuous and strictly negative. A generator of the future
horismos `J \ I`, with `J` and `I` the causal and chronological futures of the surface, has a
regular expansion satisfying the scalar null Raychaudhuri inequality up to its endpoint.
The coefficient `m > 0` is the screen dimension, ordinarily spacetime dimension minus two.

Under completeness the uniform focusing estimate puts the closed horismos in a compact affine
image of the normals. A timelike flow identifies the spacetime with `S × ℝ`, where `S` is a
connected noncompact Cauchy surface. Vertical timelike push-up and continuity give an open
projection of the horismos. Its compact image is then nonempty, open and closed in `S`,
forcing compactness of `S`. Thus some normal null geodesic has finite future affine endpoint.

The hypotheses supply the Lorentzian inputs: compact normalized normals, the normal endpoint
map and its affine domains, the closed causal and open chronological futures, the timelike
flow and its push-up property, and the representation of horismos points by normals with
regular expansion before their endpoints. The derivation of these inputs from global
hyperbolicity, the trapped-surface condition and null convergence is outside this module.
-/

namespace Coelestis.GeneralRelativity

open Set

/-- A null expansion with initial value at most `-a` cannot remain regular on `[0, L)`
beyond affine parameter `m / a`. -/
theorem penrose_affine_bound {θ dθ : ℝ → ℝ} {m a L : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hInitial : θ 0 ≤ -a)
    (hDeriv : ∀ t ∈ Ico 0 L, HasDerivAt θ (dθ t) t)
    (hRiccati : ∀ t ∈ Ico 0 L, dθ t ≤ -(θ t)^2 / m) :
    L ≤ m / a := by
  have hNegative : θ 0 < 0 := lt_of_le_of_lt hInitial (neg_neg_of_pos ha)
  have hAbs : a ≤ |θ 0| := by
    rw [abs_of_neg hNegative]
    linarith
  exact (Lightlike.focusing hm hDeriv hRiccati hNegative).trans
    (div_le_div_of_nonneg_left hm.le ha hAbs)

/-- A closed causal future minus its open chronological future projects onto an open subset
of the timelike-flow base whenever vertical timelike displacement pushes causal points
into the chronological future. -/
theorem penrose_horismos_projection_open {M S : Type*}
    [TopologicalSpace M] [TopologicalSpace S] (flow : S × ℝ ≃ₜ M)
    {J I : Set M} (hClosed : IsClosed J) (hOpen : IsOpen I) (hFuture : I ⊆ J)
    (hPushUp : ∀ (s : S) {a b : ℝ}, a < b → flow (s, a) ∈ J → flow (s, b) ∈ I) :
    IsOpen ((fun x => (flow.symm x).1) '' (J \ I)) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨x, hx, rfl⟩ := hs
  let p := flow.symm x
  let a := p.2 - 1
  let b := p.2 + 1
  have ha : a < p.2 := by dsimp [a]; linarith
  have hb : p.2 < b := by dsimp [b]; linarith
  have hBelow : flow (p.1, a) ∉ J := fun h =>
    hx.2 (by simpa [p] using hPushUp p.1 ha h)
  have hAbove : flow (p.1, b) ∈ I :=
    hPushUp p.1 hb (by simpa [p] using hx.1)
  let U := {y : S | flow (y, a) ∈ Jᶜ ∧ flow (y, b) ∈ I}
  have hU : IsOpen U :=
    (hClosed.isOpen_compl.preimage (flow.continuous.comp (continuous_id.prodMk continuous_const))).inter
      (hOpen.preimage (flow.continuous.comp (continuous_id.prodMk continuous_const)))
  refine Filter.mem_of_superset (hU.mem_nhds ⟨hBelow, hAbove⟩) ?_
  intro y hy
  let line : ℝ → M := fun t => flow (y, t)
  have hLine : Continuous line := flow.continuous.comp (continuous_const.prodMk continuous_id)
  have hHit : ∃ t, line t ∈ J \ I := by
    by_contra hNone
    have hEq : line ⁻¹' J = line ⁻¹' I := subset_antisymm
      (fun t ht => by by_contra htI; exact hNone ⟨t, ht, htI⟩)
      (fun _ ht => hFuture ht)
    have hOpenJ : IsOpen (line ⁻¹' J) := hEq ▸ hOpen.preimage hLine
    have hFull := IsClopen.eq_univ ⟨hClosed.preimage hLine, hOpenJ⟩
      (show (line ⁻¹' J).Nonempty from ⟨b, hFuture hy.2⟩)
    exact hy.1 (by change a ∈ line ⁻¹' J; rw [hFull]; trivial)
  obtain ⟨t, ht⟩ := hHit
  exact ⟨line t, ht, by simp [line]⟩

/-- In the causal-geometric interface above, some normalized future null normal has a finite
upper endpoint of its maximal affine interval. `endpoint (v, t)` is used only at parameters
in the geodesic's domain; values of this total function outside that domain are immaterial. -/
theorem penrose_null_incomplete {M S N : Type*}
    [TopologicalSpace M] [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [TopologicalSpace N] [CompactSpace N] [Nonempty N]
    (flow : S × ℝ ≃ₜ M) {J I : Set M}
    (hNoncompact : ¬ IsCompact (univ : Set S))
    (hClosed : IsClosed J) (hOpen : IsOpen I) (hFuture : I ⊆ J)
    (hCausalNonempty : J.Nonempty) (hChronologicalProper : I ≠ univ)
    (hPushUp : ∀ (s : S) {a b : ℝ}, a < b → flow (s, a) ∈ J → flow (s, b) ∈ I)
    (endpoint : N × ℝ → M) (maxAffine : N → WithTop ℝ)
    (hAffinePositive : ∀ v, 0 < maxAffine v)
    (hEndpoint : ContinuousOn endpoint {p | 0 ≤ p.2 ∧ (p.2 : WithTop ℝ) < maxAffine p.1})
    {m : ℝ} (hm : 0 < m) (initial : N → ℝ)
    (hInitialContinuous : Continuous initial) (hTrapped : ∀ v, initial v < 0)
    (hGenerator : ∀ x ∈ J \ I, ∃ (v : N) (t : ℝ), 0 ≤ t ∧
      (t : WithTop ℝ) < maxAffine v ∧ endpoint (v, t) = x ∧
      ∃ θ dθ : ℝ → ℝ, θ 0 = initial v ∧
        (∀ u ∈ Ico 0 t, HasDerivAt θ (dθ u) u) ∧
        (∀ u ∈ Ico 0 t, dθ u ≤ -(θ u)^2 / m)) :
    ∃ v, 0 < maxAffine v ∧ maxAffine v < ⊤ := by
  classical
  by_contra hIncomplete
  have hComplete (v : N) : maxAffine v = ⊤ :=
    le_antisymm le_top (le_of_not_gt fun hv => hIncomplete ⟨v, hAffinePositive v, hv⟩)
  obtain ⟨vmax, _, hMax⟩ :=
    isCompact_univ.exists_isMaxOn (f := initial) univ_nonempty hInitialContinuous.continuousOn
  let a := -initial vmax
  have ha : 0 < a := neg_pos.mpr (hTrapped vmax)
  let K : Set (N × ℝ) := univ ×ˢ Icc 0 (m / a)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hDefined : K ⊆ {p | 0 ≤ p.2 ∧ (p.2 : WithTop ℝ) < maxAffine p.1} := by
    intro p hp
    exact ⟨hp.2.1, hComplete p.1 ▸ WithTop.coe_lt_top p.2⟩
  have hCovered : J \ I ⊆ endpoint '' K := by
    intro x hx
    obtain ⟨v, t, ht, _, rfl, θ, dθ, hAtZero, hDeriv, hRiccati⟩ := hGenerator x hx
    have hInitial : θ 0 ≤ -a := by
      rw [hAtZero, neg_neg]
      exact hMax (mem_univ v)
    exact ⟨(v, t), ⟨mem_univ _, ht, penrose_affine_bound hm ha hInitial hDeriv hRiccati⟩, rfl⟩
  have hCompact : IsCompact (J \ I) :=
    (hK.image_of_continuousOn (hEndpoint.mono hDefined)).of_isClosed_subset
      (hClosed.inter hOpen.isClosed_compl) hCovered
  let : ConnectedSpace M := flow.surjective.connectedSpace flow.continuous
  have hNonempty : (J \ I).Nonempty := by
    by_contra hEmpty
    have hEqual : J = I := subset_antisymm
      (fun x hx => by by_contra hxI; exact hEmpty ⟨x, hx, hxI⟩) hFuture
    exact hChronologicalProper (IsClopen.eq_univ ⟨hEqual ▸ hClosed, hOpen⟩ (hEqual ▸ hCausalNonempty))
  have hProjected := hCompact.image (continuous_fst.comp flow.symm.continuous)
  have hSurject : (fun x => (flow.symm x).1) '' (J \ I) = univ :=
    IsClopen.eq_univ
      ⟨hProjected.isClosed, penrose_horismos_projection_open flow hClosed hOpen hFuture hPushUp⟩
      (hNonempty.image _)
  exact hNoncompact (hSurject ▸ hProjected)

end Coelestis.GeneralRelativity
