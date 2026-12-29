import Coelestis.CriticalPhenomena.FSSUniformLongRangeOrder
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Probability.ConditionalProbability

/-!
# CP-18 · Infinite-volume limit of the torus O(N) Gibbs states with long-range order

**Theory.** Fröhlich–Simon–Spencer (1976): for the nearest-neighbour classical O(N) model on
`ℤ^d`, `d ≥ 3`, at large `β`, the periodic-box Gibbs states have long-range order uniformly in
the volume (CP-64), and their thermodynamic limit is an infinite-volume state with long-range
order. This file constructs such a limit and transfers the bound to it.

**Setting and assumptions.** As in CP-64 (`FSSUniformLongRangeOrder`): a single-spin space `S`
with a finite nonzero a priori measure `μ₀`, a measurable spin map `σ : S → ℝ^N` with values on
the unit sphere (`hUnit`), the coupling `fssUniTorusCoupling β` on `(ZMod L)^d`, `d ≥ 3`
(`hd`), `β > 0` and `β ≥ 4 N K(d)` (`hLarge`). The boxes have sides `L_n = 2n + 4`
(`fssIVSide`, even and larger than `2`). Torus configurations are extended periodically to
`ℤ^d` (`fssIVExtend`); the infinite-volume configuration space `fssIVConfig d N` assigns to
each site `N` components in `[-1, 1]`, a compact metrizable space. The limit is a weak limit of
the pushed-forward torus states along a subsequence of sides.

**Results.**
* `fssIVTorusGibbs_integral_translate`: the torus Gibbs expectation is translation invariant.
* `fssIVTorusGibbs_block_ge`: for every set `B` of torus sites,
  `|B|² E|Σ_{x∈V} σ_x|² ≤ |V|² E|Σ_{x∈B} σ_x|²`.
* `fssIVTorusGibbs_blockLRO_half`: for `d ≥ 3`, even `L > 2` and `β ≥ 4 N K(d)`,
  `E|Σ_{x∈B} σ_x|² ≥ |B|²/2` for every set `B` of torus sites.
* `fssIVTorusGibbs_infiniteVolumeLRO`: there are a subsequence of sides and a probability
  measure `μ` on `fssIVConfig d N` such that the extended torus states converge weakly to `μ`,
  and `E_μ|Σ_{z∈A} ω_z|² ≥ |A|²/2` for every finite `A ⊂ ℤ^d`.
* `fssIVLimit_map_translate`: every such weak limit is invariant under the lattice shifts.
* `fssIVTorusGibbs_integral_rotate`, `fssIVLimit_map_rotate`: if the a priori measure is invariant
  under a rotation `R` (`Rᵀ R = 1`), realised by a measure-preserving `r : S → S` with
  `σ ∘ r = R σ` (explicit hypotheses), the torus states and every weak limit are invariant under
  the site-wise rotation.
* `fssIVTorusGibbs_siteDLR`, `fssIVLimit_siteDLR`: single-site DLR equation. For a site `x` and a
  bounded continuous `f` depending only on the sites in a finite `Δ`,
  `∫ f dμ = ∫ γ_x f dμ`, where `γ_x f(η) = ∫ f(η^{x←b}) e^{-H_x} dν(b) / ∫ e^{-H_x} dν(b)`,
  `H_x = (β/2) Σ_{y ~ x} |η_x - η_y|²` (`fssIVSiteEnergy`) and `ν` is `μ₀` pushed to `[-1,1]^N`.
* `fssIVMeanErgodic_box`: multi-parameter von Neumann mean ergodic theorem. For a representation
  `T` of `ℕ^d` by contractions of a real Hilbert space (`d` commuting contractions), the box
  averages `R^{-d} Σ_{n ∈ {0,…,R-1}^d} T n x` converge to the orthogonal projection of `x` onto
  the joint fixed subspace.
* `fssIVLimit_meanErgodic`: for any probability measure on `fssIVConfig d N` invariant under all
  shifts of `ℤ^d` and satisfying the block bound, the box averages `R^{-d} Σ_{n∈{0..R-1}^d} ω_n`
  converge in `L²` to a `ℤ^d`-invariant empirical magnetization `m` with `E|m|² ≥ 1/2`, and
  `∫_A ω_0 = ∫_A m` on every `ℤ^d`-invariant event `A`.
* `fssIVLimit_spontaneousMagnetization` (route (a)): under the same hypotheses there are a
  component `k` and a `ℤ^d`-invariant measurable event `A` with `μ A > 0` such that the
  conditioned state `μ(· | A)` is invariant under every shift of `ℤ^d` and `⟨ω_0^k⟩_{μ(·|A)} ≠ 0`.

**Proof sketch.** The `|V|` translates `B + t` cover every site `|B|` times, so
`|B| Σ_V σ = Σ_t Σ_{B+t} σ`; Cauchy–Schwarz over `t` and translation invariance give the block
bound, and CP-64.5 gives `E|Σ_V σ|² ≥ |V|²/2`. The space of probability measures on the compact
metrizable `fssIVConfig d N` is compact (Prokhorov) and metrizable (Lévy–Prokhorov), hence
sequentially compact. For a finite `A ⊂ ℤ^d` the reduction mod `L` is injective on `A` once
`L` exceeds twice the largest coordinate, and `ω ↦ Σ_k (Σ_{z∈A} ω_z^k)²` is bounded and
continuous, so the block bound passes to the weak limit.
Invariance: the torus expectations are invariant (relabelling of the product measure, or
measure preservation of `r` and `|R a - R b| = |a - b|`), the shift or rotation commutes with
the periodic extension, and two finite Borel measures with equal integrals of all bounded
continuous functions coincide. DLR: on the torus the energy splits into the bonds at the image
`s` of `x`, which equal `H_x` of the extension once the reduction is injective near `x`, and a
part not involving `s`; integrating out the spin at `s` (Mathlib's `lmarginal`) gives the torus
identity for nonnegative `f`, and `f + ‖f‖` gives it in general. The kernel of a continuous `f`
is continuous (parametric integrals on compact spaces), so both sides pass to the weak limit.
Multi-parameter mean ergodic theorem: by induction on `d`. The box sum over `ℕ^(d+1)` factors as
the one-parameter average in the first coordinate applied to the box average over the remaining
`d` coordinates; the latter converges by induction to a projection `y'`, the former converges to
the projection onto the fixed space of the first generator (Mathlib's one-operator von Neumann
theorem), and both averaging operators are contractions. The limit is fixed by the remaining
generators because they commute with the first average, and `x - y` is orthogonal to the joint
fixed space by the two orthogonality relations.
Route (a): the shifts by `ℕ^d` act by Koopman isometries of `L²(μ)`; the box averages of `ω_0^k`
converge to its projection `m_k` onto the joint fixed space. The block bound on the box
`{0,…,R-1}^d` gives `E|average|² ≥ 1/2`, which passes to the limit. Invariance under `ℕ^d`
gives invariance under `ℤ^d` (write `t = p - q` with `p, q ∈ ℕ^d`). Some `m_k` is nonzero in
`L²`; for invariant `A` the indicator is jointly fixed, so `∫_A ω_0^k = ∫_A m_k`; taking
`A = {m_k > 0}` or `{m_k < 0}` gives an event of positive measure with nonzero integral, and
conditioning a shift-invariant measure on a shift-invariant event keeps it shift invariant.

**Not covered.** The DLR equation is proved for single sites and local continuous observables
only (not for all finite volumes and bounded measurable observables). The limit is not shown to
be independent of the subsequence. Spontaneous magnetization is proved in the conditioned form
above (route (a)): the conditioned state `μ(· | A)` is `ℤ^d`-invariant but is not shown to be a
Gibbs (DLR) state, nor extremal/ergodic; no ergodic decomposition or vanishing-field limit is
constructed. The mean ergodic theorem is stated for real Hilbert spaces and box averages over
`{0,…,R-1}^d` only. The single-spin measure is arbitrary but the spins
are unit vectors; the threshold `4 N K(d)` is far from optimal.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

theorem fssIV_abs_le_one {N : ℕ} {S : Type*} {σ : S → Fin N → ℝ}
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (s : S) (k : Fin N) : |σ s k| ≤ 1 := by
  have h : σ s k ^ 2 ≤ 1 := by
    rw [← hUnit s]
    exact Finset.single_le_sum (f := fun j => σ s j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ k)
  exact (sq_le_one_iff_abs_le_one _).mp h

theorem fssIV_clamp_val {x : ℝ} (hx : |x| ≤ 1) : (fssIVClamp x : ℝ) = x := by
  unfold fssIVClamp
  rw [Set.projIcc_of_mem _ (abs_le.mp hx)]

private theorem fssIV_integrable_blockSq {V S : Type*} [Fintype V] [MeasurableSpace S] {N : ℕ}
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    (μ : Measure (V → S)) [IsFiniteMeasure μ] (B : Finset V) (g : V → V) :
    Integrable (fun ω : V → S => ∑ k, (∑ x ∈ B, σ (ω (g x)) k) ^ 2) μ := by
  refine Integrable.of_bound (C := ∑ _k : Fin N, (B.card : ℝ) ^ 2) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    refine Measurable.pow_const ?_ 2
    exact Finset.measurable_sum _ fun x _ =>
      (measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply (g x)))
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : |∑ x ∈ B, σ (ω (g x)) k| ≤ B.card :=
      calc |∑ x ∈ B, σ (ω (g x)) k| ≤ ∑ x ∈ B, |σ (ω (g x)) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => fssIV_abs_le_one hUnit _ _
        _ = B.card := by simp
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B.card)]
    exact h1

theorem fssIV_coupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : Fin d → ZMod L) :
    0 ≤ fssUniTorusCoupling β x y := by
  unfold fssUniTorusCoupling
  split_ifs
  · exact hβ
  · exact le_refl 0

private theorem fssIV_coupling_add (β : ℝ) (t x y : Fin d → ZMod L) :
    fssUniTorusCoupling β (x + t) (y + t) = fssUniTorusCoupling β x y := by
  unfold fssUniTorusCoupling
  simp only [add_sub_add_right_eq_sub]

/-- Translation invariance of the torus Gibbs expectation: shifting every site by `t` does not
change the expectation of any observable. -/
theorem fssIVTorusGibbs_integral_translate [NeZero L] {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ)
    (t : Fin d → ZMod L) (F : ((Fin d → ZMod L) → S) → ℝ) :
    ∫ ω : (Fin d → ZMod L) → S, F (fun x => ω (x + t))
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, F ω ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set J := fssUniTorusCoupling (d := d) (L := L) β with hJdef
  set ρ : ((Fin d → ZMod L) → S) → ENNReal := fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssUniGibbsIntegral μ₀ σ J 0) with hρ
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply x))).sub
      ((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply y)))).pow_const 2
  have hρlt : ∀ᵐ ω ∂(Measure.pi fun _ : Fin d → ZMod L => μ₀), ρ ω < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hμ : fssUniGibbsMeasure μ₀ σ J = (Measure.pi fun _ => μ₀).withDensity ρ := rfl
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hρm hρlt,
    integral_withDensity_eq_integral_toReal_smul hρm hρlt]
  let e : (Fin d → ZMod L) ≃ (Fin d → ZMod L) := Equiv.subRight t
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin d → ZMod L => S) e
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin d → ZMod L => μ₀)
      (Measure.pi fun _ : Fin d → ZMod L => μ₀) :=
    measurePreserving_piCongrLeft (fun _ : Fin d → ZMod L => μ₀) e
  have hΦ : ∀ ω, (Φ ω : (Fin d → ZMod L) → S) = fun x => ω (x + t) := by
    intro ω
    funext x
    have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin d → ZMod L => S) e ω (x + t)
    simpa [Φ, e, MeasurableEquiv.coe_piCongrLeft] using h
  have hρΦ : ∀ ω, ρ (fun x => ω (x + t)) = ρ ω := by
    intro ω
    simp only [hρ]
    congr 4
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun y => ?_
    simp only [Equiv.coe_addRight, hJdef, fssIV_coupling_add]
  rw [← hmp.integral_comp' (g := fun ω => (ρ ω).toReal • F ω)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [hΦ, hρΦ]

/-- Block bound on the torus: for every set `B` of sites,
`|B|² E[Σ_k (Σ_{x∈V} σ_x^k)²] ≤ |V|² E[Σ_k (Σ_{x∈B} σ_x^k)²]`. -/
theorem fssIVTorusGibbs_block_ge [NeZero L] {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Fin d → ZMod L)) :
    (B.card : ℝ) ^ 2 * ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) ≤
      (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 *
        ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set μ := fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := L) β) with hμ
  have : IsProbabilityMeasure μ :=
    fssGDGibbsMeasure_isProbability μ₀ hσm _ (fssIV_coupling_nonneg hβ)
  have hpt : ∀ ω : (Fin d → ZMod L) → S, (B.card : ℝ) ^ 2 * ∑ k, (∑ x, σ (ω x) k) ^ 2 ≤
      Fintype.card (Fin d → ZMod L) *
        ∑ t : Fin d → ZMod L, ∑ k, (∑ x ∈ B, σ (ω (x + t)) k) ^ 2 := by
    intro ω
    rw [Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hsum : ∑ t : Fin d → ZMod L, ∑ x ∈ B, σ (ω (x + t)) k =
        B.card * ∑ y, σ (ω y) k := by
      rw [Finset.sum_comm]
      have h : ∀ x : Fin d → ZMod L, ∑ t : Fin d → ZMod L, σ (ω (x + t)) k =
          ∑ y, σ (ω y) k := fun x =>
        Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      simp only [h, Finset.sum_const, nsmul_eq_mul]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d → ZMod L)))
      (f := fun t => ∑ x ∈ B, σ (ω (x + t)) k)
    rw [hsum, Finset.card_univ] at hcs
    calc (B.card : ℝ) ^ 2 * (∑ x, σ (ω x) k) ^ 2 = (B.card * ∑ y, σ (ω y) k) ^ 2 := by ring
      _ ≤ _ := by exact_mod_cast hcs
  have hintV := fssIV_integrable_blockSq hσm hUnit μ Finset.univ id
  have hintB : ∀ t : Fin d → ZMod L,
      Integrable (fun ω : (Fin d → ZMod L) → S => ∑ k, (∑ x ∈ B, σ (ω (x + t)) k) ^ 2) μ :=
    fun t => fssIV_integrable_blockSq hσm hUnit μ B (· + t)
  have htr : ∀ t : Fin d → ZMod L,
      ∫ ω, ∑ k, (∑ x ∈ B, σ (ω (x + t)) k) ^ 2 ∂μ = ∫ ω, ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2 ∂μ :=
    fun t => fssIVTorusGibbs_integral_translate μ₀ hσm β t
      (fun ω => ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2)
  calc (B.card : ℝ) ^ 2 * ∫ ω, ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂μ
      = ∫ ω, (B.card : ℝ) ^ 2 * ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, (Fintype.card (Fin d → ZMod L) : ℝ) *
          ∑ t : Fin d → ZMod L, ∑ k, (∑ x ∈ B, σ (ω (x + t)) k) ^ 2 ∂μ :=
        integral_mono (hintV.const_mul _) ((integrable_finsetSum _ fun t _ => hintB t).const_mul _)
          hpt
    _ = (Fintype.card (Fin d → ZMod L) : ℝ) *
          ∑ t : Fin d → ZMod L, ∫ ω, ∑ k, (∑ x ∈ B, σ (ω (x + t)) k) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun t _ => hintB t]
    _ = (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 * ∫ ω, ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2 ∂μ := by
        simp only [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Block long-range order on the torus: for `d ≥ 3`, even `L > 2` and `β ≥ 4 N K(d)`,
`E[Σ_k (Σ_{x∈B} σ_x^k)²] ≥ |B|²/2` for every set `B` of sites. -/
theorem fssIVTorusGibbs_blockLRO_half [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L)
    {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ}
    (hβ : 0 < β) (hLarge : 4 * N * fssUniConstant d ≤ β) (B : Finset (Fin d → ZMod L)) :
    (B.card : ℝ) ^ 2 / 2 ≤ ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2
      ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  have h1 := fssIVTorusGibbs_block_ge μ₀ hσm hUnit hβ.le B
  have h2 := fssUniTorusGibbs_longRangeOrder_half hd hEven hL μ₀ hσm hUnit hβ hLarge
  have hV : (0 : ℝ) < (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
    have : 0 < Fintype.card (Fin d → ZMod L) := Fintype.card_pos
    positivity
  rw [le_div_iff₀ hV] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (B.card : ℝ))
  refine le_of_mul_le_mul_left ?_ hV
  nlinarith

private theorem fssIV_side_even (n : ℕ) : Even (fssIVSide n) :=
  ⟨n + 2, by simp only [fssIVSide]; ring⟩

private theorem fssIV_side_gt (n : ℕ) : 2 < fssIVSide n := by
  simp only [fssIVSide]; omega

theorem fssIV_measurable_extend {N : ℕ} {S : Type*} [MeasurableSpace S]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (L : ℕ) [NeZero L] :
    Measurable (fssIVExtend (d := d) (L := L) σ) := by
  refine measurable_pi_iff.mpr fun z => measurable_pi_iff.mpr fun k => ?_
  have hc : Continuous fssIVClamp := by
    unfold fssIVClamp
    exact continuous_projIcc
  exact hc.measurable.comp ((measurable_pi_apply k).comp
    (hσm.comp (measurable_pi_apply (fssIVTorusSite L z))))

theorem fssIV_injOn (A : Finset (Fin d → ℤ)) {L : ℕ}
    (hA : 2 * (∑ z ∈ A, ∑ i, (z i).natAbs) < L) :
    Set.InjOn (fssIVTorusSite L) (A : Set (Fin d → ℤ)) := by
  have hb : ∀ z ∈ A, ∀ i, |z i| ≤ ((∑ z ∈ A, ∑ i, (z i).natAbs : ℕ) : ℤ) := by
    intro z hz i
    rw [Int.abs_eq_natAbs]
    have h1 : (z i).natAbs ≤ ∑ i, (z i).natAbs :=
      Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, (z i).natAbs ≤ ∑ z ∈ A, ∑ i, (z i).natAbs :=
      Finset.single_le_sum (f := fun z : Fin d → ℤ => ∑ i, (z i).natAbs)
        (fun _ _ => Nat.zero_le _) hz
    exact_mod_cast h1.trans h2
  intro z hz w hw heq
  funext i
  have hi := congrFun heq i
  simp only [fssIVTorusSite] at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have hz' := hb z hz i
  have hw' := hb w hw i
  have hlt : |w i - z i| < (L : ℤ) := by
    have : |w i - z i| ≤ |w i| + |z i| := abs_sub _ _
    have hA' : 2 * ((∑ z ∈ A, ∑ i, (z i).natAbs : ℕ) : ℤ) < L := by exact_mod_cast hA
    linarith
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  linarith

/-- Infinite-volume limit with long-range order. For `d ≥ 3`, unit spins and
`β ≥ 4 N K(d)`, there are a subsequence of even sides `L_{φ n} = 2 φ(n) + 4` and a probability
measure `μ` on infinite-volume configurations such that the periodically extended torus Gibbs
states converge weakly to `μ`, and `μ` has long-range order: `E_μ[Σ_k (Σ_{z∈A} ω_z^k)²] ≥ |A|²/2`
for every finite set `A ⊂ ℤ^d`. -/
theorem fssIVTorusGibbs_infiniteVolumeLRO (hd : 3 ≤ d) {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 < β)
    (hLarge : 4 * N * fssUniConstant d ≤ β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ ∧
      (∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ))) ∧
      ∀ A : Finset (Fin d → ℤ),
        (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ := by
  classical
  have hprob : ∀ n, IsProbabilityMeasure
      (fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)) :=
    fun n => fssGDGibbsMeasure_isProbability μ₀ hσm _ (fssIV_coupling_nonneg hβ.le)
  let P : ℕ → ProbabilityMeasure (fssIVConfig d N) := fun n =>
    ⟨(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)).map
        (fssIVExtend σ), by
      have := hprob n
      infer_instance⟩
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq P
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  have hmapint : ∀ n (f : fssIVConfig d N →ᵇ ℝ),
      ∫ ω, f ω ∂(P n : Measure (fssIVConfig d N)) =
        ∫ ω, f (fssIVExtend (L := fssIVSide n) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)) :=
    fun n f => integral_map (fssIV_measurable_extend hσm _).aemeasurable
      f.continuous.aestronglyMeasurable
  refine ⟨φ, hφ, (μ : Measure (fssIVConfig d N)), inferInstance, fun f => ?_, fun A => ?_⟩
  · exact (hconv f).congr fun n => hmapint (φ n) f
  · let F : fssIVConfig d N →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun ω => ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2,
        continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun z _ =>
          continuous_subtypeVal.comp ((continuous_apply k).comp (continuous_apply z))).pow 2⟩
    have hF := hconv F
    set n0 := ∑ z ∈ A, ∑ i, (z i).natAbs
    refine ge_of_tendsto hF (Filter.eventually_atTop.2 ⟨n0, fun n hn => ?_⟩)
    have hφn : n ≤ φ n := hφ.id_le n
    have hinj : Set.InjOn (fssIVTorusSite (fssIVSide (φ n))) (A : Set (Fin d → ℤ)) :=
      fssIV_injOn A (by simp only [fssIVSide]; omega)
    have hsum : ∀ ω : (Fin d → ZMod (fssIVSide (φ n))) → S, ∀ k,
        ∑ z ∈ A, ((fssIVExtend (L := fssIVSide (φ n)) σ ω z k : Set.Icc (-1 : ℝ) 1) : ℝ) =
          ∑ x ∈ A.image (fssIVTorusSite (fssIVSide (φ n))), σ (ω x) k := by
      intro ω k
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact fssIV_clamp_val (fssIV_abs_le_one hUnit _ _)
    have hcard : (A.image (fssIVTorusSite (fssIVSide (φ n)))).card = A.card :=
      Finset.card_image_of_injOn hinj
    have hblock := fssIVTorusGibbs_blockLRO_half hd (fssIV_side_even (φ n))
      (fssIV_side_gt (φ n)) μ₀ hσm hUnit hβ hLarge
      (A.image (fssIVTorusSite (fssIVSide (φ n))))
    rw [hcard] at hblock
    show (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, F ω ∂(P (φ n) : Measure (fssIVConfig d N))
    rw [hmapint]
    refine hblock.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
    simp only [F, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, hsum]

/-! ### Translation and O(N) invariance of the limit -/

open Matrix

theorem fssIV_site_add (L : ℕ) (z t : Fin d → ℤ) :
    fssIVTorusSite L (z + t) = fssIVTorusSite L z + fssIVTorusSite L t := by
  funext i
  simp [fssIVTorusSite]

private theorem fssIV_orth_sum_sq {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1)
    (a b : Fin N → ℝ) :
    ∑ k, ((R *ᵥ a) k - (R *ᵥ b) k) ^ 2 = ∑ k, (a k - b k) ^ 2 := by
  have h : ∀ w : Fin N → ℝ, ∑ k, (R *ᵥ w) k ^ 2 = ∑ k, w k ^ 2 := by
    intro w
    have hw : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using hw
  have := h (a - b)
  simpa [Matrix.mulVec_sub] using this

/-- Translation invariance of every weak limit of the periodically extended torus states:
`μ ∘ θ_t⁻¹ = μ` for the lattice shift `θ_t ω = ω(· + t)`, `t ∈ ℤ^d`. -/
theorem fssIVLimit_map_translate {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ)
    (φ : ℕ → ℕ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (t : Fin d → ℤ) :
    μ.map (fun ω z => ω (z + t)) = μ := by
  have hθc : Continuous (fun (ω : fssIVConfig d N) (z : Fin d → ℤ) => ω (z + t)) :=
    continuous_pi fun z => continuous_apply (z + t)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hθc.aemeasurable f.continuous.aestronglyMeasurable]
  let g : fssIVConfig d N →ᵇ ℝ := f.compContinuous ⟨_, hθc⟩
  have hseq : ∀ n, ∫ ω, g (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)) =
      ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)) := by
    intro n
    refine Eq.trans ?_ (fssIVTorusGibbs_integral_translate μ₀ hσm β
      (fssIVTorusSite (fssIVSide (φ n)) t) (fun ω => f (fssIVExtend σ ω)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show f (fun z => fssIVExtend σ ω (z + t)) = f (fssIVExtend σ fun x => ω (x + _))
    congr 1
    funext z k
    simp only [fssIVExtend, fssIV_site_add]
  have h := tendsto_nhds_unique (hconv g) ((hconv f).congr fun n => (hseq n).symm)
  simpa only [g, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using h

/-- O(N) invariance of the torus Gibbs expectation under a rotation `R` (`Rᵀ R = 1`) realised on
the single-spin space by a measure-preserving map `r` with `σ ∘ r = R σ`. -/
theorem fssIVTorusGibbs_integral_rotate [NeZero L] {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = R *ᵥ σ s)
    {F : ((Fin d → ZMod L) → S) → ℝ} (hFm : Measurable F) :
    ∫ ω : (Fin d → ZMod L) → S, F (fun x => r (ω x))
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, F ω ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set J := fssUniTorusCoupling (d := d) (L := L) β with hJdef
  set ρ : ((Fin d → ZMod L) → S) → ENNReal := fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssUniGibbsIntegral μ₀ σ J 0) with hρ
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply x))).sub
      ((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply y)))).pow_const 2
  have hρlt : ∀ᵐ ω ∂(Measure.pi fun _ : Fin d → ZMod L => μ₀), ρ ω < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hμ : fssUniGibbsMeasure μ₀ σ J = (Measure.pi fun _ => μ₀).withDensity ρ := rfl
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hρm hρlt,
    integral_withDensity_eq_integral_toReal_smul hρm hρlt]
  have hmp : MeasurePreserving (fun (ω : (Fin d → ZMod L) → S) x => r (ω x))
      (Measure.pi fun _ : Fin d → ZMod L => μ₀) (Measure.pi fun _ : Fin d → ZMod L => μ₀) :=
    measurePreserving_pi (fun _ => μ₀) (fun _ => μ₀) (fun _ => ⟨hrm, hrμ⟩)
  have hρr : ∀ ω : (Fin d → ZMod L) → S, ρ (fun x => r (ω x)) = ρ ω := by
    intro ω
    simp only [hρ, hrσ, fssIV_orth_sum_sq hR]
  have hG : Measurable fun ω : (Fin d → ZMod L) → S => (ρ ω).toReal • F ω :=
    hρm.ennreal_toReal.smul hFm
  calc ∫ ω, (ρ ω).toReal • F (fun x => r (ω x)) ∂(Measure.pi fun _ => μ₀)
      = ∫ ω, (fun ω => (ρ ω).toReal • F ω) (fun x => r (ω x)) ∂(Measure.pi fun _ => μ₀) := by
        simp only [hρr]
    _ = ∫ ω, (ρ ω).toReal • F ω
          ∂((Measure.pi fun _ : Fin d → ZMod L => μ₀).map fun ω x => r (ω x)) :=
        (integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable).symm
    _ = _ := by rw [hmp.map_eq]

/-- O(N) invariance of every weak limit of the extended torus states, for an O(N)-invariant
a priori measure: if `Rᵀ R = 1` and `r` preserves `μ₀` with `σ ∘ r = R σ`, the limit is invariant
under the site-wise rotation `ω_z ↦ R ω_z`. -/
theorem fssIVLimit_map_rotate {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = R *ᵥ σ s)
    (φ : ℕ → ℕ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ))) :
    μ.map (fun ω z k => fssIVClamp ((R *ᵥ fun j => (ω z j : ℝ)) k)) = μ := by
  have hc : Continuous fssIVClamp := by
    unfold fssIVClamp
    exact continuous_projIcc
  have hθc : Continuous (fun (ω : fssIVConfig d N) (z : Fin d → ℤ) (k : Fin N) =>
      fssIVClamp ((R *ᵥ fun j => (ω z j : ℝ)) k)) := by
    refine continuous_pi fun z => continuous_pi fun k => hc.comp ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_subtypeVal.comp ((continuous_apply j).comp (continuous_apply z)))
  have hcv : ∀ s j, (fssIVClamp (σ s j) : ℝ) = σ s j :=
    fun s j => fssIV_clamp_val (fssIV_abs_le_one hUnit s j)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hθc.aemeasurable f.continuous.aestronglyMeasurable]
  let g : fssIVConfig d N →ᵇ ℝ := f.compContinuous ⟨_, hθc⟩
  have hseq : ∀ n, ∫ ω, g (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)) =
      ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)) := by
    intro n
    refine Eq.trans ?_ (fssIVTorusGibbs_integral_rotate μ₀ hσm β hR hrm hrμ hrσ
      (F := fun ω => f (fssIVExtend σ ω))
      (f.continuous.measurable.comp (fssIV_measurable_extend hσm _)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show f (fun z k => fssIVClamp ((R *ᵥ fun j => (fssIVExtend σ ω z j : ℝ)) k)) =
      f (fssIVExtend σ fun x => r (ω x))
    congr 1
    funext z k
    simp only [fssIVExtend, hcv, hrσ]
  have h := tendsto_nhds_unique (hconv g) ((hconv f).congr fun n => (hseq n).symm)
  simpa only [g, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using h

/-! ### Single-site DLR equation for the limit -/

theorem fssIV_mem_nbhd {x z : Fin d → ℤ} :
    z ∈ fssIVNbhd x ↔ ∀ i, |z i - x i| ≤ 1 := by
  unfold fssIVNbhd
  simp only [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    have := hw i
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> simp [h]
  · intro h
    refine ⟨z - x, fun i => ?_, by simp⟩
    obtain ⟨h1, h2⟩ := abs_le.mp (h i)
    simp only [Finset.mem_insert, Finset.mem_singleton, Pi.sub_apply]
    omega

private theorem fssIV_self_mem_nbhd (x : Fin d → ℤ) : x ∈ fssIVNbhd x :=
  fssIV_mem_nbhd.mpr fun i => by simp

theorem fssIV_single_abs_le (i j : Fin d) : |(Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ 1 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem fssIV_site_sub (L : ℕ) (a b : Fin d → ℤ) :
    fssIVTorusSite L (a - b) = fssIVTorusSite L a - fssIVTorusSite L b := by
  funext i
  simp [fssIVTorusSite]

theorem fssIV_site_single (L : ℕ) (i : Fin d) :
    fssIVTorusSite L (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [fssIVTorusSite]
  · simp [fssIVTorusSite, h]

private theorem fssIV_cast_single (L : ℕ) (i j : Fin d) :
    (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ZMod L) = (Pi.single i (1 : ZMod L) : Fin d → ZMod L) j := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem fssIV_site_eq {L : ℕ} {a b : Fin d → ℤ} (h : ∀ i, |a i - b i| < L)
    (hab : fssIVTorusSite L a = fssIVTorusSite L b) : a = b := by
  funext i
  have hi := congrFun hab i
  simp only [fssIVTorusSite] at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have := Int.eq_zero_of_abs_lt_dvd hi (by rw [abs_sub_comm]; exact h i)
  linarith

/-- On the box around `x`, the torus coupling of the periodic images is the lattice coupling. -/
private theorem fssIV_coupling_site (hL : 3 < L) (β : ℝ) {x u v : Fin d → ℤ}
    (hu : u ∈ fssIVNbhd x) (hv : v ∈ fssIVNbhd x) :
    fssUniTorusCoupling β (fssIVTorusSite L u) (fssIVTorusSite L v) =
      fssIVLatticeCoupling β u v := by
  have hu' := fssIV_mem_nbhd.mp hu
  have hv' := fssIV_mem_nbhd.mp hv
  have key : ∀ a b : Fin d → ℤ, (∀ j, |a j - x j| ≤ 1) → (∀ j, |b j - x j| ≤ 1) →
      ∀ i : Fin d, (fssIVTorusSite L b - fssIVTorusSite L a = Pi.single i 1 ↔
        b - a = Pi.single i 1) := by
    intro a b ha hb i
    rw [← fssIV_site_sub, ← fssIV_site_single L i]
    constructor
    · intro h
      refine fssIV_site_eq (fun j => ?_) h
      have h1 := ha j
      have h2 := hb j
      have h3 := fssIV_single_abs_le i j
      have hL' : (3 : ℤ) < L := by exact_mod_cast hL
      simp only [Pi.sub_apply]
      rw [abs_le] at h1 h2 h3
      rw [abs_lt]
      constructor <;> linarith
    · intro h; rw [h]
  unfold fssUniTorusCoupling fssIVLatticeCoupling
  have hiff : (∃ i, fssIVTorusSite L v - fssIVTorusSite L u = Pi.single i 1 ∨
      fssIVTorusSite L u - fssIVTorusSite L v = Pi.single i 1) ↔
      (∃ i, v - u = Pi.single i 1 ∨ u - v = Pi.single i 1) := by
    simp only [key u v hu' hv', key v u hv' hu']
  by_cases h : ∃ i, v - u = Pi.single i 1 ∨ u - v = Pi.single i 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- Bonds at `x` on the torus are the periodic images of the bonds at `x` on `ℤ^d`. -/
private theorem fssIV_torus_siteSum [NeZero L] (hL : 3 < L) {N : ℕ} {S : Type*}
    {σ : S → Fin N → ℝ} (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ) (x : Fin d → ℤ)
    (hinj : Set.InjOn (fssIVTorusSite L) (fssIVNbhd x : Set (Fin d → ℤ)))
    (ω : (Fin d → ZMod L) → S) :
    (∑ u, ∑ v, if u = fssIVTorusSite L x ∨ v = fssIVTorusSite L x then
        fssUniTorusCoupling β u v * ∑ k, (σ (ω u) k - σ (ω v) k) ^ 2 else 0) =
      ∑ u ∈ fssIVNbhd x, ∑ v ∈ fssIVNbhd x, if u = x ∨ v = x then
        fssIVLatticeCoupling β u v *
          ∑ k, ((fssIVExtend σ ω u k : ℝ) - (fssIVExtend σ ω v k : ℝ)) ^ 2 else 0 := by
  have hcv : ∀ s j, (fssIVClamp (σ s j) : ℝ) = σ s j :=
    fun s j => fssIV_clamp_val (fssIV_abs_le_one hUnit s j)
  set s := fssIVTorusSite L x with hs
  set I := (fssIVNbhd x).image (fssIVTorusSite L) with hI
  have hxN := fssIV_self_mem_nbhd x
  have hsI : s ∈ I := Finset.mem_image_of_mem _ hxN
  have hnb : ∀ v, fssUniTorusCoupling β s v ≠ 0 → v ∈ I := by
    intro v hv
    unfold fssUniTorusCoupling at hv
    by_cases h : ∃ i, v - s = Pi.single i 1 ∨ s - v = Pi.single i 1
    · obtain ⟨i, hi | hi⟩ := h
      · refine Finset.mem_image.mpr ⟨x + Pi.single i 1, fssIV_mem_nbhd.mpr fun j => ?_, ?_⟩
        · simpa using fssIV_single_abs_le i j
        · funext j
          have := congrFun hi j
          simp only [Pi.sub_apply] at this
          simp only [fssIVTorusSite, Pi.add_apply, Int.cast_add, hs] at this ⊢
          rw [fssIV_cast_single, ← this]
          ring
      · refine Finset.mem_image.mpr ⟨x - Pi.single i 1, fssIV_mem_nbhd.mpr fun j => ?_, ?_⟩
        · simpa [abs_neg] using fssIV_single_abs_le i j
        · funext j
          have := congrFun hi j
          simp only [Pi.sub_apply] at this
          simp only [fssIVTorusSite, Pi.sub_apply, Int.cast_sub, hs] at this ⊢
          rw [fssIV_cast_single, ← this]
          ring
    · exact absurd (ite_eq_right h) hv
  have hsymm : ∀ u, fssUniTorusCoupling β u s = fssUniTorusCoupling β s u := by
    intro u
    unfold fssUniTorusCoupling
    simp only [or_comm]
  let T : (Fin d → ZMod L) → (Fin d → ZMod L) → ℝ := fun u v =>
    if u = s ∨ v = s then fssUniTorusCoupling β u v * ∑ k, (σ (ω u) k - σ (ω v) k) ^ 2 else 0
  have hT : ∀ u v, u ∉ I ∨ v ∉ I → T u v = 0 := by
    intro u v huv
    simp only [T]
    split_ifs with h
    · rcases h with rfl | rfl
      · have hv : v ∉ I := huv.resolve_left (not_not.mpr hsI)
        by_contra hne
        exact hv (hnb v (left_ne_zero_of_mul hne))
      · have hu : u ∉ I := huv.resolve_right (not_not.mpr hsI)
        by_contra hne
        exact hu (hnb u (by rw [← hsymm]; exact left_ne_zero_of_mul hne))
    · rfl
  have h1 : ∀ u, ∑ v, T u v = ∑ v ∈ I, T u v := fun u =>
    (Finset.sum_subset (Finset.subset_univ I) fun v _ hv => hT u v (Or.inr hv)).symm
  have h2 : ∑ u, ∑ v ∈ I, T u v = ∑ u ∈ I, ∑ v ∈ I, T u v :=
    (Finset.sum_subset (Finset.subset_univ I) fun u _ hu =>
      Finset.sum_eq_zero fun v _ => hT u v (Or.inl hu)).symm
  show ∑ u, ∑ v, T u v = _
  rw [Finset.sum_congr rfl fun u _ => h1 u, h2, hI, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hiff : (fssIVTorusSite L u = s ∨ fssIVTorusSite L v = s) ↔ (u = x ∨ v = x) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (hinj hu hxN h)
      · exact Or.inr (hinj hv hxN h)
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  simp only [T, fssIV_coupling_site hL β hu hv, fssIVExtend, hcv]
  by_cases h : u = x ∨ v = x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private theorem fssIV_siteEnergy_congr {N : ℕ} (β : ℝ) (x : Fin d → ℤ)
    {η η' : fssIVConfig d N} (h : ∀ z ∈ fssIVNbhd x, η z = η' z) :
    fssIVSiteEnergy β x η = fssIVSiteEnergy β x η' := by
  unfold fssIVSiteEnergy
  congr 1
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [h u hu, h v hv]

private theorem fssIV_siteEnergy_continuous {N : ℕ} (β : ℝ) (x : Fin d → ℤ) :
    Continuous (fssIVSiteEnergy (N := N) β x) := by
  have hcoord : ∀ u k, Continuous fun η : fssIVConfig d N => (η u k : ℝ) := fun u k =>
    continuous_subtypeVal.comp ((continuous_apply k).comp (continuous_apply u))
  have hterm : ∀ u v, Continuous fun η : fssIVConfig d N =>
      if u = x ∨ v = x then
        fssIVLatticeCoupling β u v * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2
      else 0 := by
    intro u v
    have hsum : Continuous fun η : fssIVConfig d N => ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2 :=
      continuous_finsetSum _ fun k _ => ((hcoord u k).sub (hcoord v k)).pow 2
    exact continuous_if_const _ (fun _ => continuous_const.mul hsum) (fun _ => continuous_const)
  have hsum2 : Continuous fun η : fssIVConfig d N => ∑ u ∈ fssIVNbhd x, ∑ v ∈ fssIVNbhd x,
      if u = x ∨ v = x then
        fssIVLatticeCoupling β u v * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2
      else 0 :=
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => hterm u v
  unfold fssIVSiteEnergy
  exact continuous_const.mul hsum2

theorem fssIV_measurable_clampSpin {N : ℕ} {S : Type*} [MeasurableSpace S]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) :
    Measurable fun s k => fssIVClamp (σ s k) := by
  have hc : Continuous fssIVClamp := by
    unfold fssIVClamp
    exact continuous_projIcc
  exact measurable_pi_iff.mpr fun k => hc.measurable.comp ((measurable_pi_apply k).comp hσm)

private theorem fssIV_singleSite_neZero {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) :
    NeZero (fssIVSingleSite μ₀ σ) := by
  refine ⟨fun h0 => ?_⟩
  have h1 := congrArg (fun m : Measure (Fin N → Set.Icc (-1 : ℝ) 1) => m Set.univ) h0
  simp only [fssIVSingleSite, Measure.map_apply (fssIV_measurable_clampSpin hσm)
    MeasurableSet.univ, Set.preimage_univ, FunLike.coe_zero, Pi.zero_apply] at h1
  exact NeZero.ne μ₀ (Measure.measure_univ_eq_zero.mp h1)

theorem fssIV_singleSite_finite {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) :
    IsFiniteMeasure (fssIVSingleSite μ₀ σ) := by
  unfold fssIVSingleSite
  infer_instance

private theorem fssIV_singleSite_integrable {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ)
    {g : (Fin N → Set.Icc (-1 : ℝ) 1) → ℝ} (hg : Continuous g) :
    Integrable g (fssIVSingleSite μ₀ σ) := by
  have := fssIV_singleSite_finite μ₀ σ
  exact (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable (μ := fssIVSingleSite μ₀ σ)

private theorem fssIV_den_pos {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (x : Fin d → ℤ) (η : fssIVConfig d N) :
    0 < ∫ b, Real.exp (-fssIVSiteEnergy β x (Function.update η x b)) ∂fssIVSingleSite μ₀ σ := by
  have := fssIV_singleSite_neZero μ₀ hσm
  refine integral_exp_pos (fssIV_singleSite_integrable μ₀ σ ?_)
  exact Real.continuous_exp.comp ((fssIV_siteEnergy_continuous β x).comp
    (continuous_const.update x continuous_id)).neg

/-- The single-site kernel of a continuous observable is continuous. -/
private theorem fssIV_kernel_continuous {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (x : Fin d → ℤ) {h : fssIVConfig d N → ℝ} (hc : Continuous h) :
    Continuous (fssIVSiteKernel μ₀ σ β x h) := by
  have := fssIV_singleSite_finite μ₀ σ
  have hH := fssIV_siteEnergy_continuous (N := N) β x
  have hU : Continuous fun q : fssIVConfig d N × (Fin N → Set.Icc (-1 : ℝ) 1) =>
      Function.update q.1 x q.2 := continuous_fst.update x continuous_snd
  have hnum := continuous_parametric_integral_of_continuous (μ := fssIVSingleSite μ₀ σ)
    (f := fun η b => h (Function.update η x b) *
      Real.exp (-fssIVSiteEnergy β x (Function.update η x b)))
    (by exact (hc.comp hU).mul (Real.continuous_exp.comp (hH.comp hU).neg)) isCompact_univ
  have hden := continuous_parametric_integral_of_continuous (μ := fssIVSingleSite μ₀ σ)
    (f := fun η b => Real.exp (-fssIVSiteEnergy β x (Function.update η x b)))
    (by exact Real.continuous_exp.comp (hH.comp hU).neg) isCompact_univ
  simp only [Measure.restrict_univ] at hnum hden
  exact hnum.div hden fun η => (fssIV_den_pos μ₀ hσm β x η).ne'

private theorem fssIV_kernel_congr {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (x : Fin d → ℤ) (Δ : Finset (Fin d → ℤ))
    {h : fssIVConfig d N → ℝ} (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → h ω = h ω')
    {η η' : fssIVConfig d N} (hηη : ∀ z ∈ Δ ∪ fssIVNbhd x, z ≠ x → η z = η' z) :
    fssIVSiteKernel μ₀ σ β x h η = fssIVSiteKernel μ₀ σ β x h η' := by
  have hup : ∀ b, ∀ z ∈ Δ ∪ fssIVNbhd x,
      Function.update η x b z = Function.update η' x b z := by
    intro b z hz
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx, hηη z hz hzx]
  have hE : ∀ b, fssIVSiteEnergy β x (Function.update η x b) =
      fssIVSiteEnergy β x (Function.update η' x b) := fun b =>
    fssIV_siteEnergy_congr β x fun z hz => hup b z (Finset.mem_union_right _ hz)
  have hh : ∀ b, h (Function.update η x b) = h (Function.update η' x b) := fun b =>
    hloc _ _ fun z hz => hup b z (Finset.mem_union_left _ hz)
  unfold fssIVSiteKernel
  simp only [hE, hh]

private theorem fssIV_extend_update [NeZero L] {N : ℕ} {S : Type*} (σ : S → Fin N → ℝ)
    {x : Fin d → ℤ} {K : Finset (Fin d → ℤ)} (hxK : x ∈ K)
    (hinj : Set.InjOn (fssIVTorusSite L) (K : Set (Fin d → ℤ))) (ω : (Fin d → ZMod L) → S)
    (a : S) {z : Fin d → ℤ} (hz : z ∈ K) :
    fssIVExtend σ (Function.update ω (fssIVTorusSite L x) a) z =
      Function.update (fssIVExtend σ ω) x (fun k => fssIVClamp (σ a k)) z := by
  by_cases hzx : z = x
  · subst hzx
    funext k
    simp [fssIVExtend]
  · have hne : fssIVTorusSite L z ≠ fssIVTorusSite L x := fun h => hzx (hinj hz hxK h)
    funext k
    simp only [fssIVExtend, Function.update_of_ne hzx, Function.update_of_ne hne]

/-- Torus single-site DLR identity for a nonnegative continuous local observable. -/
private theorem fssIV_torus_siteDLR_nonneg [NeZero L] (hL : 3 < L) {N : ℕ} {S : Type*}
    [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ)
    (x : Fin d → ℤ) (Δ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) ((Δ ∪ fssIVNbhd x : Finset _) : Set (Fin d → ℤ)))
    {h : fssIVConfig d N → ℝ} (hc : Continuous h) (hnn : ∀ η, 0 ≤ h η)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → h ω = h ω') :
    ∫ ω : (Fin d → ZMod L) → S, h (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, fssIVSiteKernel μ₀ σ β x h (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set J := fssUniTorusCoupling (d := d) (L := L) β with hJdef
  set Z := fssUniGibbsIntegral μ₀ σ J 0 with hZdef
  have hZ : 0 ≤ Z := integral_nonneg fun _ => (Real.exp_pos _).le
  set ρ : ((Fin d → ZMod L) → S) → ENNReal := fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) / Z) with hρ
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply x))).sub
      ((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply y)))).pow_const 2
  have hρlt : ∀ᵐ ω ∂(Measure.pi fun _ : Fin d → ZMod L => μ₀), ρ ω < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hμ : fssUniGibbsMeasure μ₀ σ J = (Measure.pi fun _ => μ₀).withDensity ρ := rfl
  have hkc := fssIV_kernel_continuous μ₀ hσm β x hc
  have hext := fssIV_measurable_extend (d := d) hσm L
  have hcs := fssIV_measurable_clampSpin hσm
  have hden := fssIV_den_pos μ₀ hσm β x
  have hknn : ∀ η, 0 ≤ fssIVSiteKernel μ₀ σ β x h η := fun η =>
    div_nonneg (integral_nonneg fun b => mul_nonneg (hnn _) (Real.exp_pos _).le) (hden η).le
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hρm hρlt,
    integral_withDensity_eq_integral_toReal_smul hρm hρlt]
  have hF1 : Measurable fun ω : (Fin d → ZMod L) → S => (ρ ω).toReal • h (fssIVExtend σ ω) :=
    hρm.ennreal_toReal.smul (hc.measurable.comp hext)
  have hF2 : Measurable fun ω : (Fin d → ZMod L) → S =>
      (ρ ω).toReal • fssIVSiteKernel μ₀ σ β x h (fssIVExtend σ ω) :=
    hρm.ennreal_toReal.smul (hkc.measurable.comp hext)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => smul_nonneg ENNReal.toReal_nonneg (hnn _))
      hF1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => smul_nonneg ENNReal.toReal_nonneg (hknn _))
      hF2.aestronglyMeasurable]
  congr 1
  refine lintegral_eq_of_lmarginal_eq {fssIVTorusSite L x}
    (ENNReal.measurable_ofReal.comp hF1) (ENNReal.measurable_ofReal.comp hF2) ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext ω
  -- notation for the fixed outer configuration
  set s := fssIVTorusSite L x with hs
  set η := fssIVExtend σ ω with hη
  let c : S → Fin N → Set.Icc (-1 : ℝ) 1 := fun a k => fssIVClamp (σ a k)
  let e : (Fin N → Set.Icc (-1 : ℝ) 1) → ℝ := fun b =>
    Real.exp (-fssIVSiteEnergy β x (Function.update η x b))
  have hxK : x ∈ Δ ∪ fssIVNbhd x := Finset.mem_union_right _ (fssIV_self_mem_nbhd x)
  have hinjN : Set.InjOn (fssIVTorusSite L) (fssIVNbhd x : Set (Fin d → ℤ)) :=
    hinj.mono (by simp)
  have hupd : ∀ a, ∀ z ∈ Δ ∪ fssIVNbhd x,
      fssIVExtend σ (Function.update ω s a) z = Function.update η x (c a) z :=
    fun a z hz => fssIV_extend_update σ hxK hinj ω a hz
  -- energy split
  let SP : ((Fin d → ZMod L) → S) → ℝ := fun ω' => ∑ u, ∑ v,
    if u = s ∨ v = s then J u v * ∑ k, (σ (ω' u) k - σ (ω' v) k) ^ 2 else 0
  let RP : ((Fin d → ZMod L) → S) → ℝ := fun ω' => ∑ u, ∑ v,
    if u = s ∨ v = s then 0 else J u v * ∑ k, (σ (ω' u) k - σ (ω' v) k) ^ 2
  have hsplit : ∀ ω', (∑ u, ∑ v, J u v * ∑ k, (σ (ω' u) k - σ (ω' v) k) ^ 2) =
      SP ω' + RP ω' := by
    intro ω'
    simp only [SP, RP, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hRP : ∀ a, RP (Function.update ω s a) = RP ω := by
    intro a
    simp only [RP]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with huv
    · rfl
    · push Not at huv
      rw [Function.update_of_ne huv.1, Function.update_of_ne huv.2]
  have hSP : ∀ a, SP (Function.update ω s a) = 4 * fssIVSiteEnergy β x (Function.update η x (c a)) := by
    intro a
    have hA := fssIV_torus_siteSum hL hUnit β x hinjN (Function.update ω s a)
    have hcong := fssIV_siteEnergy_congr (N := N) β x
      (η := fssIVExtend σ (Function.update ω s a)) (η' := Function.update η x (c a))
      fun z hz => hupd a z (Finset.mem_union_right _ hz)
    simp only [SP]
    rw [hA, ← hcong]
    unfold fssIVSiteEnergy
    ring
  set K := Real.exp (-(1 / 4 : ℝ) * RP ω) / Z with hK
  have hKnn : 0 ≤ K := div_nonneg (Real.exp_pos _).le hZ
  have hρa : ∀ a, (ρ (Function.update ω s a)).toReal = e (c a) * K := by
    intro a
    simp only [hρ]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ), hsplit, hSP, hRP]
    simp only [e, hK]
    rw [show -(1 / 4 : ℝ) * (4 * fssIVSiteEnergy β x (Function.update η x (c a)) + RP ω) =
      -fssIVSiteEnergy β x (Function.update η x (c a)) + -(1 / 4 : ℝ) * RP ω by ring,
      Real.exp_add]
    ring
  have hha : ∀ a, h (fssIVExtend σ (Function.update ω s a)) = h (Function.update η x (c a)) :=
    fun a => hloc _ _ fun z hz => hupd a z (Finset.mem_union_left _ hz)
  have hka : ∀ a, fssIVSiteKernel μ₀ σ β x h (fssIVExtend σ (Function.update ω s a)) =
      fssIVSiteKernel μ₀ σ β x h η := by
    intro a
    refine fssIV_kernel_congr μ₀ σ β x Δ hloc fun z hz hzx => ?_
    rw [hupd a z hz, Function.update_of_ne hzx]
  have heC : Continuous e := Real.continuous_exp.comp ((fssIV_siteEnergy_continuous β x).comp
    (continuous_const.update x continuous_id)).neg
  have hhC : Continuous fun b => h (Function.update η x b) :=
    hc.comp (continuous_const.update x continuous_id)
  set γ := fssIVSiteKernel μ₀ σ β x h η with hγ
  have hγden : γ * ∫ b, e b ∂fssIVSingleSite μ₀ σ =
      ∫ b, h (Function.update η x b) * e b ∂fssIVSingleSite μ₀ σ := by
    simp only [hγ, fssIVSiteKernel, e]
    exact div_mul_cancel₀ _ (hden η).ne'
  have hG1 : Continuous fun b => K * (h (Function.update η x b) * e b) :=
    continuous_const.mul (hhC.mul heC)
  have hG2 : Continuous fun b => K * γ * e b := continuous_const.mul heC
  calc ∫⁻ a, ENNReal.ofReal ((ρ (Function.update ω s a)).toReal •
          h (fssIVExtend σ (Function.update ω s a))) ∂μ₀
      = ∫⁻ a, (fun b => ENNReal.ofReal (K * (h (Function.update η x b) * e b))) (c a) ∂μ₀ := by
        refine lintegral_congr fun a => ?_
        show _ = ENNReal.ofReal (K * (h (Function.update η x (c a)) * e (c a)))
        rw [hρa, hha, smul_eq_mul]
        congr 1
        ring
    _ = ∫⁻ b, ENNReal.ofReal (K * (h (Function.update η x b) * e b)) ∂fssIVSingleSite μ₀ σ :=
        (lintegral_map (ENNReal.measurable_ofReal.comp hG1.measurable) hcs).symm
    _ = ENNReal.ofReal (∫ b, K * (h (Function.update η x b) * e b) ∂fssIVSingleSite μ₀ σ) :=
        (ofReal_integral_eq_lintegral_ofReal (fssIV_singleSite_integrable μ₀ σ hG1)
          (Filter.Eventually.of_forall fun b =>
            mul_nonneg hKnn (mul_nonneg (hnn _) (Real.exp_pos _).le))).symm
    _ = ENNReal.ofReal (∫ b, K * γ * e b ∂fssIVSingleSite μ₀ σ) := by
        rw [integral_const_mul, integral_const_mul, mul_assoc, hγden]
    _ = ∫⁻ b, ENNReal.ofReal (K * γ * e b) ∂fssIVSingleSite μ₀ σ :=
        ofReal_integral_eq_lintegral_ofReal (fssIV_singleSite_integrable μ₀ σ hG2)
          (Filter.Eventually.of_forall fun b =>
            mul_nonneg (mul_nonneg hKnn (hknn η)) (Real.exp_pos _).le)
    _ = ∫⁻ a, (fun b => ENNReal.ofReal (K * γ * e b)) (c a) ∂μ₀ :=
        lintegral_map (ENNReal.measurable_ofReal.comp hG2.measurable) hcs
    _ = ∫⁻ a, ENNReal.ofReal ((ρ (Function.update ω s a)).toReal •
          fssIVSiteKernel μ₀ σ β x h (fssIVExtend σ (Function.update ω s a))) ∂μ₀ := by
        refine lintegral_congr fun a => ?_
        show ENNReal.ofReal (K * γ * e (c a)) = _
        rw [hρa, hka, smul_eq_mul]
        congr 1
        ring

/-- Single-site DLR identity on the torus: for a bounded continuous observable `f` depending
only on the sites in `Δ`, if the reduction mod `L` is injective on `Δ ∪ (x + {-1,0,1}^d)` and
`L > 3`, then `E_L[f ∘ ext] = E_L[(γ_x f) ∘ ext]`. -/
theorem fssIVTorusGibbs_siteDLR [NeZero L] (hL : 3 < L) {N : ℕ} {S : Type*}
    [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ}
    (hβ : 0 ≤ β) (x : Fin d → ℤ) (Δ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) ((Δ ∪ fssIVNbhd x : Finset _) : Set (Fin d → ℤ)))
    (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω : (Fin d → ZMod L) → S, f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, fssIVSiteKernel μ₀ σ β x f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set μL := fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := L) β) with hμL
  have : IsProbabilityMeasure μL :=
    fssGDGibbsMeasure_isProbability μ₀ hσm _ (fssIV_coupling_nonneg hβ)
  set C := ‖f‖ with hC
  let h : fssIVConfig d N → ℝ := fun η => f η + C
  have hc : Continuous h := f.continuous.add continuous_const
  have hnn : ∀ η, 0 ≤ h η := fun η => by
    have := (abs_le.mp ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm η)).1
    simp only [h]; linarith
  have hloch : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → h ω = h ω' :=
    fun ω ω' hw => by simp only [h, hloc ω ω' hw]
  have hU : ∀ η : fssIVConfig d N, Continuous fun b : Fin N → Set.Icc (-1 : ℝ) 1 =>
      Function.update η x b := fun η => continuous_const.update x continuous_id
  have hker : ∀ η, fssIVSiteKernel μ₀ σ β x h η = fssIVSiteKernel μ₀ σ β x f η + C := by
    intro η
    have heC : Continuous fun b => Real.exp (-fssIVSiteEnergy β x (Function.update η x b)) :=
      Real.continuous_exp.comp ((fssIV_siteEnergy_continuous β x).comp (hU η)).neg
    have hden := (fssIV_den_pos μ₀ hσm β x η).ne'
    unfold fssIVSiteKernel
    simp only [h, add_mul]
    rw [integral_add (fssIV_singleSite_integrable μ₀ σ
        (g := fun b => f (Function.update η x b) *
          Real.exp (-fssIVSiteEnergy β x (Function.update η x b)))
        ((f.continuous.comp (hU η)).mul heC))
      (fssIV_singleSite_integrable μ₀ σ
        (g := fun b => C * Real.exp (-fssIVSiteEnergy β x (Function.update η x b)))
        (continuous_const.mul heC)), integral_const_mul,
      add_div, mul_div_cancel_right₀ _ hden]
  have hext := fssIV_measurable_extend (d := d) hσm L
  have hkc := fssIV_kernel_continuous μ₀ hσm β x f.continuous
  have hI1 : Integrable (fun ω : (Fin d → ZMod L) → S => f (fssIVExtend σ ω)) μL :=
    Integrable.of_bound (f.continuous.measurable.comp hext).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have hbnd : ∀ η, ‖fssIVSiteKernel μ₀ σ β x f η‖ ≤ ‖(BoundedContinuousFunction.mkOfCompact
      ⟨fssIVSiteKernel μ₀ σ β x f, hkc⟩)‖ := fun η =>
    (BoundedContinuousFunction.mkOfCompact ⟨fssIVSiteKernel μ₀ σ β x f, hkc⟩).norm_coe_le_norm η
  have hI2 : Integrable (fun ω : (Fin d → ZMod L) → S =>
      fssIVSiteKernel μ₀ σ β x f (fssIVExtend σ ω)) μL :=
    Integrable.of_bound (hkc.measurable.comp hext).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => hbnd _)
  have hmain := fssIV_torus_siteDLR_nonneg hL μ₀ hσm hUnit β x Δ hinj hc hnn hloch
  simp only [hker, h] at hmain
  rw [integral_add hI1 (integrable_const C), integral_add hI2 (integrable_const C)] at hmain
  linarith

/-- Single-site DLR equation for the infinite-volume limit: for every weak limit `μ` of the
extended torus states along sides tending to infinity, every site `x` and every bounded continuous
`f` depending only on the sites in a finite set `Δ`, `∫ f dμ = ∫ γ_x f dμ`, where `γ_x` is the
single-site nearest-neighbour O(N) Gibbs specification at `x` (`fssIVSiteKernel`). -/
theorem fssIVLimit_siteDLR {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (x : Fin d → ℤ) (Δ : Finset (Fin d → ℤ)) (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω, f ω ∂μ = ∫ ω, fssIVSiteKernel μ₀ σ β x f ω ∂μ := by
  have hkc := fssIV_kernel_continuous μ₀ hσm β x f.continuous
  let G : fssIVConfig d N →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fssIVSiteKernel μ₀ σ β x f, hkc⟩
  set K := Δ ∪ fssIVNbhd x with hK
  set n0 := ∑ z ∈ K, ∑ i, (z i).natAbs
  have hev : (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β))) =ᶠ[atTop]
      fun n => ∫ ω, G (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)) := by
    refine Filter.eventually_atTop.2 ⟨n0, fun n hn => ?_⟩
    have hφn : n ≤ φ n := hφ.id_le n
    have hinj : Set.InjOn (fssIVTorusSite (fssIVSide (φ n))) (K : Set (Fin d → ℤ)) :=
      fssIV_injOn K (by simp only [fssIVSide]; omega)
    exact fssIVTorusGibbs_siteDLR (by simp only [fssIVSide]; omega) μ₀ hσm hUnit hβ x Δ hinj f hloc
  exact tendsto_nhds_unique_of_eventuallyEq (hconv f) (hconv G) hev

/-! ### Multi-parameter mean ergodic theorem and spontaneous magnetization (route (a)) -/

/-- Splitting a box sum over `ℕ^(d+1)` into the first coordinate and the rest. -/
private theorem fssIV_sum_piFinset_succ {M : Type*} [AddCommMonoid M] {d : ℕ} (s : Finset ℕ)
    (f : (Fin (d + 1) → ℕ) → M) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin (d + 1) => s), f n =
      ∑ a ∈ s, ∑ n ∈ Fintype.piFinset (fun _ : Fin d => s), f (Fin.cons a n) := by
  rw [← Finset.sum_product' (f := fun a n => f (Fin.cons a n))]
  refine Finset.sum_nbij' (fun n => (n 0, Fin.tail n)) (fun p => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hn ⊢
    exact ⟨hn 0, fun i => hn i.succ⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro n _
    simp
  · intro p _
    simp
  · intro n _
    simp

/-- **Multi-parameter von Neumann mean ergodic theorem** (box averages). Let `E` be a real Hilbert
space and `T : ℕ^d → (E →L[ℝ] E)` a representation of the additive monoid `ℕ^d`
(`T 0 = 1`, `T (m + n) = T m * T n`) by contractions (`‖T n‖ ≤ 1`); equivalently, `d` commuting
contractions `T e_i`. Then for every `x` the box averages
`R^{-d} Σ_{n ∈ {0,…,R-1}^d} T n x` converge to the orthogonal projection `y` of `x` onto the joint
fixed subspace `{v | ∀ n, T n v = v}`: `y` is jointly fixed and `x - y` is orthogonal to every
jointly fixed vector. -/
theorem fssIVMeanErgodic_box {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {d : ℕ} (T : (Fin d → ℕ) → E →L[ℝ] E) (hT0 : T 0 = 1)
    (hTadd : ∀ m n, T (m + n) = T m * T n) (hT : ∀ n, ‖T n‖ ≤ 1) (x : E) :
    ∃ y : E, (∀ n, T n y = y) ∧ (∀ v : E, (∀ n, T n v = v) → inner ℝ v (x - y) = 0) ∧
      Tendsto (fun R : ℕ => ((R : ℝ) ^ d)⁻¹ •
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n x) atTop (𝓝 y) := by
  induction d with
  | zero =>
    have hbox : ∀ R : ℕ, Fintype.piFinset (fun _ : Fin 0 => Finset.range R) = {0} := by
      intro R
      ext n
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
    have hTx : ∀ n : Fin 0 → ℕ, T n = 1 := fun n => by rw [Subsingleton.elim n 0, hT0]
    refine ⟨x, fun n => by rw [hTx n, one_apply_eq_self], fun v _ => by simp, ?_⟩
    refine tendsto_const_nhds.congr fun R => ?_
    rw [hbox, Finset.sum_singleton, hTx, pow_zero, inv_one, one_smul,
      one_apply_eq_self]
  | succ d ih =>
    have hcomm : ∀ p q z, T p (T q z) = T q (T p z) := by
      intro p q z
      rw [← mul_apply_eq_comp, ← hTadd, add_comm, hTadd,
        mul_apply_eq_comp]
    have hcons0 : (Fin.cons 0 0 : Fin (d + 1) → ℕ) = 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hconsadd : ∀ (a b : ℕ) (m n : Fin d → ℕ), (Fin.cons (a + b) (m + n) : Fin (d + 1) → ℕ) =
        Fin.cons a m + Fin.cons b n := by
      intro a b m n
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    obtain ⟨y', hy'inv, hy'orth, hy'lim⟩ := ih (fun n => T (Fin.cons 0 n))
      (by simp only [hcons0, hT0])
      (fun m n => by
        show T (Fin.cons 0 (m + n)) = T (Fin.cons 0 m) * T (Fin.cons 0 n)
        rw [← hTadd, ← hconsadd, add_zero]) (fun n => hT _)
    have hy'inv' : ∀ n, T (Fin.cons 0 n) y' = y' := hy'inv
    let S : E →L[ℝ] E := T (Fin.cons 1 0)
    have hS : ‖S‖ ≤ 1 := hT _
    have hpow : ∀ (a : ℕ) z, T (Fin.cons a 0) z = (⇑S)^[a] z := by
      intro a
      induction a with
      | zero => intro z; simp [hcons0, hT0]
      | succ a iha =>
        intro z
        rw [Function.iterate_succ_apply', ← iha]
        have : (Fin.cons (a + 1) 0 : Fin (d + 1) → ℕ) = Fin.cons 1 0 + Fin.cons a 0 := by
          rw [← hconsadd, add_zero, add_comm 1 a]
        rw [this, hTadd, mul_apply_eq_comp]
    have hsplit : ∀ (a : ℕ) (n : Fin d → ℕ), T (Fin.cons a n) = T (Fin.cons a 0) * T (Fin.cons 0 n) := by
      intro a n
      rw [← hTadd, ← hconsadd, add_zero, zero_add]
    -- the one-parameter averaging operator
    let B : ℕ → E →L[ℝ] E := fun R => (R : ℝ)⁻¹ • ∑ a ∈ Finset.range R, T (Fin.cons a 0)
    have hBapp : ∀ R z, B R z = (R : ℝ)⁻¹ • ∑ a ∈ Finset.range R, T (Fin.cons a 0) z := by
      intro R z
      simp only [B, smul_apply, sum_apply]
    have hB : ∀ R z, birkhoffAverage ℝ S _root_.id R z = B R z := by
      intro R z
      rw [hBapp]
      simp only [birkhoffAverage, birkhoffSum, _root_.id, hpow]
    have hBnorm : ∀ R z, ‖B R z‖ ≤ ‖z‖ := by
      intro R z
      rw [hBapp, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos R with hR | hR
      · subst hR
        simp
      · have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
        rw [inv_mul_le_iff₀ hRpos]
        calc ‖∑ a ∈ Finset.range R, T (Fin.cons a 0) z‖
            ≤ ∑ a ∈ Finset.range R, ‖T (Fin.cons a 0) z‖ := norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.range R, ‖z‖ := Finset.sum_le_sum fun a _ => by
              simpa using (T (Fin.cons a 0)).le_of_opNorm_le (hT _) z
          _ = R * ‖z‖ := by simp
    set Kp := S.eqLocus (1 : E →L[ℝ] E) with hKp
    set y : E := (Kp.orthogonalProjectionOnto y' : E) with hydef
    have hlimS : Tendsto (fun R => B R y') atTop (𝓝 y) := by
      have h := S.tendsto_birkhoffAverage_orthogonalProjection hS y'
      simp only [hB] at h
      exact h
    have hSy : S y = y := by
      have h : S y = (1 : E →L[ℝ] E) y := (Kp.orthogonalProjectionOnto y').2
      rwa [one_apply_eq_self] at h
    have hT'y : ∀ n, T (Fin.cons 0 n) y = y := by
      intro n
      have h1 : Tendsto (fun R => T (Fin.cons 0 n) (B R y')) atTop (𝓝 (T (Fin.cons 0 n) y)) :=
        ((T (Fin.cons 0 n)).continuous.tendsto _).comp hlimS
      have h2 : (fun R => T (Fin.cons 0 n) (B R y')) = fun R => B R y' := by
        funext R
        rw [hBapp, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcomm, hy'inv']
      rw [h2] at h1
      exact tendsto_nhds_unique hlimS h1 |>.symm
    -- the box average factorizes
    have hbox : ∀ R : ℕ, ((R : ℝ) ^ (d + 1))⁻¹ •
        ∑ n ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range R), T n x =
        B R (((R : ℝ) ^ d)⁻¹ •
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T (Fin.cons 0 n) x) := by
      intro R
      have hc : ((R : ℝ) ^ (d + 1))⁻¹ = (R : ℝ)⁻¹ * ((R : ℝ) ^ d)⁻¹ := by
        rw [pow_succ, mul_inv, mul_comm]
      rw [fssIV_sum_piFinset_succ, hBapp, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_sum, smul_smul, ← hc, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hsplit a n, mul_apply_eq_comp]
    refine ⟨y, fun n => ?_, fun v hv => ?_, ?_⟩
    · rw [← Fin.cons_self_tail n, hsplit, mul_apply_eq_comp, hT'y, hpow]
      exact Function.iterate_fixed hSy _
    · have h1 : inner ℝ v (x - y') = 0 := hy'orth v fun n => hv _
      have hvK : v ∈ Kp := by
        show S v = (1 : E →L[ℝ] E) v
        rw [one_apply_eq_self]
        exact hv _
      have h2 : inner ℝ (y' - Kp.starProjection y') v = 0 :=
        Kp.starProjection_inner_eq_zero y' v hvK
      rw [Submodule.starProjection_apply, ← hydef, real_inner_comm] at h2
      have : x - y = (x - y') + (y' - y) := by abel
      rw [this, inner_add_right, h1, h2, add_zero]
    · set A : ℕ → E := fun R => ((R : ℝ) ^ d)⁻¹ •
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T (Fin.cons 0 n) x
        with hAdef
      have hA := tendsto_iff_norm_sub_tendsto_zero.mp hy'lim
      have hBy := tendsto_iff_norm_sub_tendsto_zero.mp hlimS
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun R => norm_nonneg _) (fun R => ?_)
        (by simpa only [add_zero] using hA.add hBy)
      rw [hbox R]
      calc ‖B R (A R) - y‖ = ‖B R (A R - y') + (B R y' - y)‖ := by
            rw [map_sub]
            abel_nf
        _ ≤ ‖B R (A R - y')‖ + ‖B R y' - y‖ := norm_add_le _ _
        _ ≤ ‖A R - y'‖ + ‖B R y' - y‖ := by
            gcongr
            exact hBnorm R _


private theorem fssIV_L2_norm_sq {N : ℕ} {μ : Measure (fssIVConfig d N)} (F : Lp ℝ 2 μ) :
    ‖F‖ ^ 2 = ∫ ω, (F ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [sq]

/-- Core of route (a): the `L²` limit of the box averages, with its `ℤ^d` invariance, the
long-range-order lower bound and the projection identity on `ℤ^d`-invariant sets. -/
private theorem fssIV_meanErgodic_core {N : ℕ} (μ : Measure (fssIVConfig d N))
    [IsProbabilityMeasure μ]
    (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ)
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ y : Fin N → Lp ℝ 2 μ,
      (∀ k (t : Fin d → ℤ), (fun ω => y k (fun z => ω (z + t))) =ᵐ[μ] fun ω => y k ω) ∧
      (∀ k, Tendsto (fun R : ℕ => ∫ ω, (((R : ℝ) ^ d)⁻¹ *
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), (ω (fun i => (n i : ℤ)) k : ℝ) -
          y k ω) ^ 2 ∂μ) atTop (𝓝 0)) ∧
      1 / 2 ≤ ∫ ω, ∑ k, (y k ω) ^ 2 ∂μ ∧
      (∀ k (A : Set (fssIVConfig d N)), MeasurableSet A →
        (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) →
          ∫ ω in A, (ω 0 k : ℝ) ∂μ = ∫ ω in A, y k ω ∂μ) := by
  set θ : (Fin d → ℤ) → fssIVConfig d N → fssIVConfig d N := fun t ω z => ω (z + t)
    with hθdef
  have hθc : ∀ t, Continuous (θ t) := fun t => continuous_pi fun z => continuous_apply (z + t)
  have hθ : ∀ t, MeasurePreserving (θ t) μ μ := fun t => ⟨(hθc t).measurable, hinv t⟩
  have hθθ : ∀ s t ω, θ s (θ t ω) = θ (s + t) ω := by
    intro s t ω
    funext z
    simp only [hθdef]
    congr 1
    abel
  have hθ0 : ∀ ω, θ 0 ω = ω := by
    intro ω
    funext z
    simp [hθdef]
  set ι : (Fin d → ℕ) → (Fin d → ℤ) := fun n i => (n i : ℤ) with hιdef
  have hι0 : ι 0 = 0 := by
    funext i
    simp [hιdef]
  have hιadd : ∀ m n, ι (m + n) = ι m + ι n := by
    intro m n
    funext i
    simp [hιdef]
  have hιinj : Function.Injective ι := fun m n h => funext fun i => by
    have h1 := congrFun h i
    simp only [hιdef] at h1
    exact_mod_cast h1
  -- Koopman operators of the shifts by `ℕ^d`
  let T : (Fin d → ℕ) → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun n =>
    (Lp.compMeasurePreservingₗᵢ ℝ (θ (ι n)) (hθ (ι n))).toContinuousLinearMap
  have e1 : ∀ n (F : Lp ℝ 2 μ), (T n F : fssIVConfig d N → ℝ) =ᵐ[μ] F ∘ θ (ι n) :=
    fun n F => Lp.coeFn_compMeasurePreserving F (hθ (ι n))
  have hTnorm : ∀ n, ‖T n‖ ≤ 1 := fun n => LinearIsometry.norm_toContinuousLinearMap_le _
  have hT0 : T 0 = 1 := by
    refine ContinuousLinearMap.ext fun F => Lp.ext ?_
    rw [one_apply_eq_self]
    filter_upwards [e1 0 F] with ω h
    rw [h]
    simp only [Function.comp_apply, hι0, hθ0]
  have hTadd : ∀ m n, T (m + n) = T m * T n := by
    intro m n
    refine ContinuousLinearMap.ext fun F => Lp.ext ?_
    rw [mul_apply_eq_comp]
    filter_upwards [e1 (m + n) F, e1 m (T n F),
      (hθ (ι m)).quasiMeasurePreserving.ae_eq_comp (e1 n F)] with ω h1 h2 h3
    rw [h1, h2, h3]
    simp only [Function.comp_apply]
    rw [hθθ, hιadd, add_comm (ι m)]
  -- coordinate functions
  have hcoord : ∀ (z : Fin d → ℤ) (k : Fin N),
      Continuous fun ω : fssIVConfig d N => (ω z k : ℝ) := fun z k =>
    continuous_subtypeVal.comp ((continuous_apply k).comp (continuous_apply z))
  have hbd : ∀ (ω : fssIVConfig d N) z k, ‖(ω z k : ℝ)‖ ≤ 1 := fun ω z k => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(ω z k).2.1, (ω z k).2.2⟩
  have hmem : ∀ z k, MemLp (fun ω : fssIVConfig d N => (ω z k : ℝ)) 2 μ := fun z k =>
    MemLp.of_bound (hcoord z k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => hbd ω z k)
  let g : Fin N → Lp ℝ 2 μ := fun k => (hmem 0 k).toLp _
  have hTg : ∀ n k, (T n (g k) : fssIVConfig d N → ℝ) =ᵐ[μ] fun ω => (ω (ι n) k : ℝ) := by
    intro n k
    filter_upwards [e1 n (g k),
      (hθ (ι n)).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (hmem 0 k))] with ω h2 h3
    rw [h2]
    refine h3.trans ?_
    simp [hθdef]
  -- box averages
  let avgF : ℕ → Fin N → fssIVConfig d N → ℝ := fun R k ω =>
    ((R : ℝ) ^ d)⁻¹ * ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), (ω (ι n) k : ℝ)
  have havg : ∀ (R : ℕ) k, ((((R : ℝ) ^ d)⁻¹ •
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n (g k) : Lp ℝ 2 μ) :
      fssIVConfig d N → ℝ) =ᵐ[μ] avgF R k := by
    intro R k
    filter_upwards [Lp.coeFn_smul (((R : ℝ) ^ d)⁻¹)
        (∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n (g k)),
      Lp.coeFn_finsetSum (Fintype.piFinset (fun _ : Fin d => Finset.range R))
        (fun n => T n (g k)),
      ae_all_iff.mpr fun n : Fin d → ℕ => hTg n k] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Finset.sum_apply, smul_eq_mul]
    simp only [avgF, h3]
  -- the limit
  have hE := fun k => fssIVMeanErgodic_box T hT0 hTadd hTnorm (g k)
  choose y hyinv hyorth hylim using hE
  have hyN : ∀ k n, (fun ω => y k (θ (ι n) ω)) =ᵐ[μ] fun ω => y k ω := by
    intro k n
    have h1 := e1 n (y k)
    rw [hyinv k n] at h1
    exact h1.symm
  refine ⟨y, fun k t => ?_, fun k => ?_, ?_, fun k A hA hpre => ?_⟩
  · -- invariance under all of `ℤ^d`
    have hpq : ι (fun i => (-t i).toNat) + t = ι (fun i => (t i).toNat) := by
      funext i
      simp only [hιdef, Pi.add_apply]
      omega
    have h2 : (fun ω => y k (θ t ω)) =ᵐ[μ] fun ω => y k (θ (ι fun i => (-t i).toNat) (θ t ω)) :=
      ((hθ t).quasiMeasurePreserving.ae_eq_comp (hyN k fun i => (-t i).toNat)).symm
    refine h2.trans (Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_)
      (hyN k fun i => (t i).toNat))
    show y k (θ (ι fun i => (-t i).toNat) (θ t ω)) = y k (θ (ι fun i => (t i).toNat) ω)
    rw [hθθ, hpq]
  · -- L² convergence
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hylim k)).pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
    refine h1.congr fun R => ?_
    rw [fssIV_L2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (((R : ℝ) ^ d)⁻¹ •
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n (g k)) (y k), havg R k]
      with ω h2 h3
    rw [h2, Pi.sub_apply, h3]
  · -- the lower bound
    have hint : ∀ k, Integrable (fun ω => (y k ω) ^ 2) μ := fun k => (Lp.memLp (y k)).integrable_sq
    rw [integral_finsetSum _ fun k _ => hint k]
    have hnorm : ∀ k, ∫ ω, (y k ω) ^ 2 ∂μ = ‖y k‖ ^ 2 := fun k => (fssIV_L2_norm_sq (y k)).symm
    simp only [hnorm]
    have hconvn : Tendsto (fun R : ℕ => ∑ k, ‖((R : ℝ) ^ d)⁻¹ •
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n (g k)‖ ^ 2) atTop
        (𝓝 (∑ k, ‖y k‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ => ((hylim k).norm).pow 2
    refine ge_of_tendsto hconvn (Filter.eventually_atTop.2 ⟨1, fun R hR => ?_⟩)
    have hRpos : (0 : ℝ) < (R : ℝ) ^ d := by
      have : (0 : ℝ) < R := by exact_mod_cast hR
      positivity
    have hsq : ∀ k, ‖((R : ℝ) ^ d)⁻¹ •
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n (g k)‖ ^ 2 =
        ∫ ω, (avgF R k ω) ^ 2 ∂μ := by
      intro k
      rw [fssIV_L2_norm_sq]
      exact integral_congr_ae (by filter_upwards [havg R k] with ω h; rw [h])
    simp only [hsq]
    have hcard : (Fintype.piFinset (fun _ : Fin d => Finset.range R)).card = R ^ d := by
      rw [Fintype.card_piFinset_const, Finset.card_range]
    have hintA : ∀ k, Integrable (fun ω => (avgF R k ω) ^ 2) μ := fun k =>
      Integrable.of_bound ((continuous_const.mul (continuous_finsetSum _ fun n _ =>
        hcoord (ι n) k)).pow 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
          have hb : |avgF R k ω| ≤ 1 := by
            simp only [avgF, abs_mul, abs_inv, abs_pow, Nat.abs_cast]
            rw [inv_mul_le_iff₀ hRpos]
            calc |∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), (ω (ι n) k : ℝ)|
                ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), |(ω (ι n) k : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), (1 : ℝ) :=
                  Finset.sum_le_sum fun n _ => by
                    simpa [Real.norm_eq_abs] using hbd ω (ι n) k
              _ = (R : ℝ) ^ d * 1 := by simp [hcard]
          rw [Real.norm_eq_abs, abs_pow, sq_abs]
          nlinarith [abs_nonneg (avgF R k ω), sq_abs (avgF R k ω)])
    rw [← integral_finsetSum _ fun k _ => hintA k]
    have hA := hLRO ((Fintype.piFinset (fun _ : Fin d => Finset.range R)).image ι)
    rw [Finset.card_image_of_injective _ hιinj, hcard] at hA
    push_cast at hA
    have hpt : ∀ ω : fssIVConfig d N, ∑ k, (avgF R k ω) ^ 2 =
        (((R : ℝ) ^ d) ^ 2)⁻¹ * ∑ k, (∑ z ∈ (Fintype.piFinset
          (fun _ : Fin d => Finset.range R)).image ι, (ω z k : ℝ)) ^ 2 := by
      intro ω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image fun a _ b _ h => hιinj h]
      simp only [avgF]
      rw [mul_pow, inv_pow]
    simp only [hpt]
    rw [integral_const_mul]
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith
  · -- projection identity on `ℤ^d`-invariant sets
    have hμA : μ A ≠ ⊤ := measure_ne_top μ A
    let v : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA (1 : ℝ)
    have hvT : ∀ n, T n v = v := by
      intro n
      refine Lp.ext ?_
      filter_upwards [e1 n v,
        (hθ (ι n)).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hA)
          (hμs := hμA) (c := (1 : ℝ))),
        indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA) (c := (1 : ℝ)),
        Filter.eventuallyEqSet_iff.mp (hpre (ι n))] with ω h1 h2 h3 h4
      rw [h1, h2, h3]
      have h4' : θ (ι n) ω ∈ A ↔ ω ∈ A := h4
      simp only [Function.comp_apply, Set.indicator]
      by_cases hω : ω ∈ A
      · simp [hω, h4'.mpr hω]
      · have hθω : θ (ι n) ω ∉ A := fun h => hω (h4'.mp h)
        simp [hω, hθω]
    have hproj := hyorth k v hvT
    rw [inner_sub_right, sub_eq_zero, L2.inner_indicatorConstLp_one,
      L2.inner_indicatorConstLp_one] at hproj
    rw [← hproj]
    exact (integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (hmem 0 k)))).symm

/-- **Mean ergodic theorem on `ℤ^d`** for the infinite-volume state, with the long-range-order
lower bound. Let `μ` be a probability measure on infinite-volume configurations that is invariant
under all lattice shifts and has long-range order `E_μ|Σ_{z∈A} ω_z|² ≥ |A|²/2` for every finite
`A ⊂ ℤ^d`. Then the box averages `m_R = R^{-d} Σ_{n ∈ {0,…,R-1}^d} ω_n` converge in `L²(μ)` to an
empirical magnetization `m̄` that is invariant (a.e.) under every shift of `ℤ^d`, with
`E_μ |m̄|² ≥ 1/2`, and `∫_A ω_0 dμ = ∫_A m̄ dμ` for every `ℤ^d`-invariant event `A` (`m̄` is the
projection of `ω_0` onto the shift-invariant functions). -/
theorem fssIVLimit_meanErgodic {N : ℕ} (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ)
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ m : fssIVConfig d N → Fin N → ℝ,
      (∀ k, AEStronglyMeasurable (fun ω => m ω k) μ) ∧
      (∀ k (t : Fin d → ℤ), (fun ω => m (fun z => ω (z + t)) k) =ᵐ[μ] fun ω => m ω k) ∧
      (∀ k, Tendsto (fun R : ℕ => ∫ ω, (((R : ℝ) ^ d)⁻¹ *
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), (ω (fun i => (n i : ℤ)) k : ℝ) -
          m ω k) ^ 2 ∂μ) atTop (𝓝 0)) ∧
      1 / 2 ≤ ∫ ω, ∑ k, (m ω k) ^ 2 ∂μ ∧
      (∀ k (A : Set (fssIVConfig d N)), MeasurableSet A →
        (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) →
          ∫ ω in A, (ω 0 k : ℝ) ∂μ = ∫ ω in A, m ω k ∂μ) := by
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := fssIV_meanErgodic_core μ hinv hLRO
  exact ⟨fun ω k => y k ω, fun k => Lp.aestronglyMeasurable (y k), hy1, hy2, hy3, hy4⟩

/-- Conditioning a shift-invariant measure on a shift-invariant event gives a shift-invariant
measure. -/
private theorem fssIV_cond_map {α : Type*} [MeasurableSpace α] {μ : Measure α} {θ : α → α}
    (hθ : MeasurePreserving θ μ μ) {A : Set α} (hA : MeasurableSet A) (hpre : θ ⁻¹' A =ᵐ[μ] A) :
    (ProbabilityTheory.cond μ A).map θ = ProbabilityTheory.cond μ A := by
  have h := (hθ.restrict_preimage hA).map_eq
  rw [Measure.restrict_congr_set hpre] at h
  rw [ProbabilityTheory.cond, Measure.map_smul, h]
  exact hθ.measurable.aemeasurable

/-- **Spontaneous magnetization** by conditioning on the empirical magnetization (route (a)).
Under the hypotheses of `fssIVLimit_meanErgodic` there are a component `k` and a measurable event
`A` of positive probability, invariant (up to null sets) under every shift of `ℤ^d`, such that
the conditioned state `μ(· | A)` is invariant under all shifts of `ℤ^d` and has nonzero
magnetization at the origin: `⟨ω_0^k⟩_{μ(·|A)} ≠ 0`. -/
theorem fssIVLimit_spontaneousMagnetization {N : ℕ} (μ : Measure (fssIVConfig d N))
    [IsProbabilityMeasure μ]
    (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ)
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ k : Fin N, ∃ A : Set (fssIVConfig d N), MeasurableSet A ∧ 0 < μ A ∧
      (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) ∧
      (∀ t : Fin d → ℤ, (ProbabilityTheory.cond μ A).map (fun ω z => ω (z + t)) =
        ProbabilityTheory.cond μ A) ∧
      ∫ ω, (ω 0 k : ℝ) ∂(ProbabilityTheory.cond μ A) ≠ 0 := by
  obtain ⟨y, hinvy, -, hlow, horth⟩ := fssIV_meanErgodic_core μ hinv hLRO
  set θ : (Fin d → ℤ) → fssIVConfig d N → fssIVConfig d N := fun t ω z => ω (z + t)
    with hθdef
  have hθc : ∀ t, Continuous (θ t) := fun t => continuous_pi fun z => continuous_apply (z + t)
  have hθ : ∀ t, MeasurePreserving (θ t) μ μ := fun t => ⟨(hθc t).measurable, hinv t⟩
  obtain ⟨k, A, hA, hpos, hpreA, hne⟩ : ∃ k : Fin N, ∃ A : Set (fssIVConfig d N),
      MeasurableSet A ∧ 0 < μ A ∧ (∀ t, θ t ⁻¹' A =ᵐ[μ] A) ∧
      ∫ ω in A, (ω 0 k : ℝ) ∂μ ≠ 0 := by
    have hint : ∀ k, Integrable (fun ω => (y k ω) ^ 2) μ := fun k =>
      (Lp.memLp (y k)).integrable_sq
    obtain ⟨k, hk⟩ : ∃ k, 0 < ∫ ω, (y k ω) ^ 2 ∂μ := by
      by_contra hcon
      push Not at hcon
      rw [integral_finsetSum _ fun k _ => hint k] at hlow
      have := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hcon k
      linarith
    have hae := Lp.aestronglyMeasurable (y k)
    obtain ⟨h, hhsm, hyh⟩ : ∃ h : fssIVConfig d N → ℝ, StronglyMeasurable h ∧
        (y k : fssIVConfig d N → ℝ) =ᵐ[μ] h :=
      ⟨hae.mk _, hae.stronglyMeasurable_mk, hae.ae_eq_mk⟩
    have hhm : Measurable h := hhsm.measurable
    have hinvh : ∀ t, h ∘ θ t =ᵐ[μ] h := by
      intro t
      have h1 : h ∘ θ t =ᵐ[μ] (y k : fssIVConfig d N → ℝ) ∘ θ t :=
        (hθ t).quasiMeasurePreserving.ae_eq_comp hyh.symm
      exact h1.trans ((hinvy k t).trans hyh)
    have hhint : Integrable h μ :=
      ((Lp.memLp (y k)).integrable (by norm_num)).congr hyh
    have hpre : ∀ P : ℝ → Prop, (∀ r, Decidable (P r)) →
        ∀ t, θ t ⁻¹' {ω | P (h ω)} =ᵐ[μ] {ω | P (h ω)} := by
      intro P _ t
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hinvh t] with ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [show h (θ t ω) = h ω from hω]
    have hApos : MeasurableSet {ω | 0 < h ω} := measurableSet_lt measurable_const hhm
    have hAneg : MeasurableSet {ω | h ω < 0} := measurableSet_lt hhm measurable_const
    by_cases hμp : 0 < μ {ω | 0 < h ω}
    · refine ⟨k, _, hApos, hμp, hpre (fun r => 0 < r) (fun _ => inferInstance), ?_⟩
      rw [horth k _ hApos (hpre (fun r => 0 < r) (fun _ => inferInstance)),
        setIntegral_congr_ae hApos (Filter.Eventually.mono hyh fun ω hω _ => hω)]
      refine ne_of_gt ?_
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hApos fun ω hω => le_of_lt hω) hhint.integrableOn]
      rwa [Set.inter_eq_right.mpr fun ω hω => ne_of_gt hω]
    · have hμp0 : μ {ω | 0 < h ω} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hμp)
      have hμn : 0 < μ {ω | h ω < 0} := by
        by_contra hn
        have hμn0 : μ {ω | h ω < 0} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
        have hz : ∀ᵐ ω ∂μ, h ω = 0 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμp0,
            measure_eq_zero_iff_ae_notMem.mp hμn0] with ω h1 h2
          simp only [not_lt] at h1 h2
          linarith
        have : ∫ ω, (y k ω) ^ 2 ∂μ = 0 := by
          rw [integral_congr_ae (hyh.mono fun ω hω => by simp only [hω] :
            (fun ω => (y k ω) ^ 2) =ᵐ[μ] fun ω => h ω ^ 2)]
          rw [integral_congr_ae (hz.mono fun ω hω => by simp only [hω] :
            (fun ω => h ω ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) ^ 2)]
          simp
        linarith
      refine ⟨k, _, hAneg, hμn, hpre (fun r => r < 0) (fun _ => inferInstance), ?_⟩
      rw [horth k _ hAneg (hpre (fun r => r < 0) (fun _ => inferInstance)),
        setIntegral_congr_ae hAneg (Filter.Eventually.mono hyh fun ω hω _ => hω)]
      refine ne_of_lt ?_
      have hneg : 0 < ∫ ω in {ω | h ω < 0}, -h ω ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hAneg fun ω hω => le_of_lt (neg_pos.mpr hω))
          hhint.neg.integrableOn]
        rwa [Set.inter_eq_right.mpr fun ω hω => by
          simp only [Function.mem_support, ne_eq, neg_eq_zero]; exact ne_of_lt hω]
      rw [integral_neg] at hneg
      linarith
  refine ⟨k, A, hA, hpos, hpreA, fun t => fssIV_cond_map (hθ t) hA (hpreA t), ?_⟩
  have hc : ((μ A)⁻¹).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ A))
      (ENNReal.inv_ne_top.mpr hpos.ne')).ne'
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  exact mul_ne_zero hc hne

end Coelestis.CriticalPhenomena
