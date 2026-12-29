import Coelestis.GeneralRelativity.HawkingPenroseTransverse

/-!
# GR-45 · Hawking–Penrose compact level along null geodesics (screen space, `m = n - 2`)

Setting. An affinely parametrized null geodesic of an `n`-dimensional spacetime with tangent `k`.
Its screen space (the quotient `k^⊥ / ℝ k`) has dimension `m = n - 2`. Model assumption, the null
counterpart of the quadratic Fermi model of `HawkingPenroseTransverse`: in null coordinates
`(u, v, x)`, `x ∈ ℝ^m`, along the generator `x = 0, v = 0` (affine parameter `u`), the metric is taken
to second order in `x`,

`ds² = -2 du dv - ⟨K(u) x, x⟩ du² + |dx|²`,

where `K(u)` is the screen tidal tensor `K_ab = R_{a c b d} k^c k^d` (symmetric, `m × m`). Its Jacobi
equation along `x = 0` is `Y'' + K Y = 0`; `tr K = R_ab k^a k^b`, so the null convergence condition
reads `tr K ≥ 0`, and the null generic condition `k_[a R_b]cd[e k_f] k^c k^d ≠ 0` at a point reads
`K(u₀) ≠ 0`. Higher terms of the expansion in `x` are not formalized.

Index form. On screen variations `η` (components piecewise `C¹`, fixed ends: `VecAdmissibleVariation`)
the null index form `I(η) = ∫ (|η'|² - ⟨K η, η⟩)` is the round-4 `vecIndexForm` with `m = n - 2`.
The negative index form is therefore round-4 `vec_indexForm_neg_of_generic` (GR-45.12) at
`m = n - 2`; it is not restated. New here: `vec_indexForm_neg_of_generic_long`, every segment
containing a fixed one carries a negative variation (extension by zero, `vecIndexForm_extend`).

Model of maximizing (`NullScreenAchronal`). Curves of the family `u ↦ (u, v(u), ε η(u))` from
`(a, 0, 0)`. Such a curve is future-directed causal iff `2 v' ≥ ε² (|η'|² - ⟨K η, η⟩)` where
differentiable (`NullFamilyCausal`). A segment `[a, c]` of the generator counts as maximizing when,
for each admissible `η` and all small `ε`, no causal curve of the family meets the generator at
`u = c` strictly earlier (`v(c) < 0`) than the geodesic itself. This is the model reading of
"`q = (c, 0, 0)` is not in the chronological future of `p = (a, 0, 0)`"; that a causal curve reaching
`(c, v < 0, 0)` followed by the null segment along `∂_v` can be deformed into a timelike curve is not
formalized here. The fastest causal curve of the family (`nullFamily_fastest`) has
`v(c) = ε² I(η) / 2`, so the model condition forces `I ≥ 0`
(`vecIndexFormNonneg_of_nullScreenAchronal`).

`hawking_penrose_incomplete_of_compact_time_level_null`: the null form of GR-45.13. It calls the
host GR-45.2 directly, with `G` indexing inextendible null geodesics.

Not covered: derivation of the quadratic null Fermi form from a general Lorentzian metric;
non-graph variations; the deformation of a broken null curve into a timelike one; causal-line
extraction `hLine`.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory Matrix
open scoped Interval

variable {m : ℕ}

/-- The curve `u ↦ (u, v(u), ε η(u))` of the null quadratic model, started at `v(a) = 0`, is
future-directed causal on `[a, c]`: `2 v' ≥ |ε η'|² - ⟨K ε η, ε η⟩` off finitely many points. -/
def NullFamilyCausal (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) (η η' : ℝ → Fin m → ℝ)
    (ε : ℝ) (v v' : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc a c) ∧ v a = 0 ∧
    ∃ B : Finset ℝ, ∀ t ∈ Ioo a c, t ∉ B → HasDerivAt v (v' t) t ∧
      (ε • η' t) ⬝ᵥ (ε • η' t) - (K t *ᵥ (ε • η t)) ⬝ᵥ (ε • η t) ≤ 2 * v' t

/-- The null segment `[a, c]` is maximizing in the model: for each admissible screen variation and
all small `ε`, no causal curve of the family reaches the generator at `u = c` before `v = 0`. -/
def NullScreenAchronal (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' →
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v v' : ℝ → ℝ, NullFamilyCausal K a c η η' ε v v' → 0 ≤ v c

/-- Extension by zero of a piecewise `C¹` fixed-endpoint field to a larger interval. -/
theorem jacobiAdmissible_extend {a a₀ c₀ c : ℝ} (ha : a ≤ a₀) (hc : c₀ ≤ c) (hac₀ : a₀ < c₀)
    {η η' : ℝ → ℝ} (hAdm : JacobiAdmissibleVariation a₀ c₀ η η') :
    JacobiAdmissibleVariation a c (fun t => if t ∈ Ioo a₀ c₀ then η t else 0)
      (fun t => if t ∈ Ioo a₀ c₀ then η' t else 0) := by
  obtain ⟨hηc, hηa, hηc', ⟨B, hB⟩, M, hM⟩ := hAdm
  have hz : ∀ t, t ∉ Ioo a₀ c₀ → (if t ∈ Ioo a₀ c₀ then η t else 0) = 0 := fun t ht => by
    simp [ht]
  have hon : EqOn (fun t => if t ∈ Ioo a₀ c₀ then η t else 0) η (Icc a₀ c₀) := fun t ht => by
    by_cases h : t ∈ Ioo a₀ c₀
    · simp [h]
    · rcases eq_or_lt_of_le ht.1 with h1 | h1
      · simp [← h1, hηa]
      rcases eq_or_lt_of_le ht.2 with h2 | h2
      · simp [h2, hηc']
      · exact absurd ⟨h1, h2⟩ h
  refine ⟨?_, hz a fun h => by linarith [h.1], hz c fun h => by linarith [h.2],
    ⟨B ∪ {a₀, c₀}, fun t ht htB => ?_⟩, max M 0, fun t _ => ?_⟩
  · have h1 : ContinuousOn (fun t => if t ∈ Ioo a₀ c₀ then η t else 0) (Icc a a₀) :=
      continuousOn_const.congr fun t ht => hz t fun h => by linarith [h.1, ht.2]
    have h3 : ContinuousOn (fun t => if t ∈ Ioo a₀ c₀ then η t else 0) (Icc c₀ c) :=
      continuousOn_const.congr fun t ht => hz t fun h => by linarith [h.2, ht.1]
    rw [← Icc_union_Icc_eq_Icc ha (hac₀.le.trans hc), ← Icc_union_Icc_eq_Icc hac₀.le hc]
    exact h1.union_of_isClosed ((hηc.congr hon).union_of_isClosed h3 isClosed_Icc isClosed_Icc)
      isClosed_Icc (isClosed_Icc.union isClosed_Icc)
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at htB
    obtain ⟨htB, hta, htc⟩ := htB
    beta_reduce
    -- outside `[a₀, c₀]` both fields vanish near `t`
    have hzero : (∀ᶠ s in 𝓝 t, s ∉ Ioo a₀ c₀) →
        HasDerivAt (fun t => if t ∈ Ioo a₀ c₀ then η t else 0)
          (if t ∈ Ioo a₀ c₀ then η' t else 0) t ∧
          ContinuousAt (fun t => if t ∈ Ioo a₀ c₀ then η' t else 0) t := fun hev => by
      have hnot : t ∉ Ioo a₀ c₀ := hev.self_of_nhds
      have hd0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      simp only [hnot, ↓reduceIte]
      have hc0 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t := continuousAt_const
      refine ⟨hd0.congr_of_eventuallyEq ?_, hc0.congr ?_⟩ <;>
        exact hev.mono fun s hs => by simp [hs]
    rcases lt_or_gt_of_ne hta with h1 | h1
    · exact hzero ((gt_mem_nhds h1).mono fun s hs h => by linarith [h.1])
    rcases lt_or_gt_of_ne htc with h2 | h2
    · have hin : t ∈ Ioo a₀ c₀ := ⟨h1, h2⟩
      have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo a₀ c₀ := isOpen_Ioo.mem_nhds hin
      obtain ⟨hd, hcont⟩ := hB t hin htB
      simp only [hin, ↓reduceIte]
      exact ⟨hd.congr_of_eventuallyEq (hev.mono fun s hs => by simp [hs]),
        hcont.congr (hev.mono fun s hs => by simp [hs])⟩
    · exact hzero ((lt_mem_nhds h2).mono fun s hs h => by linarith [h.2])
  · dsimp only
    split_ifs with h
    · exact (hM t (Ioo_subset_Icc_self h)).trans (le_max_left _ _)
    · simp

/-- Extension by zero of an admissible vector variation to a larger interval keeps it admissible
and does not change its index form. -/
theorem vecIndexForm_extend {K : ℝ → Matrix (Fin m) (Fin m) ℝ} {a a₀ c₀ c : ℝ} (ha : a ≤ a₀)
    (hc : c₀ ≤ c) (hac₀ : a₀ < c₀) {η η' : ℝ → Fin m → ℝ}
    (hAdm : VecAdmissibleVariation a₀ c₀ η η') :
    VecAdmissibleVariation a c (fun t => if t ∈ Ioo a₀ c₀ then η t else 0)
        (fun t => if t ∈ Ioo a₀ c₀ then η' t else 0) ∧
      vecIndexForm K a c (fun t => if t ∈ Ioo a₀ c₀ then η t else 0)
        (fun t => if t ∈ Ioo a₀ c₀ then η' t else 0) = vecIndexForm K a₀ c₀ η η' := by
  refine ⟨fun i => ?_, ?_⟩
  · have e1 : (fun t => (if t ∈ Ioo a₀ c₀ then η t else 0) i) =
        fun t => if t ∈ Ioo a₀ c₀ then η t i else 0 := by
      funext t; split_ifs <;> rfl
    have e2 : (fun t => (if t ∈ Ioo a₀ c₀ then η' t else 0) i) =
        fun t => if t ∈ Ioo a₀ c₀ then η' t i else 0 := by
      funext t; split_ifs <;> rfl
    show JacobiAdmissibleVariation a c (fun t => (if t ∈ Ioo a₀ c₀ then η t else 0) i)
      (fun t => (if t ∈ Ioo a₀ c₀ then η' t else 0) i)
    rw [e1, e2]
    exact jacobiAdmissible_extend ha hc hac₀ (hAdm i)
  · unfold vecIndexForm
    have hfun : (fun t => (if t ∈ Ioo a₀ c₀ then η' t else 0) ⬝ᵥ
        (if t ∈ Ioo a₀ c₀ then η' t else 0) - (K t *ᵥ (if t ∈ Ioo a₀ c₀ then η t else 0)) ⬝ᵥ
        (if t ∈ Ioo a₀ c₀ then η t else 0)) =
        (Ioo a₀ c₀).indicator (fun t => η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t) := by
      funext t; by_cases h : t ∈ Ioo a₀ c₀ <;> simp [h]
    rw [hfun, intervalIntegral.integral_of_le (ha.trans (hac₀.le.trans hc)),
      intervalIntegral.integral_of_le hac₀.le, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha hc)),
      integral_Ioc_eq_integral_Ioo]

/-- Focusing on long segments: under convergence `tr K ≥ 0` and the generic condition
`K(t₀) ≠ 0`, every segment containing a fixed segment `[a₀, c₀]` carries an admissible variation
with negative index form. With `m = n - 2` this is the null (screen-space) statement. -/
theorem vec_indexForm_neg_of_generic_long {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) (hSymm : ∀ t, (K t)ᵀ = K t) (hConvergence : ∀ t, 0 ≤ trace (K t))
    (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a₀ c₀, a₀ < c₀ ∧ ∀ a c, a ≤ a₀ → c₀ ≤ c → ∃ η η' : ℝ → Fin m → ℝ,
      VecAdmissibleVariation a c η η' ∧ vecIndexForm K a c η η' < 0 := by
  obtain ⟨a₀, c₀, hac₀, η, η', hAdm, hNeg⟩ :=
    vec_indexForm_neg_of_generic hK hSymm hConvergence hGeneric
  refine ⟨a₀, c₀, hac₀, fun a c ha hc => ?_⟩
  obtain ⟨hAdm', hEq⟩ := vecIndexForm_extend (K := K) ha hc hac₀ hAdm
  exact ⟨_, _, hAdm', hEq ▸ hNeg⟩

/-- The fastest causal curve of the family: `v(u) = (ε² / 2) ∫_a^u (|η'|² - ⟨K η, η⟩)` is causal,
and it reaches the generator at `v(c) = ε² I(η) / 2`. -/
theorem nullFamily_fastest {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K) {a c : ℝ}
    (hac : a < c) {η η' : ℝ → Fin m → ℝ} (hAdm : VecAdmissibleVariation a c η η') (ε : ℝ) :
    NullFamilyCausal K a c η η' ε
      (fun t => ε ^ 2 / 2 * ∫ s in a..t, (η' s ⬝ᵥ η' s - (K s *ᵥ η s) ⬝ᵥ η s))
      (fun t => ε ^ 2 / 2 * (η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)) := by
  set f : ℝ → ℝ := fun s => η' s ⬝ᵥ η' s - (K s *ᵥ η s) ⬝ᵥ η s with hf
  have hint : IntervalIntegrable f volume a c := vecAdmissible_integrand_intervalIntegrable hK hac hAdm
  choose B hB using fun i => (hAdm i).2.2.2.1
  set S : Set ℝ := Ioo a c \ ↑(Finset.univ.biUnion B) with hS
  have hfc : ∀ t ∈ S, ContinuousAt f t := fun t ht => by
    have hi : ∀ i, t ∉ B i := fun i h =>
      ht.2 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have hηc : ContinuousAt η t :=
      continuousAt_pi.2 fun i => (hB i t ht.1 (hi i)).1.continuousAt
    have hη'c : ContinuousAt η' t := continuousAt_pi.2 fun i => (hB i t ht.1 (hi i)).2
    have hΦ : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) × (Fin m → ℝ) =>
        p.2.2 ⬝ᵥ p.2.2 - (p.1 *ᵥ p.2.1) ⬝ᵥ p.2.1 :=
      ((continuous_snd.comp continuous_snd).dotProduct (continuous_snd.comp continuous_snd)).sub
        ((continuous_fst.matrix_mulVec (continuous_fst.comp continuous_snd)).dotProduct
          (continuous_fst.comp continuous_snd))
    exact hΦ.continuousAt.comp (f := fun t => (K t, η t, η' t))
      (hK.continuousAt.prodMk (hηc.prodMk hη'c))
  have hSopen : IsOpen S := isOpen_Ioo.sdiff (Finset.finite_toSet _).isClosed
  have hio : IntegrableOn f (uIcc a c) := by
    rw [uIcc_of_le hac.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hac.le).1 hint
  have hprim := intervalIntegral.continuousOn_primitive_interval hio
  rw [uIcc_of_le hac.le] at hprim
  refine ⟨continuousOn_const.mul hprim, by simp, Finset.univ.biUnion B, fun t ht htB => ⟨?_, ?_⟩⟩
  · have htS : t ∈ S := ⟨ht, htB⟩
    exact (intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (by rw [uIcc_of_le hac.le, uIcc_of_le ht.1.le]
                         exact Icc_subset_Icc le_rfl ht.2.le))
      ((hSopen.continuousOn_iff.2 fun x hx => hfc x hx).stronglyMeasurableAtFilter hSopen t htS)
      (hfc t htS)).const_mul (ε ^ 2 / 2)
  · apply le_of_eq
    simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul]
    ring

/-- Second-order necessary condition along a null geodesic in the quadratic model: a maximizing
null segment (`NullScreenAchronal`) has nonnegative index form on screen variations. -/
theorem vecIndexFormNonneg_of_nullScreenAchronal {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) {a c : ℝ} (hac : a < c) (hAchronal : NullScreenAchronal K a c) :
    VecIndexFormNonneg K a c := by
  intro η η' hAdm
  obtain ⟨ε, hε, hne⟩ := (((hAchronal η η' hAdm).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {x : ℝ | x ≠ 0} ∈ 𝓝[≠] (0 : ℝ))).exists
  have h := hε _ _ (nullFamily_fastest hK hac hAdm ε)
  have hε2 : 0 < ε ^ 2 / 2 := by have : ε ≠ 0 := hne; positivity
  exact (mul_nonneg_iff_of_pos_left hε2).1 h

/-- Hawking–Penrose incompleteness from a compact time level along null geodesics (null form of
GR-45.13): `G` indexes inextendible null geodesics with screen tidal tensor `screenTidal g`
(`m = n - 2`). Continuity and symmetry of the screen tidal tensor, the null convergence condition
`tr K ≥ 0`, the null generic condition `K ≠ 0` somewhere along complete null geodesics, and
achronality of every segment of a complete maximizing null geodesic in the quadratic model, with
the causal-line extraction `hLine` as the remaining input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_null {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (screenTidal : G → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (screenTidal g))
    (hSymmetric : ∀ g, complete g → ∀ t, (screenTidal g t)ᵀ = screenTidal g t)
    (hNullConvergence : ∀ g, complete g → ∀ t, 0 ≤ trace (screenTidal g t))
    (hNullGeneric : ∀ g, complete g → ∃ t, screenTidal g t ≠ 0)
    (hAchronal : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → NullScreenAchronal (screenTidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g :=
  hawking_penrose_incomplete_of_compact_time_level hTime axis hAxis hCoordinate hOrdered hCompact
    complete (fun g => complete g ∧ ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin m → ℝ,
      VecAdmissibleVariation a c η η' ∧ vecIndexForm (screenTidal g) a c η η' < 0) maximizing hLine
    (fun g hComplete => ⟨hComplete, vec_indexForm_neg_of_generic (hContinuous g hComplete)
      (hSymmetric g hComplete) (hNullConvergence g hComplete) (hNullGeneric g hComplete)⟩)
    (fun g ⟨hComplete, a, c, hac, η, η', hAdm, hNeg⟩ hMax =>
      absurd (vecIndexFormNonneg_of_nullScreenAchronal (hContinuous g hComplete) hac
        (hAchronal g hComplete hMax a c hac) η η' hAdm) (not_le.2 hNeg))

end Coelestis.GeneralRelativity
