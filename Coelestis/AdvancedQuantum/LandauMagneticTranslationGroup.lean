import Coelestis.AdvancedQuantum.LandauMagneticTranslationL2
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# QA-19 · Magnetic translations as a strongly continuous projective representation; the core `C_c^∞(ℝ²)`

Spinless particle of charge `e`, mass `m`, uniform field `B` in the plane, gauge
`A = (−α B y, (1 − α) B x)`; QA-46's magnetic translation
`(T_u ψ)(p) = e^{iφ_u(p)} ψ(p − u)`, `φ_u(x, y) = (eB/ħ)((1 − α) u₁ y − α u₂ x)`. Round 10
(`LandauMagneticTranslationL2`) realised each `T_u` as a unitary of `L²(ℝ²)`. Proved here:

1. `magneticTranslation_L2_strongContinuous`: for every gauge and every family of unitaries `U u`
   acting almost everywhere as `T_u`, the orbit `u ↦ U u f` is continuous for every `f ∈ L²(ℝ²)`;
2. `magneticTranslation_L2_projective`: `U 0 = 1` and `U u U v = e^{iω(u,v)} U (u + v)` with the
   explicit, gauge-dependent cocycle `ω(u, v) = (eB/ħ)(α u₁ v₂ − (1 − α) u₂ v₁)`
   (Landau gauge `α = 0`: `ω = −(eB/ħ) u₂ v₁`; symmetric gauge `α = ½`:
   `ω = (eB/2ħ)(u₁v₂ − u₂v₁)`);
3. `magneticTranslation_L2_representation`: such a family exists, so `u ↦ U u` is a strongly
   continuous projective unitary representation of `ℝ²` with multiplier `e^{iω}`;
4. `landauSchwartzHamiltonian_compactSupport_core`: the `L²` classes of smooth compactly supported
   functions form a core: the Landau Hamiltonian of `LandauSchwartzCore` (Landau gauge, domain
   `𝓢(ℝ²)`) restricted to `C_c^∞(ℝ²)` has the same closure as on `𝓢(ℝ²)`;
5. `landauSchwartzHamiltonian_compactSupport_essentiallySelfAdjoint`: hence, for `m, e, B > 0`,
   the Landau Hamiltonian on `C_c^∞(ℝ²)` is essentially self-adjoint.

**Assumptions.** None on `m, e, B` in 1–4; `m, e, B > 0` in 5 (inherited from the essential
self-adjointness on Schwartz space, QA-19.33). The gauge `α` is arbitrary in 1–3; the Hamiltonian
in 4–5 is the Landau-gauge one. The unitaries are characterised by their a.e. action.

**Proof sketch.** (1) For continuous compactly supported `g`, the differences `T_u g − T_{u₀} g`
with `|u − u₀| ≤ 1` are supported in the compact set `supp g + B̄(u₀, 1)`; the map
`u ↦ (T_u g)|_K` into `C(K, ℂ)` is continuous (curry of a jointly continuous map), and the
`L²` norm on `K` is bounded by `vol(K)^{1/2}` times the sup norm. Smooth compactly supported
functions are dense in `L²` (Mathlib `Lp.dense_hasCompactSupport_contDiff`) and the `U u` are
isometries, so an `ε/3` argument gives every `f`. (2) QA-46's composition law
`magneticTranslation_comp`, transported through a.e. equalities. (4) `C_c^∞ ⊆ 𝓢` and compactly
supported Schwartz functions are dense in the Schwartz topology (Mathlib
`SchwartzMap.dense_hasCompactSupport`); the map `s ↦ ([s], [H s])` is continuous from `𝓢` into
`L² × L²`, so the graph of `H` on `𝓢` lies in the closure of the graph on `C_c^∞`.

**Not covered.** Commutation with `H̄` in gauges `α ≠ 0`; Stone generators of the one-parameter
subgroups (the magnetic momenta); weak eigenfunctions in `𝒟'(ℝ²)`; spectral measure.

Catalogue: toward QA-19 (proposed QA-19.66–QA-19.70 in the round-11 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants Filter Topology
open scoped ContDiff Pointwise

namespace Coelestis.AdvancedQuantum

/-! ### Pointwise magnetic translation as a function of `(u, p)` -/

/-- `(u, p) ↦ (T_u g)(p)`. -/
private noncomputable def scF (α e B : ℝ) (g : ℝ × ℝ → ℂ) (u p : ℝ × ℝ) : ℂ :=
  magneticTranslation α e B u.1 u.2 (fun x y => g (x, y)) p.1 p.2

private lemma scF_eq (α e B : ℝ) (g : ℝ × ℝ → ℂ) (u p : ℝ × ℝ) :
    scF α e B g u p = cexp (I * (magneticPhase α e B u.1 u.2 p.1 p.2 : ℂ)) * g (p - u) := rfl

private lemma scF_eq' (α e B : ℝ) (g : ℝ × ℝ → ℂ) (u p : ℝ × ℝ) :
    scF α e B g u p =
      cexp (I * ((e * B / (ℏ : ℝ) * ((1 - α) * u.1 * p.2 - α * u.2 * p.1) : ℝ) : ℂ)) *
        g (p - u) := rfl

private lemma scF_congr (α e B : ℝ) (u : ℝ × ℝ) {g g' : ℝ × ℝ → ℂ} (h : g =ᵐ[volume] g') :
    (fun p => scF α e B g u p) =ᵐ[volume] fun p => scF α e B g' u p := by
  filter_upwards [(measurePreserving_sub_right volume u).quasiMeasurePreserving.ae_eq_comp h]
    with p hp
  simp only [Function.comp_apply] at hp
  rw [scF_eq, scF_eq, hp]

/-- `(T_u g)(p)` as a continuous function of `(u, p) ∈ ℝ² × K`. -/
private noncomputable def scΦ (α e B : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) (K : Set (ℝ × ℝ)) :
    C((ℝ × ℝ) × K, ℂ) :=
  ContinuousMap.mk (fun q => scF α e B g q.1 q.2) (by simp only [scF_eq']; fun_prop)

private lemma scΦ_bound (α e B : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {K : Set (ℝ × ℝ)}
    [CompactSpace K] (u u₀ p : ℝ × ℝ) (hp : p ∈ K) :
    ‖scF α e B g u p - scF α e B g u₀ p‖ ≤
      ‖(scΦ α e B hg K).curry u - (scΦ α e B hg K).curry u₀‖ := by
  have h := ((scΦ α e B hg K).curry u - (scΦ α e B hg K).curry u₀).norm_coe_le_norm ⟨p, hp⟩
  have hpt : ((scΦ α e B hg K).curry u - (scΦ α e B hg K).curry u₀) ⟨p, hp⟩ =
      scF α e B g u p - scF α e B g u₀ p := by
    rw [_root_.sub_apply, ContinuousMap.curry_apply, ContinuousMap.curry_apply]
    rfl
  rw [hpt] at h
  exact h

private lemma scF_support (α e B : ℝ) {g : ℝ × ℝ → ℂ} (u₀ u : ℝ × ℝ)
    (hu : u ∈ Metric.closedBall u₀ 1) (p : ℝ × ℝ)
    (hp : scF α e B g u p - scF α e B g u₀ p ≠ 0) :
    p ∈ tsupport g + Metric.closedBall u₀ 1 := by
  have key : ∀ v ∈ Metric.closedBall u₀ 1, scF α e B g v p ≠ 0 →
      p ∈ tsupport g + Metric.closedBall u₀ 1 := by
    intro v hv hne
    have hgp : g (p - v) ≠ 0 := by
      intro h0
      apply hne
      rw [scF_eq, h0, mul_zero]
    exact Set.mem_add.2 ⟨p - v, subset_tsupport g hgp, v, hv, sub_add_cancel p v⟩
  by_cases h : scF α e B g u p = 0
  · refine key u₀ (Metric.mem_closedBall_self zero_le_one) ?_
    intro h0
    rw [h, h0, sub_self] at hp
    exact hp rfl
  · exact key u hu h

private lemma scF_eLpNorm_le (α e B : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    {K : Set (ℝ × ℝ)} [CompactSpace K] (hK : IsCompact K) (u₀ : ℝ × ℝ)
    (hKdef : K = tsupport g + Metric.closedBall u₀ 1) (u : ℝ × ℝ) (hu : u ∈ Metric.closedBall u₀ 1) :
    eLpNorm (fun p => scF α e B g u p - scF α e B g u₀ p) 2 volume ≤
      (volume.restrict K) Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal ‖(scΦ α e B hg K).curry u - (scΦ α e B hg K).curry u₀‖ := by
  have hc : Continuous fun p => scF α e B g u p - scF α e B g u₀ p := by
    simp only [scF_eq']
    fun_prop
  have hmeas : AEStronglyMeasurable (fun p => scF α e B g u p - scF α e B g u₀ p) volume :=
    hc.aestronglyMeasurable
  have hsub : (fun p => scF α e B g u p - scF α e B g u₀ p).support ⊆ K := by
    intro p hp
    rw [hKdef]
    exact scF_support α e B u₀ u hu p hp
  rw [← eLpNorm_restrict_eq_of_support_subset hmeas hsub]
  refine eLpNorm_le_of_ae_bound hmeas.restrict ?_
  refine (ae_restrict_iff' hK.isClosed.measurableSet).2 (Eventually.of_forall fun p hp => ?_)
  exact scΦ_bound α e B hg u u₀ p hp

/-- `L²` continuity of the orbit of a continuous compactly supported function. -/
private lemma scF_tendsto (α e B : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (u₀ : ℝ × ℝ) :
    Tendsto (fun u => eLpNorm (fun p => scF α e B g u p - scF α e B g u₀ p) 2 volume)
      (𝓝 u₀) (𝓝 0) := by
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℝ × ℝ), K = tsupport g + Metric.closedBall u₀ 1 := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸ hgc.isCompact.add (isCompact_closedBall u₀ 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hdl : Tendsto (fun u => ‖(scΦ α e B hg K).curry u - (scΦ α e B hg K).curry u₀‖)
      (𝓝 u₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((scΦ α e B hg K).curry.continuous.tendsto u₀)
  have hC : (volume.restrict K) Set.univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have hlim := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hdl) (Or.inr hC)
  rw [ENNReal.ofReal_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.closedBall_mem_nhds u₀ one_pos] with u hu
  exact scF_eLpNorm_le α e B hg hK u₀ hKdef u hu

/-! ### Strong continuity and the projective representation -/

/-- **Strong continuity of the magnetic translations.** For every gauge `α` and all `e, B`, every
family of unitaries `U u` of `L²(ℝ²)` acting almost everywhere as the magnetic translations `T_u`
is strongly continuous: `u ↦ U u f` is continuous for every `f ∈ L²(ℝ²)`. -/
theorem magneticTranslation_L2_strongContinuous (α e B : ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U u f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B u.1 u.2 (fun x y => f (x, y)) p.1 p.2)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Continuous fun u : ℝ × ℝ => U u f := by
  have hgood : ∀ h : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∃ g : ℝ × ℝ → ℂ, (h : ℝ × ℝ → ℂ) =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g) →
        Continuous fun u : ℝ × ℝ => U u h := by
    rintro h ⟨g, hhg, hgc, hgs⟩
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (scF_tendsto α e B hgs.continuous hgc u₀).congr' (Eventually.of_forall fun u => ?_)
    apply eLpNorm_congr_ae
    have h1 : (U u h : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => scF α e B g u p :=
      (hU u h).trans (scF_congr α e B u hhg)
    have h2 : (U u₀ h : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => scF α e B g u₀ p :=
      (hU u₀ h).trans (scF_congr α e B u₀ hhg)
    exact (h1.sub h2).symm
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure (ℝ × ℝ)))
    (p := 2) ENNReal.ofNat_ne_top
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨h, hh, hfh⟩ := Metric.mem_closure_iff.1 (hd f) (ε / 3) (by positivity)
  obtain ⟨r, hr, hr'⟩ := Metric.continuous_iff.1 (hgood h hh) u₀ (ε / 3) (by positivity)
  refine ⟨r, hr, fun u hu => ?_⟩
  have h1 : dist (U u f) (U u h) < ε / 3 := by rw [LinearIsometryEquiv.dist_map]; exact hfh
  have h2 := hr' u hu
  have h3 : dist (U u₀ h) (U u₀ f) < ε / 3 := by
    rw [LinearIsometryEquiv.dist_map, dist_comm]; exact hfh
  calc dist (U u f) (U u₀ f)
      ≤ dist (U u f) (U u h) + dist (U u h) (U u₀ h) + dist (U u₀ h) (U u₀ f) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- **Projective representation.** For every gauge `α` and all `e, B`, a family of unitaries
`U u` of `L²(ℝ²)` acting almost everywhere as the magnetic translations `T_u` satisfies `U 0 = 1`
and `U u (U v f) = e^{iω(u,v)} U (u + v) f` with the gauge-dependent cocycle
`ω(u, v) = (eB/ħ)(α u₁ v₂ − (1 − α) u₂ v₁)`. -/
theorem magneticTranslation_L2_projective (α e B : ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U u f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B u.1 u.2 (fun x y => f (x, y)) p.1 p.2) :
    U 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∧
    ∀ (u v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      U u (U v f) = cexp (I * ((e * B / (ℏ : ℝ) * (α * u.1 * v.2 - (1 - α) * u.2 * v.1) : ℝ) : ℂ)) •
        U (u + v) f := by
  refine ⟨?_, fun u v f => ?_⟩
  · ext1 f
    change U 0 f = f
    apply Lp.ext
    filter_upwards [hU 0 f] with p hp
    rw [hp]
    simp [magneticTranslation, magneticPhase]
  · apply Lp.ext
    filter_upwards [hU u (U v f), scF_congr α e B u (hU v f),
      Lp.coeFn_smul (cexp (I * ((e * B / (ℏ : ℝ) * (α * u.1 * v.2 - (1 - α) * u.2 * v.1) : ℝ) : ℂ)))
        (U (u + v) f), hU (u + v) f] with p h1 h2 h3 h4
    refine h1.trans (h2.trans ?_)
    rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    show magneticTranslation α e B u.1 u.2
        (magneticTranslation α e B v.1 v.2 (fun x y => f (x, y))) p.1 p.2 = _
    rw [magneticTranslation_comp]
    simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add]
    congr 2
    push_cast
    ring

/-- **Strongly continuous projective unitary representation.** For every gauge `α` and all
`e, B` there is a family `U` of unitaries of `L²(ℝ²)` acting almost everywhere as the magnetic
translations, with `U 0 = 1`, `U u U v = e^{iω(u,v)} U (u + v)`,
`ω(u, v) = (eB/ħ)(α u₁ v₂ − (1 − α) u₂ v₁)`, and `u ↦ U u f` continuous for every `f`. -/
theorem magneticTranslation_L2_representation (α e B : ℝ) :
    ∃ U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      (∀ (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U u f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => magneticTranslation α e B u.1 u.2 (fun x y => f (x, y)) p.1 p.2) ∧
      U 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∧
      (∀ (u v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
        U u (U v f) = cexp (I * ((e * B / (ℏ : ℝ) * (α * u.1 * v.2 - (1 - α) * u.2 * v.1) : ℝ) : ℂ)) •
          U (u + v) f) ∧
      ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), Continuous fun u : ℝ × ℝ => U u f := by
  choose U hU using fun u : ℝ × ℝ => magneticTranslation_L2_unitary α e B u.1 u.2
  obtain ⟨h0, hmul⟩ := magneticTranslation_L2_projective α e B U hU
  exact ⟨U, hU, h0, hmul, magneticTranslation_L2_strongContinuous α e B U hU⟩

/-! ### The core `C_c^∞(ℝ²)` -/

/-- The `L²` classes of smooth compactly supported functions. -/
private noncomputable def ccSub : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) where
  carrier := {f | ∃ g : ℝ × ℝ → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
    (f : ℝ × ℝ → ℂ) =ᵐ[volume] g}
  add_mem' := by
    rintro f f' ⟨g, hgc, hgs, hfg⟩ ⟨g', hgc', hgs', hfg'⟩
    refine ⟨g + g', hgc.add hgc', hgs.add hgs', ?_⟩
    filter_upwards [Lp.coeFn_add f f', hfg, hfg'] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]
  zero_mem' := by
    refine ⟨0, HasCompactSupport.zero, contDiff_const, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with p h1
    rw [h1]
  smul_mem' := by
    rintro c f ⟨g, hgc, hgs, hfg⟩
    refine ⟨fun p => c * g p, hgc.mul_left (f := fun _ => c), contDiff_const.mul hgs, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hfg] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]

private lemma sc_schwartzL2_ae (s : 𝓢(ℝ × ℝ, ℂ)) :
    (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s :=
  s.coeFn_toLp two_ne_zero volume

private lemma sc_mem_dom (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    schwartzL2 s ∈ (landauSchwartzHamiltonian m e B).domain := by
  rw [landauSchwartzHamiltonian_domain]
  exact LinearMap.mem_range_self _ s

private lemma sc_L_apply (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (x : (landauSchwartzHamiltonian m e B).domain)
    (hx : (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = schwartzL2 s) :
    landauSchwartzHamiltonian m e B x = schwartzL2 (schwartzLandauOp m e B s) := by
  have hs : x = schwartzL2Equiv s := Subtype.ext hx
  rw [hs]
  change schwartzL2 (schwartzLandauOp m e B (schwartzL2Equiv.symm (schwartzL2Equiv s))) = _
  rw [LinearEquiv.symm_apply_apply]

private lemma ccSub_le (m e B : ℝ) : ccSub ≤ (landauSchwartzHamiltonian m e B).domain := by
  rintro f ⟨g, hgc, hgs, hfg⟩
  have hf : f = schwartzL2 (hgc.toSchwartzMap hgs) :=
    Lp.ext (hfg.trans (sc_schwartzL2_ae (hgc.toSchwartzMap hgs)).symm)
  rw [hf]
  exact sc_mem_dom m e B _

private lemma cc_closure_eq (m e B : ℝ) :
    ((landauSchwartzHamiltonian m e B).domRestrict ccSub).closure =
      (landauSchwartzHamiltonian m e B).closure := by
  set L := landauSchwartzHamiltonian m e B with hLdef
  have hcl : L.IsClosable :=
    (landauSchwartzHamiltonian_isSymmetric m e B).isClosable
      (landauSchwartzHamiltonian_hasDenseDomain m e B)
  have hcl₀ : (L.domRestrict ccSub).IsClosable := hcl.leIsClosable LinearPMap.domRestrict_le
  refine le_antisymm (hcl.closure_mono LinearPMap.domRestrict_le) (LinearPMap.le_of_le_graph ?_)
  rw [← hcl.graph_closure_eq_closure_graph, ← hcl₀.graph_closure_eq_closure_graph]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  -- the Schwartz graph lies in the closure of the `C_c^∞` graph
  let Φ : 𝓢(ℝ × ℝ, ℂ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) × Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    fun s => (schwartzL2 s, schwartzL2 (schwartzLandauOp m e B s))
  have hΦ : Continuous Φ := by
    have h1 := schwartzL2.continuous
    have h2 := (schwartzL2.comp (schwartzLandauOp m e B)).continuous
    exact h1.prodMk h2
  have hmaps : Set.MapsTo Φ {s : 𝓢(ℝ × ℝ, ℂ) | HasCompactSupport (s : ℝ × ℝ → ℂ)}
      ((L.domRestrict ccSub).graph : Set _) := by
    intro s hs
    have hS : schwartzL2 s ∈ ccSub := ⟨s, hs, s.smooth ⊤, sc_schwartzL2_ae s⟩
    have hD : schwartzL2 s ∈ (L.domRestrict ccSub).domain := ⟨hS, sc_mem_dom m e B s⟩
    refine (LinearPMap.mem_graph_iff _).2 ⟨⟨schwartzL2 s, hD⟩, rfl, ?_⟩
    have h1 : L.domRestrict ccSub ⟨schwartzL2 s, hD⟩ = L ⟨schwartzL2 s, sc_mem_dom m e B s⟩ :=
      LinearPMap.domRestrict_apply rfl
    rw [h1]
    exact sc_L_apply m e B s _ rfl
  rintro ⟨x, z⟩ hxz
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hxz
  obtain ⟨s, hs⟩ := id y.2
  have hys : (y : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = schwartzL2 s := hs.symm
  have hq : (x, z) = Φ s := by
    simp only at hy1 hy2
    rw [← hy1, ← hy2, sc_L_apply m e B s y hys, hys]
  rw [hq, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact map_mem_closure hΦ (SchwartzMap.dense_hasCompactSupport s) hmaps

/-- **`C_c^∞(ℝ²)` is a core for the Landau Hamiltonian.** For all `m, e, B`, the `L²` classes
of smooth compactly supported functions form a submodule `S` contained in the Schwartz domain of
the Landau-gauge Hamiltonian `landauSchwartzHamiltonian m e B`; the restriction of that operator to
`S` has the same closure as the operator on `𝓢(ℝ²)`, and `S` is a core of the closure. -/
theorem landauSchwartzHamiltonian_compactSupport_core (m e B : ℝ) :
    ∃ S : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), f ∈ S ↔ ∃ g : ℝ × ℝ → ℂ,
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (f : ℝ × ℝ → ℂ) =ᵐ[volume] g) ∧
      S ≤ (landauSchwartzHamiltonian m e B).domain ∧
      ((landauSchwartzHamiltonian m e B).domRestrict S).closure =
        (landauSchwartzHamiltonian m e B).closure ∧
      (landauSchwartzHamiltonian m e B).closure.HasCore S := by
  set L := landauSchwartzHamiltonian m e B with hLdef
  have hle := ccSub_le m e B
  have hceq := cc_closure_eq m e B
  refine ⟨ccSub, fun f => Iff.rfl, hle, hceq, ⟨hle.trans L.le_closure.1, ?_⟩⟩
  have hres : L.closure.domRestrict ccSub = L.domRestrict ccSub := by
    apply LinearPMap.ext
    · rw [LinearPMap.domRestrict_domain, LinearPMap.domRestrict_domain,
        inf_eq_left.2 hle, inf_eq_left.2 (hle.trans L.le_closure.1)]
    · intro x hx hx'
      have hxD : x ∈ L.domain := (Submodule.mem_inf.1 hx').2
      have h1 : L.closure.domRestrict ccSub ⟨x, hx⟩ = L.closure ⟨x, L.le_closure.1 hxD⟩ :=
        LinearPMap.domRestrict_apply rfl
      have h2 : L ⟨x, hxD⟩ = L.closure ⟨x, L.le_closure.1 hxD⟩ := L.le_closure.2 rfl
      have h3 : L.domRestrict ccSub ⟨x, hx'⟩ = L ⟨x, hxD⟩ := LinearPMap.domRestrict_apply rfl
      rw [h1, h3, h2]
  rw [hres, hceq]

/-- **Essential self-adjointness on `C_c^∞(ℝ²)`.** For `m, e, B > 0` the Landau-gauge
Hamiltonian restricted to the `L²` classes of smooth compactly supported functions is essentially
self-adjoint, with the same closure as on `𝓢(ℝ²)`. -/
theorem landauSchwartzHamiltonian_compactSupport_essentiallySelfAdjoint (m e B : ℝ)
    (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) :
    ∃ S : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), f ∈ S ↔ ∃ g : ℝ × ℝ → ℂ,
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (f : ℝ × ℝ → ℂ) =ᵐ[volume] g) ∧
      ((landauSchwartzHamiltonian m e B).domRestrict S).IsEssentiallySelfAdjoint ∧
      ((landauSchwartzHamiltonian m e B).domRestrict S).closure =
        (landauSchwartzHamiltonian m e B).closure := by
  obtain ⟨S, hS, -, hceq, -⟩ := landauSchwartzHamiltonian_compactSupport_core m e B
  refine ⟨S, hS, ?_, hceq⟩
  have h := landauSchwartzHamiltonian_isEssentiallySelfAdjoint m e B hMass hCharge hField
  change IsSelfAdjoint _
  rw [hceq]
  exact h

end Coelestis.AdvancedQuantum
