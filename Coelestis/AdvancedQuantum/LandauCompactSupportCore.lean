import Coelestis.AdvancedQuantum.LandauLevelEigenspace
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# QA-19 · `C_c^∞(ℝ²)` is a core of the α-gauge Landau Hamiltonian; weak eigenfunctions tested on `C_c^∞`

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). `H̄` is the closure of the Landau-gauge
Hamiltonian on `𝓢(ℝ²)`; `H_α = G H̄ G⁻¹` with the gauge unitary `G = e^{−iκxy}`, `κ = αeB/ħ`
(round 12); `L_α` is the α-gauge differential operator on the Schwartz classes, essentially
self-adjoint with closure `H_α` (round 13). Proved here (`m, e, B > 0`, every gauge `α`):

1. `landauGaugeHamiltonian_compactSupport_core`: the `L²` classes of smooth compactly supported
   functions form a submodule `S ≤ dom L_α`; the restriction `L_α|_S` (the differential operator on
   `C_c^∞(ℝ²)`) has closure `H_α`, is essentially self-adjoint, and `S` is a core of `H_α`.
   For `α = 0` this is round 11's `landauSchwartzHamiltonian_compactSupport_core`;
2. `landauGaugeHamiltonian_weakEigenfunction_compactSupport`: if `ψ ∈ L²(ℝ²)` satisfies
   `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every smooth compactly supported `φ` (`H_α φ` the pointwise
   differential expression), then `ψ ∈ dom H_α`, `H_α ψ = E ψ`, and for `ψ ≠ 0`, `E` is a Landau
   level `ħω_c(n + 1/2)` and `ψ` lies in the closed span of `{G Ψ_{n,j}}_j` for every planar basis.

**Proof sketch.** With the Schwartz automorphism `S_α` of round 12, `H_α` acts on `𝓢` as the
continuous linear map `T_α = S_α ∘ H_0 ∘ S_α⁻¹ : 𝓢 → 𝓢`, so `φ ↦ ([φ], [T_α φ])` is continuous
from `𝓢` into `L² × L²`. Compactly supported Schwartz functions are dense in `𝓢` (Mathlib
`SchwartzMap.dense_hasCompactSupport`, proved by the cutoffs `χ(·/R) φ`). (1) The graph of `L_α`
lies in the closure of the graph of `L_α|_S`; with round 13 (`closure L_α = H_α`, essentially
self-adjoint) this gives the closure, the core and essential self-adjointness. (2) Both sides of
the weak equation are continuous in `φ ∈ 𝓢` (inner products with `ψ` in `L²`), so the equation
on `C_c^∞` extends to all of `𝓢`, and round 16's `landauGaugeHamiltonian_weakEigenfunction`
applies.

**Assumptions.** All explicit: `m, e, B > 0` (needed for `H_α`, round 13); in (2) the gauge clause
for `G`, the domain/action clauses for `H`, the weak equation as Bochner integrals for every
smooth compactly supported `φ`, `ψ ∈ L²(ℝ²)`.

**Not covered.** Weak eigenfunctions in `L²_loc`/`𝒟'(ℝ²)` (local elliptic regularity); the direct
graph-norm cutoff estimate `‖H_α(φ − χ_R φ)‖ → 0` is not written out here (it is subsumed by
Mathlib's Schwartz-topology density and the continuity of `T_α`).

Catalogue: toward QA-19 (proposed numbering after QA-19.84 in the round-17 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants Filter Topology
open QuantumMechanics.OneDimension
open scoped InnerProductSpace LinearPMap ContDiff

namespace Coelestis.AdvancedQuantum

/-- The `L²` classes of smooth compactly supported functions. -/
private noncomputable def ck_cc : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) where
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

private lemma ck_coe (s : 𝓢(ℝ × ℝ, ℂ)) : (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s :=
  s.coeFn_toLp two_ne_zero volume

/-- The α-gauge differential operator on `𝓢` is the continuous linear map `S_α H_0 S_α⁻¹`. -/
private lemma ck_T (α m e B : ℝ) : ∃ T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ),
    ∀ (φ : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ),
      magneticHamiltonian α m e B (fun x' y' => φ (x', y')) x y = T φ (x, y) := by
  obtain ⟨-, -, S, -, -, hH⟩ := landauGauge_unitary_schwartz α m e B
  refine ⟨S.toContinuousLinearMap ∘L schwartzLandauOp m e B ∘L S.symm.toContinuousLinearMap,
    fun φ x y => ?_⟩
  have h := hH (S.symm φ) x y
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  rfl

/-- `∫ ψ̄ g = ⟪ψ, [g]⟫` for a Schwartz function `g`. -/
private lemma ck_inner (ψ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (g : 𝓢(ℝ × ℝ, ℂ)) :
    ∫ p, starRingEnd ℂ (ψ p) * g p = ⟪ψ, schwartzL2 g⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ck_coe g] with p hp
  change _ = ⟪ψ p, (schwartzL2 g : ℝ × ℝ → ℂ) p⟫_ℂ
  rw [hp]
  simp [mul_comm]

/-- **`C_c^∞(ℝ²)` is a core of the α-gauge Landau Hamiltonian.** For every gauge `α` and
`m, e, B > 0`, with `G` the gauge unitary, `H = G H̄ G⁻¹` (domain/action clauses) and `L_α` the
α-gauge differential operator on the Schwartz classes (domain/action clauses), the `L²` classes
of smooth compactly supported functions form a submodule `S ≤ dom L_α` such that
`closure (L_α|_S) = H`, `L_α|_S` is essentially self-adjoint and `S` is a core of `H`. -/
theorem landauGaugeHamiltonian_compactSupport_core (α m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p) ∧
      ∃ H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain) ∧
        (∀ f (hf : f ∈ H.domain)
            (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
          H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) ∧
        ∃ Lα : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
          (∀ f, f ∈ Lα.domain ↔ ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = f) ∧
          (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (hs : schwartzL2 s ∈ Lα.domain),
            (Lα ⟨schwartzL2 s, hs⟩ : ℝ × ℝ → ℂ) =ᵐ[volume]
              fun p => magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2) ∧
          ∃ S : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
            (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), f ∈ S ↔ ∃ g : ℝ × ℝ → ℂ,
              HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (f : ℝ × ℝ → ℂ) =ᵐ[volume] g) ∧
            S ≤ Lα.domain ∧ (Lα.domRestrict S).closure = H ∧
            (Lα.domRestrict S).IsEssentiallySelfAdjoint ∧ H.HasCore S := by
  obtain ⟨G, hG, H, hDom, hAct, L, hLdom, hLact, hcl, hclH, hLess, -⟩ :=
    landauGaugeHamiltonian_schwartz_core α m e B hMass hCharge hField
  obtain ⟨T, hT⟩ := ck_T α m e B
  have hmem : ∀ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s ∈ L.domain := fun s => (hLdom _).2 ⟨s, rfl⟩
  have happ : ∀ (s : 𝓢(ℝ × ℝ, ℂ)) (x : L.domain),
      (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = schwartzL2 s → L x = schwartzL2 (T s) := by
    rintro s ⟨x, hx⟩ rfl
    refine Lp.ext ?_
    filter_upwards [hLact s hx, ck_coe (T s)] with p h1 h2
    rw [h1, h2, hT]
  have hle : ck_cc ≤ L.domain := by
    rintro f ⟨g, hgc, hgs, hfg⟩
    have hf : f = schwartzL2 (hgc.toSchwartzMap hgs) :=
      Lp.ext (hfg.trans (ck_coe (hgc.toSchwartzMap hgs)).symm)
    rw [hf]
    exact hmem _
  have hcl₀ : (L.domRestrict ck_cc).IsClosable := hcl.leIsClosable LinearPMap.domRestrict_le
  have hceq : (L.domRestrict ck_cc).closure = L.closure := by
    refine le_antisymm (hcl.closure_mono LinearPMap.domRestrict_le) (LinearPMap.le_of_le_graph ?_)
    rw [← hcl.graph_closure_eq_closure_graph, ← hcl₀.graph_closure_eq_closure_graph]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    let Φ : 𝓢(ℝ × ℝ, ℂ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) × Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
      fun s => (schwartzL2 s, schwartzL2 (T s))
    have hΦ : Continuous Φ := schwartzL2.continuous.prodMk (schwartzL2.comp T).continuous
    have hmaps : Set.MapsTo Φ {s : 𝓢(ℝ × ℝ, ℂ) | HasCompactSupport (s : ℝ × ℝ → ℂ)}
        ((L.domRestrict ck_cc).graph : Set _) := by
      intro s hs
      have hD : schwartzL2 s ∈ (L.domRestrict ck_cc).domain :=
        ⟨⟨s, hs, s.smooth ⊤, ck_coe s⟩, hmem s⟩
      refine (LinearPMap.mem_graph_iff _).2 ⟨⟨schwartzL2 s, hD⟩, rfl, ?_⟩
      have h1 : L.domRestrict ck_cc ⟨schwartzL2 s, hD⟩ = L ⟨schwartzL2 s, hmem s⟩ :=
        LinearPMap.domRestrict_apply rfl
      rw [h1]
      exact happ s _ rfl
    rintro ⟨x, z⟩ hxz
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hxz
    obtain ⟨s, hs⟩ := (hLdom _).1 y.2
    have hq : (x, z) = Φ s := by
      simp only at hy1 hy2
      rw [← hy1, ← hy2, happ s y hs.symm, ← hs]
    rw [hq, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact map_mem_closure hΦ (SchwartzMap.dense_hasCompactSupport s) hmaps
  refine ⟨G, hG, H, hDom, hAct, L, hLdom, hLact, ck_cc, fun f => Iff.rfl, hle,
    hceq.trans hclH, ?_, ⟨hle.trans (hclH ▸ L.le_closure.1), ?_⟩⟩
  · change IsSelfAdjoint _
    rw [hceq]
    exact hLess
  · have hres : L.closure.domRestrict ck_cc = L.domRestrict ck_cc := by
      apply LinearPMap.ext
      · rw [LinearPMap.domRestrict_domain, LinearPMap.domRestrict_domain,
          inf_eq_left.2 hle, inf_eq_left.2 (hle.trans L.le_closure.1)]
      · intro x hx hx'
        have hxD : x ∈ L.domain := (Submodule.mem_inf.1 hx').2
        have h1 : L.closure.domRestrict ck_cc ⟨x, hx⟩ = L.closure ⟨x, L.le_closure.1 hxD⟩ :=
          LinearPMap.domRestrict_apply rfl
        have h2 : L ⟨x, hxD⟩ = L.closure ⟨x, L.le_closure.1 hxD⟩ := L.le_closure.2 rfl
        have h3 : L.domRestrict ck_cc ⟨x, hx'⟩ = L ⟨x, hxD⟩ := LinearPMap.domRestrict_apply rfl
        rw [h1, h3, h2]
    rw [← hclH, hres, hceq]

/-- **Weak eigenfunctions tested on `C_c^∞` are eigenfunctions.** For every gauge `α` and
`m, e, B > 0`, let `G` act a.e. as the gauge phase `e^{−iκxy}` (`κ = αeB/ħ`) and `H` have domain
`G(dom H̄)` and act as `G H̄ G⁻¹`. If `ψ ∈ L²(ℝ²)` satisfies `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every
smooth compactly supported `φ` (`H_α φ` the pointwise differential expression), then `ψ ∈ dom H`
and `H ψ = E ψ`; if `ψ ≠ 0`, `E` is a Landau level `ħω_c(n + 1/2)` and, for every planar Landau
basis `Ψ`, `ψ` lies in the closed span of `{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_weakEigenfunction_compactSupport (α m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (ψ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (E : ℂ)
    (hW : ∀ φ : ℝ × ℝ → ℂ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ p, starRingEnd ℂ (ψ p) * magneticHamiltonian α m e B (fun x y => φ (x, y)) p.1 p.2 =
        E * ∫ p, starRingEnd ℂ (ψ p) * φ p) :
    ∃ hψ : ψ ∈ H.domain, H ⟨ψ, hψ⟩ = E • ψ ∧
      (ψ ≠ 0 → ∃ n : ℕ, E = landauLevel m e B n ∧ ∀ Q' : HarmonicOscillator,
        ψ ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure) := by
  obtain ⟨T, hT⟩ := ck_T α m e B
  have hH : ∀ φ : 𝓢(ℝ × ℝ, ℂ),
      ∫ p, starRingEnd ℂ (ψ p) * magneticHamiltonian α m e B (fun x y => φ (x, y)) p.1 p.2 =
        ⟪ψ, schwartzL2 (T φ)⟫_ℂ := by
    intro φ
    rw [← ck_inner]
    simp only [hT]
  let F : 𝓢(ℝ × ℝ, ℂ) → ℂ := fun φ => ⟪ψ, schwartzL2 (T φ)⟫_ℂ - E * ⟪ψ, schwartzL2 φ⟫_ℂ
  have hF : Continuous F :=
    (continuous_const.inner (schwartzL2.comp T).continuous).sub
      (continuous_const.mul (continuous_const.inner schwartzL2.continuous))
  have hzero : ∀ φ : 𝓢(ℝ × ℝ, ℂ), F φ = 0 := by
    intro φ
    have hsub : {s : 𝓢(ℝ × ℝ, ℂ) | HasCompactSupport (s : ℝ × ℝ → ℂ)} ⊆ {s | F s = 0} := by
      intro s hs
      have h := hW s hs (s.smooth ⊤)
      change ⟪ψ, schwartzL2 (T s)⟫_ℂ - E * ⟪ψ, schwartzL2 s⟫_ℂ = 0
      rw [← hH, ← ck_inner, h, sub_self]
    exact (isClosed_eq hF continuous_const).closure_subset_iff.2 hsub
      (SchwartzMap.dense_hasCompactSupport φ)
  refine landauGaugeHamiltonian_weakEigenfunction α m e B hMass hCharge hField G hG H hDom hAct ψ E
    fun φ => ?_
  rw [hH, ck_inner]
  exact sub_eq_zero.1 (hzero φ)

end Coelestis.AdvancedQuantum
