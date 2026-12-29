import Coelestis.AdvancedQuantum.LandauGaugeCovariance

/-!
# QA-19 · Schwartz core of the α-gauge Landau Hamiltonian; Stone generators of magnetic translations

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, vector potential
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions; `Πₓ = −iħ∂ₓ + αeBy`, `Π_y = −iħ∂_y − (1 − α)eBx`),
gauge transformation `G_α = e^{−iκxy}`, `κ = αeB/ħ` (round 12, `LandauGaugeCovariance`).
Proved here:

1. `landauGaugeHamiltonian_schwartz_core` (`m, e, B > 0`, every gauge `α`): the α-gauge
   differential operator `L_α`, with domain the Schwartz classes `𝓢(ℝ²) ⊂ L²(ℝ²)` and action
   `(Πₓ² + Π_y²)/(2m)` (QA-37's `magneticHamiltonian α m e B`), is closable, its closure is the
   self-adjoint α-gauge Hamiltonian `H_α = G_α H̄ G_α⁻¹` of round 12, so `L_α` is essentially
   self-adjoint and its closure has spectrum `{ħω_c(n + 1/2) : n ∈ ℕ}`;
2. `magneticTranslation_L2_stoneGenerator` (every gauge `α`, all `e, B`, every direction `u`): for
   any family of unitaries `U_v` acting a.e. as the magnetic translations `T_v`, the rephased
   family `V_s = e^{iφ(s)} U_{su}`, `φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2`, is a strongly continuous
   one-parameter group of unitaries (`V_0 = 1`, `V_s V_t = V_{s+t}`, isometric, continuous), and
   for every Schwartz `f` the map `s ↦ V_s f` is differentiable at `0` in `L²(ℝ²)` with derivative
   `−(i/ħ) K_u f`, `K_u = u₁(−iħ∂ₓ − (1 − α)eBy) + u₂(−iħ∂_y + αeBx)` (the magnetic momentum,
   which commutes with `Πₓ`, `Π_y`); `K_u f` is again Schwartz.

**Proof sketch.** (1) `L_α ⊆ H_α` (round 12: `𝓢 ⊆ dom H_α` with the differential action), and
`H_α` is self-adjoint hence closed, so `L̄_α ⊆ H_α`. Conversely `G × G` maps `graph L` (Landau
gauge, `L = landauSchwartzHamiltonian`) into `graph L_α` because `G(𝓢) = 𝓢` and
`L_α G = G L` on `𝓢`; `G × G` is continuous, so it maps `closure(graph L) = graph L̄` into
`closure(graph L_α) = graph L̄_α`, i.e. `H_α = G L̄ G⁻¹ ⊆ L̄_α`.
(2) Group law from round 11's cocycle: `ω(su, tu) = (eB/ħ)(2α − 1)u₁u₂ st = φ(s + t) − φ(s) − φ(t)`.
Generator: `(V_s f)(p) = e^{i(φ(s) + sθ(p))} f(p − su)` a.e., `θ = (eB/ħ)((1 − α)u₁y − αu₂x)`;
the `s`-derivative is bounded for `|s| ≤ 1` by `K/(1 + |p|)²` (Schwartz decay of `f` and `∂_u f`,
`1 + |p| ≤ (1 + |u|)(1 + |p − su|)`), so by the mean value theorem the difference quotient minus
`−(i/ħ)K_u f` is dominated by `2K/(1 + |p|)²`, square integrable on `ℝ²`; dominated convergence of
`∫ |·|²` gives the `L²` limit.

**Assumptions.** All explicit: `m, e, B > 0` in (1) (inherited from the planar basis behind
round 12's self-adjointness); none in (2). The operators and unitaries are characterised by their
domain and a.e.-action clauses.

**Not covered.** In (2), the full Stone identification of the domain of the self-adjoint
generator (that `𝓢` is a core for it, i.e. the generator is the closure of `K_u|_𝓢`); the
commutation `[K_u, Π] = 0` is stated in words only. Weak eigenfunctions; the spectral measure.

Catalogue: toward QA-19 (proposed numbering after QA-19.74 in the round-13 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

/-! ### Transport of closures along a bounded map of graphs -/

/-- If a bounded `W` maps `graph A` into `graph C` (`A`, `C` closable), it maps `graph Ā` into
`graph C̄`. -/
private lemma gk_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A C : E →ₗ.[ℂ] E) (hA : A.IsClosable) (hC : C.IsClosable) (W : E →L[ℂ] E)
    (hW : ∀ (x : E) (hx : x ∈ A.domain), ∃ hWx : W x ∈ C.domain, C ⟨W x, hWx⟩ = W (A ⟨x, hx⟩))
    (x : E) (hx : x ∈ A.closure.domain) :
    ∃ hWx : W x ∈ C.closure.domain, C.closure ⟨W x, hWx⟩ = W (A.closure ⟨x, hx⟩) := by
  have hmem : ((x : E), A.closure ⟨x, hx⟩) ∈ A.closure.graph := A.closure.mem_graph ⟨x, hx⟩
  rw [← hA.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] at hmem
  have hmaps : Set.MapsTo (fun q : E × E => (W q.1, W q.2)) (A.graph : Set (E × E))
      (C.graph : Set (E × E)) := by
    rintro ⟨y, z⟩ hyz
    obtain ⟨y', hy1, hy2⟩ := (A.mem_graph_iff).1 hyz
    simp only at hy1 hy2
    subst hy1 hy2
    obtain ⟨hWy, hEq⟩ := hW y' y'.2
    exact (C.mem_graph_iff).2 ⟨⟨W y', hWy⟩, rfl, hEq⟩
  have hcont : Continuous (fun q : E × E => (W q.1, W q.2)) := by fun_prop
  have h2 := map_mem_closure hcont hmem hmaps
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, hC.graph_closure_eq_closure_graph,
    LinearPMap.mem_graph_iff] at h2
  obtain ⟨y, hy1, hy2⟩ := h2
  simp only at hy1 hy2
  refine ⟨hy1 ▸ y.2, ?_⟩
  rw [← hy2]
  congr 1
  exact Subtype.ext hy1.symm

/-! ### The α-gauge operator on Schwartz space -/

/-- `S L S⁻¹` on Schwartz space. -/
private noncomputable def gkA (m e B : ℝ) (S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ)) :
    𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (S : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)).comp
    ((schwartzLandauOp m e B).comp (S.symm : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)))

/-- The operator `S L S⁻¹` on `L²(ℝ²)` with domain the Schwartz classes. -/
private noncomputable def gkL (m e B : ℝ) (S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ)) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  domain := schwartzL2.range
  toFun := schwartzL2.toLinearMap ∘ₗ (gkA m e B S).toLinearMap ∘ₗ
    schwartzL2Equiv.symm.toLinearMap

private lemma gkL_apply (m e B : ℝ) (S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ)) (s : 𝓢(ℝ × ℝ, ℂ))
    (hs : schwartzL2 s ∈ (gkL m e B S).domain) :
    gkL m e B S ⟨schwartzL2 s, hs⟩ = schwartzL2 (gkA m e B S s) := by
  change schwartzL2 (gkA m e B S (schwartzL2Equiv.symm ⟨schwartzL2 s, hs⟩)) = _
  have h : (⟨schwartzL2 s, hs⟩ : schwartzL2.range) = schwartzL2Equiv s := Subtype.ext rfl
  rw [h, LinearEquiv.symm_apply_apply]

private lemma gk_L_apply (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ))
    (hs : schwartzL2 s ∈ (landauSchwartzHamiltonian m e B).domain) :
    landauSchwartzHamiltonian m e B ⟨schwartzL2 s, hs⟩ = schwartzL2 (schwartzLandauOp m e B s) := by
  change schwartzL2 (schwartzLandauOp m e B (schwartzL2Equiv.symm ⟨schwartzL2 s, hs⟩)) = _
  have h : (⟨schwartzL2 s, hs⟩ : schwartzL2.range) = schwartzL2Equiv s := Subtype.ext rfl
  rw [h, LinearEquiv.symm_apply_apply]

/-- **`𝓢(ℝ²)` is a core of the α-gauge Landau Hamiltonian.** For every gauge `α` and
`m, e, B > 0`, with `G` the gauge unitary `e^{−iκxy}`, `κ = αeB/ħ`, and `H` the operator with
domain `G(dom H̄)` and action `G H̄ G⁻¹` (`H̄` the closure of the Schwartz-core Landau-gauge
Hamiltonian), the α-gauge differential operator `L_α` with domain the Schwartz classes and action
`magneticHamiltonian α m e B` (a.e.) is closable, `closure L_α = H`, `L_α` is essentially
self-adjoint, and its closure has spectrum `{ħω_c(n + 1/2) : n ∈ ℕ}`. -/
theorem landauGaugeHamiltonian_schwartz_core (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) :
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
          Lα.IsClosable ∧ Lα.closure = H ∧ Lα.IsEssentiallySelfAdjoint ∧
          pmapSpectrum Lα.closure = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) := by
  obtain ⟨G, hG, S, -, hGS, hHS⟩ := landauGauge_unitary_schwartz α m e B
  obtain ⟨G', hG', H, hDom, hAct, hSA, hSpec, hSch⟩ :=
    landauGaugeHamiltonian_selfAdjoint_spectrum α m e B hMass hCharge hField
  have hGG : G' = G := by
    ext1 f
    apply Lp.ext
    filter_upwards [hG f, hG' f] with p h1 h2
    rw [h1, h2]
  subst hGG
  -- the α-gauge Schwartz operator acts as the differential operator
  have hApt : ∀ (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ),
      gkA m e B S s p = magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2 := by
    intro s p
    have h := hHS (S.symm s) p.1 p.2
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h]
    rfl
  have hLae : ∀ (s : 𝓢(ℝ × ℝ, ℂ)) (hs : schwartzL2 s ∈ (gkL m e B S).domain),
      ((gkL m e B S) ⟨schwartzL2 s, hs⟩ : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2 := by
    intro s hs
    rw [gkL_apply]
    filter_upwards [((gkA m e B S s).coeFn_toLp two_ne_zero volume :
      (schwartzL2 (gkA m e B S s) : ℝ × ℝ → ℂ) =ᵐ[volume] gkA m e B S s)] with p hp
    exact hp.trans (hApt s p)
  -- `H` acts on Schwartz classes as `S L S⁻¹`
  have hHs : ∀ (s : 𝓢(ℝ × ℝ, ℂ)) (hs : schwartzL2 s ∈ H.domain),
      H ⟨schwartzL2 s, hs⟩ = schwartzL2 (gkA m e B S s) := by
    intro s hs
    obtain ⟨hs', hae⟩ := hSch s
    apply Lp.ext
    filter_upwards [hae, ((gkA m e B S s).coeFn_toLp two_ne_zero volume :
      (schwartzL2 (gkA m e B S s) : ℝ × ℝ → ℂ) =ᵐ[volume] gkA m e B S s)] with p h1 h2
    exact h1.trans ((h2.trans (hApt s p)).symm)
  have hle : gkL m e B S ≤ H := by
    refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
    · obtain ⟨s, rfl⟩ : ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = x := hx
      exact (hSch s).1
    · rcases x with ⟨x, hx⟩
      rcases y with ⟨y, hy⟩
      simp only at hxy
      subst hxy
      obtain ⟨s, hsx⟩ : ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = x := id hx
      subst hsx
      exact (gkL_apply m e B S s hx).trans (hHs s hy).symm
  have hHcl : H.IsClosed := hSA.isClosed
  have hHc : H.closure = H := by
    apply LinearPMap.eq_of_eq_graph
    rw [← hHcl.isClosable.graph_closure_eq_closure_graph]
    exact hHcl.submodule_topologicalClosure_eq
  have hLcl : (gkL m e B S).IsClosable := hHcl.isClosable.leIsClosable hle
  have hle1 : (gkL m e B S).closure ≤ H := by
    have h := hHcl.isClosable.closure_mono hle
    rwa [hHc] at h
  -- `G × G` maps the Landau-gauge graph into the α-gauge graph
  have hcl0 : (landauSchwartzHamiltonian m e B).IsClosable :=
    (landauSchwartzHamiltonian_isSymmetric m e B).isClosable
      (landauSchwartzHamiltonian_hasDenseDomain m e B)
  let W : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    G'.toContinuousLinearEquiv.toContinuousLinearMap
  have hW : ∀ (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
      (hx : x ∈ (landauSchwartzHamiltonian m e B).domain),
      ∃ hWx : W x ∈ (gkL m e B S).domain,
        gkL m e B S ⟨W x, hWx⟩ = W (landauSchwartzHamiltonian m e B ⟨x, hx⟩) := by
    intro x hx
    obtain ⟨t, htx⟩ : ∃ t : 𝓢(ℝ × ℝ, ℂ), schwartzL2 t = x := id hx
    subst htx
    have hWt : W (schwartzL2 t) = schwartzL2 (S t) := hGS t
    have hmem : schwartzL2 (S t) ∈ (gkL m e B S).domain := LinearMap.mem_range_self _ _
    refine ⟨hWt ▸ hmem, ?_⟩
    have hx' : (⟨W (schwartzL2 t), hWt ▸ hmem⟩ : (gkL m e B S).domain) =
        ⟨schwartzL2 (S t), hmem⟩ := Subtype.ext hWt
    rw [hx', gkL_apply]
    refine Eq.trans ?_ (congrArg W (gk_L_apply m e B t hx)).symm
    show _ = G' (schwartzL2 (schwartzLandauOp m e B t))
    rw [hGS]
    congr 1
    simp only [gkA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hle2 : H ≤ (gkL m e B S).closure := by
    have key : ∀ (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (hf : f ∈ H.domain),
        ∃ hf2 : f ∈ (gkL m e B S).closure.domain,
          (gkL m e B S).closure ⟨f, hf2⟩ = H ⟨f, hf⟩ := by
      intro f hf
      have hf' := (hDom f).1 hf
      obtain ⟨hWx, hEq⟩ := gk_transport _ _ hcl0 hLcl W hW _ hf'
      have hWf : W (G'.symm f) = f := G'.apply_symm_apply f
      refine ⟨hWf ▸ hWx, ?_⟩
      rw [hAct f hf hf']
      refine Eq.trans ?_ hEq
      congr 1
      exact Subtype.ext hWf.symm
    refine ⟨fun f hf => (key f hf).1, fun x y hxy => ?_⟩
    obtain ⟨hf2, hEq⟩ := key x x.2
    have hy : y = ⟨x, hf2⟩ := Subtype.ext hxy.symm
    rw [hy]
    exact hEq.symm
  have heq : (gkL m e B S).closure = H := le_antisymm hle1 hle2
  refine ⟨G', hG', H, hDom, hAct, gkL m e B S, fun f => ?_, hLae, hLcl, heq, ?_, ?_⟩
  · exact LinearMap.mem_range
  · show IsSelfAdjoint (gkL m e B S).closure
    rw [heq]
    exact hSA
  · rw [heq]
    exact hSpec

/-! ### Stone generators of the magnetic translations -/

/-- The magnetic phase `θ(p) = (eB/ħ)((1 − α)u₁p₂ − αu₂p₁)` of `T_u`. -/
private noncomputable def stθ (α e B : ℝ) (u p : ℝ × ℝ) : ℝ := magneticPhase α e B u.1 u.2 p.1 p.2

/-- `(V_s f)(p) = e^{i(cs²/2 + sθ(p))} f(p − su)`. -/
private noncomputable def stF (α e B c : ℝ) (u : ℝ × ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (s : ℝ) (p : ℝ × ℝ) :
    ℂ :=
  cexp (I * ((c * s ^ 2 / 2 + s * stθ α e B u p : ℝ) : ℂ)) * f (p - s • u)

/-- `∂ₛ (V_s f)(p)`, with `f₁ = ∂_u f`. -/
private noncomputable def stD (α e B c : ℝ) (u : ℝ × ℝ) (f f₁ : 𝓢(ℝ × ℝ, ℂ)) (s : ℝ)
    (p : ℝ × ℝ) : ℂ :=
  cexp (I * ((c * s ^ 2 / 2 + s * stθ α e B u p : ℝ) : ℂ)) *
    (I * ((c * s + stθ α e B u p : ℝ) : ℂ) * f (p - s • u) - f₁ (p - s • u))

private lemma st_phase_norm (r : ℝ) : ‖cexp (I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma stF_hasDerivAt (α e B c : ℝ) (u : ℝ × ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (s : ℝ)
    (p : ℝ × ℝ) :
    HasDerivAt (fun s' => stF α e B c u f s' p) (stD α e B c u f (schwartzPartial u f) s p) s := by
  have h1 : HasDerivAt (fun s' : ℝ => c * s' ^ 2 / 2 + s' * stθ α e B u p)
      (c * s + stθ α e B u p) s := by
    have h := (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul c).div_const 2 |>.add
      ((hasDerivAt_id' s).mul_const (stθ α e B u p))
    convert h using 1 <;> (try funext y) <;> (try simp only [Pi.mul_apply, Pi.add_apply]) <;> ring
  have hE := (h1.ofReal_comp.const_mul I).cexp
  have hsh : HasDerivAt (fun s' : ℝ => p - s' • u) (-u) s := by
    have := ((hasDerivAt_id' s).smul_const u).const_sub p
    simpa using this
  have hf := (f.differentiableAt (x := p - s • u)).hasFDerivAt.comp_hasDerivAt s hsh
  show HasDerivAt (fun s' => cexp (I * ((c * s' ^ 2 / 2 + s' * stθ α e B u p : ℝ) : ℂ)) *
    f (p - s' • u)) _ s
  refine (hE.mul hf).congr_deriv ?_
  simp only [stD, map_neg, schwartzPartial_apply, Function.comp_apply]
  ring

private lemma st_decay (h : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × ℝ, (1 + ‖q‖) ^ 3 * ‖h q‖ ≤ C := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ q : ℝ × ℝ, (1 + ‖q‖) ^ 3 * ‖h q‖ ≤ C := ⟨_, fun q => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (3, 0)) (k := 3) (n := 0)
      le_rfl le_rfl h q
    rwa [norm_iteratedFDeriv_zero] at this⟩
  exact ⟨C, le_trans (by positivity) (hC 0), hC⟩

private lemma st_bound (α e B c : ℝ) (u : ℝ × ℝ) (f f₁ : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ K : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ p : ℝ × ℝ,
      ‖stD α e B c u f f₁ s p‖ ≤ K / (1 + ‖p‖) ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := st_decay f
  obtain ⟨C₁, hC₁, h₁⟩ := st_decay f₁
  obtain ⟨Θ, hΘ0, hθ⟩ : ∃ Θ : ℝ, 0 ≤ Θ ∧ ∀ p : ℝ × ℝ, |stθ α e B u p| ≤ Θ * (1 + ‖p‖) := by
    refine ⟨|e * B / (ℏ : ℝ)| * (|(1 - α) * u.1| + |α * u.2|), by positivity, fun p => ?_⟩
    have hp1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    have hs : |(1 - α) * u.1 * p.2 - α * u.2 * p.1| ≤
        |(1 - α) * u.1 * p.2| + |α * u.2 * p.1| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le ((1 - α) * u.1 * p.2) (α * u.2 * p.1)
    rw [abs_mul ((1 - α) * u.1), abs_mul (α * u.2)] at hs
    calc |stθ α e B u p| = |e * B / (ℏ : ℝ)| * |(1 - α) * u.1 * p.2 - α * u.2 * p.1| := by
          simp only [stθ, magneticPhase]; rw [abs_mul]
      _ ≤ |e * B / (ℏ : ℝ)| * ((|(1 - α) * u.1| + |α * u.2|) * (1 + ‖p‖)) := by
          gcongr
          nlinarith [abs_nonneg ((1 - α) * u.1), abs_nonneg (α * u.2), norm_nonneg p]
      _ = _ := by ring
  refine ⟨(|c| + Θ) * (1 + ‖u‖) ^ 3 * C₀ + (1 + ‖u‖) ^ 2 * C₁, fun s hs p => ?_⟩
  have hDn : ‖stD α e B c u f f₁ s p‖ ≤
      (|c| + Θ * (1 + ‖p‖)) * ‖f (p - s • u)‖ + ‖f₁ (p - s • u)‖ := by
    simp only [stD]
    rw [norm_mul, st_phase_norm, one_mul]
    have hr : |c * s + stθ α e B u p| ≤ |c| + Θ * (1 + ‖p‖) := by
      have h1 : |c * s| ≤ |c| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) hs
      have h3 : |c * s + stθ α e B u p| ≤ |c * s| + |stθ α e B u p| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (c * s) (stθ α e B u p)
      linarith [hθ p]
    calc _ ≤ ‖I * ((c * s + stθ α e B u p : ℝ) : ℂ) * f (p - s • u)‖ + ‖f₁ (p - s • u)‖ :=
          norm_sub_le _ _
      _ = |c * s + stθ α e B u p| * ‖f (p - s • u)‖ + ‖f₁ (p - s • u)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hPQ : 1 + ‖p‖ ≤ (1 + ‖u‖) * (1 + ‖p - s • u‖) := by
    have h := norm_add_le (p - s • u) (s • u)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h
    have h' : |s| * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg u) hs
    nlinarith [norm_nonneg u, norm_nonneg (p - s • u)]
  have hP1 : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
  have hQ1 : 1 ≤ 1 + ‖p - s • u‖ := by linarith [norm_nonneg (p - s • u)]
  have hP23 : (1 + ‖p‖) ^ 2 ≤ (1 + ‖p‖) ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hQ23 : (1 + ‖p - s • u‖) ^ 2 ≤ (1 + ‖p - s • u‖) ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hP3 : (1 + ‖p‖) ^ 3 ≤ (1 + ‖u‖) ^ 3 * (1 + ‖p - s • u‖) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hPQ 3
  have hP2 : (1 + ‖p‖) ^ 2 ≤ (1 + ‖u‖) ^ 2 * (1 + ‖p - s • u‖) ^ 3 := by
    calc (1 + ‖p‖) ^ 2 ≤ (1 + ‖u‖) ^ 2 * (1 + ‖p - s • u‖) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hPQ 2
      _ ≤ _ := by gcongr
  rw [le_div_iff₀ (by positivity)]
  have t1 : (|c| + Θ * (1 + ‖p‖)) * (1 + ‖p‖) ^ 2 ≤
      (|c| + Θ) * ((1 + ‖u‖) ^ 3 * (1 + ‖p - s • u‖) ^ 3) := by
    calc (|c| + Θ * (1 + ‖p‖)) * (1 + ‖p‖) ^ 2 = |c| * (1 + ‖p‖) ^ 2 + Θ * (1 + ‖p‖) ^ 3 := by
          ring
      _ ≤ |c| * (1 + ‖p‖) ^ 3 + Θ * (1 + ‖p‖) ^ 3 := by gcongr
      _ = (|c| + Θ) * (1 + ‖p‖) ^ 3 := by ring
      _ ≤ _ := by gcongr
  have t2 := h₀ (p - s • u)
  have t3 := h₁ (p - s • u)
  calc ‖stD α e B c u f f₁ s p‖ * (1 + ‖p‖) ^ 2
      ≤ ((|c| + Θ * (1 + ‖p‖)) * ‖f (p - s • u)‖ + ‖f₁ (p - s • u)‖) * (1 + ‖p‖) ^ 2 := by
        gcongr
    _ = (|c| + Θ * (1 + ‖p‖)) * (1 + ‖p‖) ^ 2 * ‖f (p - s • u)‖ +
          (1 + ‖p‖) ^ 2 * ‖f₁ (p - s • u)‖ := by ring
    _ ≤ (|c| + Θ) * ((1 + ‖u‖) ^ 3 * (1 + ‖p - s • u‖) ^ 3) * ‖f (p - s • u)‖ +
          (1 + ‖u‖) ^ 2 * (1 + ‖p - s • u‖) ^ 3 * ‖f₁ (p - s • u)‖ := by gcongr
    _ = (|c| + Θ) * (1 + ‖u‖) ^ 3 * ((1 + ‖p - s • u‖) ^ 3 * ‖f (p - s • u)‖) +
          (1 + ‖u‖) ^ 2 * ((1 + ‖p - s • u‖) ^ 3 * ‖f₁ (p - s • u)‖) := by ring
    _ ≤ _ := by gcongr

/-- `L²` convergence of the difference quotient (dominated convergence). -/
private lemma st_tendsto (α e B c : ℝ) (u : ℝ × ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) :
    Filter.Tendsto (fun s : ℝ => eLpNorm (fun p => ((s⁻¹ : ℝ) : ℂ) *
        (stF α e B c u f s p - stF α e B c u f 0 p) - stD α e B c u f (schwartzPartial u f) 0 p)
        2 volume) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  obtain ⟨K, hK⟩ := st_bound α e B c u f (schwartzPartial u f)
  have hdiff : ∀ s : ℝ, |s| ≤ 1 → ∀ p : ℝ × ℝ,
      ‖stF α e B c u f s p - stF α e B c u f 0 p‖ ≤ K / (1 + ‖p‖) ^ 2 * |s| := by
    intro s hs p
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s' => stF α e B c u f s' p)
      (f' := fun s' => stD α e B c u f (schwartzPartial u f) s' p) (s := Set.Icc (-1 : ℝ) 1)
      (fun x _ => (stF_hasDerivAt α e B c u f x p).hasDerivWithinAt)
      (fun x hx => hK x (abs_le.2 hx) p) (convex_Icc _ _) (x := 0) (y := s)
      ⟨by norm_num, by norm_num⟩ (abs_le.1 hs)
    simpa [Real.norm_eq_abs] using h
  set R : ℝ → ℝ × ℝ → ℂ := fun s p => ((s⁻¹ : ℝ) : ℂ) *
    (stF α e B c u f s p - stF α e B c u f 0 p) - stD α e B c u f (schwartzPartial u f) 0 p
    with hRdef
  have hRb : ∀ s : ℝ, s ≠ 0 → |s| ≤ 1 → ∀ p : ℝ × ℝ, ‖R s p‖ ≤ 2 * K / (1 + ‖p‖) ^ 2 := by
    intro s hs0 hs p
    have hΔ := hdiff s hs p
    have hD0 := hK 0 (by simp) p
    have hsa : 0 < |s| := abs_pos.2 hs0
    calc ‖R s p‖ ≤ ‖((s⁻¹ : ℝ) : ℂ) * (stF α e B c u f s p - stF α e B c u f 0 p)‖ +
          ‖stD α e B c u f (schwartzPartial u f) 0 p‖ := norm_sub_le _ _
      _ = |s|⁻¹ * ‖stF α e B c u f s p - stF α e B c u f 0 p‖ +
          ‖stD α e B c u f (schwartzPartial u f) 0 p‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      _ ≤ |s|⁻¹ * (K / (1 + ‖p‖) ^ 2 * |s|) + K / (1 + ‖p‖) ^ 2 := by gcongr
      _ = 2 * K / (1 + ‖p‖) ^ 2 := by field_simp; ring
  have hRc : ∀ s, Continuous (R s) := by
    intro s
    have hf := f.continuous
    have hf₁ := (schwartzPartial u f).continuous
    simp only [hRdef, stF, stD, stθ, magneticPhase]
    fun_prop
  have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ => (2 * K / (1 + ‖p‖) ^ 2) ^ 2) volume := by
    have h := (integrable_one_add_norm (E := ℝ × ℝ) (μ := volume) (r := 4)
      (by rw [Module.finrank_prod, Module.finrank_self]; norm_num)).const_mul (4 * K ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    have hp : (0 : ℝ) < 1 + ‖p‖ := by positivity
    have h4 : (1 + ‖p‖) ^ (-4 : ℝ) = ((1 + ‖p‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hp.le]; norm_cast
    simp only
    rw [h4]
    field_simp
    ring
  have hmain : Filter.Tendsto (fun s => ∫⁻ p, ‖R s p‖ₑ ^ (2 : ℝ)) (nhdsWithin 0 {0}ᶜ)
      (nhds (∫⁻ _p : ℝ × ℝ, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun p => ENNReal.ofReal ((2 * K / (1 + ‖p‖) ^ 2) ^ 2))
      (Filter.Eventually.of_forall fun s => ((hRc s).measurable.eNorm.pow_const _))
      ?_ (hint.lintegral_lt_top.ne) (Filter.Eventually.of_forall fun p => ?_)
    · have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ, s ≠ 0 ∧ |s| ≤ 1 := by
        refine (eventually_mem_nhdsWithin.mono fun s hs => hs).and ?_
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
        simpa [Real.dist_eq] using hs
      filter_upwards [hev] with s hs
      refine Filter.Eventually.of_forall fun p => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hRb s hs.1 hs.2 p) 2)
    · have h := stF_hasDerivAt α e B c u f 0 p
      rw [hasDerivAt_iff_tendsto_slope] at h
      have h2 : Filter.Tendsto (fun s => R s p) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have h' := h.sub_const (stD α e B c u f (schwartzPartial u f) 0 p)
        rw [sub_self] at h'
        refine h'.congr (fun s => ?_)
        simp only [hRdef, slope_def_module, sub_zero, Complex.real_smul]
      have h3 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _ |>.comp
        ((continuous_eNorm.tendsto _).comp h2)
      have h4 : (‖(0 : ℂ)‖ₑ) ^ (2 : ℝ) = 0 := by simp
      rw [h4] at h3
      exact h3
  have hE : ∀ s, eLpNorm (R s) 2 volume = (∫⁻ p, ‖R s p‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro s
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hRc s).aestronglyMeasurable, ENNReal.toReal_ofNat]
  have h := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto _ |>.comp hmain
  rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h
  exact h.congr (fun s => (hE s).symm)

private lemma st_tg (a b : ℝ) :
    (fun p : ℝ × ℝ => ((a * p.1 + b * p.2 : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (((Function.HasTemperateGrowth.const a).mul
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth).add
    ((Function.HasTemperateGrowth.const b).mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth))

/-- The magnetic (pseudo-)momentum `K_u = −iħ ∂_u + eB(αu₂x − (1 − α)u₁y)` on Schwartz space. -/
private noncomputable def stK (α e B : ℝ) (u : ℝ × ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * ((ℏ : ℝ) : ℂ))) • schwartzPartial u +
    smulLeftCLM ℂ (fun p : ℝ × ℝ => ((e * B * α * u.2 * p.1 + -(e * B * (1 - α) * u.1) * p.2 : ℝ) : ℂ))

private lemma stK_apply (α e B : ℝ) (u : ℝ × ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    stK α e B u f p = -(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ f p u +
      ((e * B * α * u.2 * p.1 + -(e * B * (1 - α) * u.1) * p.2 : ℝ) : ℂ) * f p := by
  simp only [stK, add_apply, smul_apply, smulLeftCLM_apply_apply (st_tg _ _),
    schwartzPartial_apply, smul_eq_mul]

private lemma st_D0 (α e B c : ℝ) (u : ℝ × ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    stD α e B c u f (schwartzPartial u f) 0 p = -(I / ((ℏ : ℝ) : ℂ)) * stK α e B u f p := by
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  rw [stK_apply]
  simp only [stD, stθ, magneticPhase, zero_smul, sub_zero, schwartzPartial_apply]
  simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_add, ofReal_zero, Complex.exp_zero, one_mul]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma st_fderiv (f : 𝓢(ℝ × ℝ, ℂ)) (u p : ℝ × ℝ) :
    fderiv ℝ f p u = (u.1 : ℂ) * fderiv ℝ f p (1, 0) + (u.2 : ℂ) * fderiv ℝ f p (0, 1) := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- **Stone generators of the magnetic translations.** For every gauge `α`, all `e, B` and a
direction `u`, let `U` be a family of unitaries of `L²(ℝ²)` acting a.e. as the magnetic
translations `T_v`, and `V_s = e^{iφ(s)} U_{su}` with the phase
`φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2` (which cancels the cocycle `ω(su, tu) = (eB/ħ)(2α − 1)u₁u₂ st`).
Then `s ↦ V_s` is a strongly continuous one-parameter group of isometries (`V_0 = 1`,
`V_s V_t = V_{s+t}`, hence unitary), and on every Schwartz class `f` it is differentiable at
`s = 0` in `L²` with derivative `−(i/ħ) K_u f`, where `K_u f` is the Schwartz function
`u₁(−iħ∂ₓ − (1 − α)eBy) f + u₂(−iħ∂_y + αeBx) f` (the magnetic momentum commuting with the
kinetic momenta `Π`). -/
theorem magneticTranslation_L2_stoneGenerator (α e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U v f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2) :
    (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (0 : ℝ) ^ 2 / 2 : ℝ) : ℂ)) •
        U ((0 : ℝ) • u) f = f) ∧
    (∀ (s t : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) (cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * t ^ 2 / 2 : ℝ) : ℂ)) •
          U (t • u) f) =
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (s + t) ^ 2 / 2 : ℝ) : ℂ)) •
        U ((s + t) • u) f) ∧
    (∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ‖cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f‖ = ‖f‖) ∧
    (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), Continuous fun s : ℝ =>
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f) ∧
    ∀ f : 𝓢(ℝ × ℝ, ℂ), ∃ k : 𝓢(ℝ × ℝ, ℂ),
      (∀ p : ℝ × ℝ, k p =
        (u.1 : ℂ) * (-(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ f p (1, 0) -
          (((1 - α) * e * B * p.2 : ℝ) : ℂ) * f p) +
        (u.2 : ℂ) * (-(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ f p (0, 1) +
          ((α * e * B * p.1 : ℝ) : ℂ) * f p)) ∧
      HasDerivAt (fun s : ℝ =>
          cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
            U (s • u) (schwartzL2 f))
        ((-(I / ((ℏ : ℝ) : ℂ))) • schwartzL2 k) 0 := by
  obtain ⟨h0, hmul⟩ := magneticTranslation_L2_projective α e B U hU
  set c : ℝ := e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 with hc
  refine ⟨fun f => ?_, fun s t f => ?_, fun s f => ?_, fun f => ?_, fun f => ?_⟩
  · rw [zero_smul, h0]
    simp
  · rw [map_smul, smul_smul, hmul, smul_smul, ← add_smul]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc]
    push_cast
    ring
  · rw [norm_smul, st_phase_norm, one_mul, LinearIsometryEquiv.norm_map]
  · exact (by fun_prop : Continuous fun s : ℝ =>
      cexp (I * ((c * s ^ 2 / 2 : ℝ) : ℂ))).smul
      ((magneticTranslation_L2_strongContinuous α e B U hU f).comp
        (by fun_prop : Continuous fun s : ℝ => s • u))
  · refine ⟨stK α e B u f, fun p => ?_, ?_⟩
    · rw [stK_apply, st_fderiv]
      push_cast
      ring
    set Φ : ℝ → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun s =>
      cexp (I * ((c * s ^ 2 / 2 : ℝ) : ℂ)) • U (s • u) (schwartzL2 f) with hΦdef
    -- the `L²` class of `V_s f` is `stF s`
    have hΦ : ∀ s : ℝ, (Φ s : ℝ × ℝ → ℂ) =ᵐ[volume] stF α e B c u f s := by
      intro s
      have hsh := (measurePreserving_sub_right volume (s • u)).quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp two_ne_zero volume :
          (schwartzL2 f : ℝ × ℝ → ℂ) =ᵐ[volume] f)
      filter_upwards [Lp.coeFn_smul (cexp (I * ((c * s ^ 2 / 2 : ℝ) : ℂ)))
        (U (s • u) (schwartzL2 f)), hU (s • u) (schwartzL2 f), hsh] with p h1 h2 h3
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      simp only [Function.comp_apply] at h3
      have h3' : (schwartzL2 f : ℝ × ℝ → ℂ) (p.1 - (s • u).1, p.2 - (s • u).2) =
          f (p - s • u) := h3
      simp only [magneticTranslation]
      rw [h3', stF, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [stθ, magneticPhase, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      ring
    rw [hasDerivAt_iff_tendsto_slope, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (st_tendsto α e B c u f).congr (fun s => ?_)
    apply eLpNorm_congr_ae
    rw [slope_def_module, sub_zero]
    filter_upwards [Lp.coeFn_smul s⁻¹ (Φ s - Φ 0), Lp.coeFn_sub (Φ s) (Φ 0), hΦ s, hΦ 0,
      Lp.coeFn_smul (-(I / ((ℏ : ℝ) : ℂ))) (schwartzL2 (stK α e B u f)),
      ((stK α e B u f).coeFn_toLp two_ne_zero volume :
        (schwartzL2 (stK α e B u f) : ℝ × ℝ → ℂ) =ᵐ[volume] stK α e B u f)]
      with p h1 h2 h3 h4 h5 h6
    rw [Pi.sub_apply, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, h5, Pi.smul_apply,
      show (schwartzL2 (stK α e B u f) : ℝ × ℝ → ℂ) p = stK α e B u f p from h6, st_D0,
      smul_eq_mul, Complex.real_smul]

end Coelestis.AdvancedQuantum
