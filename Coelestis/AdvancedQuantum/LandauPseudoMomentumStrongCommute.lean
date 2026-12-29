import Coelestis.AdvancedQuantum.LandauPseudoMomentumCore
import Hilbert6.Spectral.Unbounded.UnitaryConjugation

/-!
# QA-19 · Strong commutation of the magnetic momentum with the Landau Hamiltonian; infinite degeneracy

Spinless particle of charge `e` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). Round 12 built the self-adjoint α-gauge
Hamiltonian `H_α = G H̄ G⁻¹` and showed that every magnetic-translation unitary maps `dom H_α` onto
itself and commutes with `H_α`; round 14 identified the rephased translations
`V_s = e^{iφ(s)} U_{su}` with `e^{−isK̄_u/ħ}`, `K̄_u` the closure of the magnetic momentum on `𝓢`.
Proved here:

1. `unitary_commute_bddFunctionalCalculus` (any complex Hilbert space): a unitary that maps the
   domain of a self-adjoint `A` onto itself and commutes with `A` there commutes with every bounded
   Borel function `f(A)` (spectral integral), in particular with all spectral projections and
   with `e^{isA}`;
2. `strongCommute_of_expUnitary_commute` (any complex Hilbert space): if every `e^{itC}` (`C`
   self-adjoint) maps `dom A` onto itself and commutes with `A`, then `e^{itC}` commutes with every
   bounded Borel function of `A`, `e^{itC} e^{isA} = e^{isA} e^{itC}`, and every spectral projection
   of `A` commutes with every spectral projection of `C` (strong commutation);
3. `magneticMomentum_strongCommute_gaugeHamiltonian` (every gauge, all `m, e, B`, every direction
   `u`): for `H_α` as in round 12 and any self-adjoint `C` with `V_s = e^{−isC/ħ}` (by round 14,
   `C = K̄_u`), every `e^{itC}` maps `dom H_α` onto itself, commutes with `H_α`, preserves each
   eigenspace of `H_α`, and — whenever `H_α` is self-adjoint — `C` and `H_α` commute strongly;
4. `landauGaugeHamiltonian_infiniteDegeneracy` (`m, e, B > 0`, any unitary `G`): every eigenvalue
   `ħω_c(n + 1/2)` of `G H̄ G⁻¹` has an orthonormal sequence of eigenvectors (`G Ψ_{n,j}`,
   `j ∈ ℕ`), so its eigenspace is infinite-dimensional (the infinite degeneracy of planar Landau
   levels).

**Proof sketch.** (1) The hypotheses say `Φ_V(graph A) = graph A`, `Φ_V = V × V`; Hilbert6's
`functionalCalculus_unitaryConj_of_bounded` with `B = A` gives `graph f(A) = Φ_V(graph f(A))`.
(2) Apply (1) to `V = e^{itC}`; `e^{isA}` is the spectral integral of `e^{isλ}`. For a spectral
projection `P` of `A`, `R = 1 − 2P` is unitary and commutes with the group `e^{itC}`, hence maps the
generator's domain onto itself and commutes with the generator `C` (difference quotients); (1) for
`C` and `R` gives `R Q = Q R` for each spectral projection `Q` of `C`, so `PQ = QP`.
(3) `e^{itC} = c · U_{−ħtu}` with `|c| = 1` (round 14's hypothesis), and round 12's commutation for
`U_{−ħtu}`; then (2). (4) `Ψ_{n,j}` lies in the Schwartz domain with `H̄ Ψ_{n,j} = ħω_c(n + ½)Ψ_{n,j}`
(QA-19.26 basis lemma, `le_closure`); `G` is unitary, so `G Ψ_{n,j}` is orthonormal and lies in the
eigenspace of `G H̄ G⁻¹`; an infinite linearly independent family excludes finite dimension.

**Assumptions.** All explicit: self-adjointness of `A`, `C` in (1)–(2) (in (3) quantified in the
conclusion); in (3) the round-12 domain/action clauses for `H_α` and the round-14 identification
of `V_s` (no sign conditions); in (4) `m, e, B > 0` (planar basis) and `G` unitary.

**Not covered.** Joint spectral resolution of `K̄_u` and `H_α` beyond commuting projections;
weak eigenfunctions in `𝒟'(ℝ²)`.

Catalogue: toward QA-19 (proposed numbering after QA-19.78 in the round-15 report).
-/

set_option autoImplicit false

open MeasureTheory Complex Constants Filter Topology
open scoped InnerProductSpace LinearPMap

namespace Coelestis.AdvancedQuantum

/-! ### Unitaries commuting with a self-adjoint operator -/

section General

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral (BddMeasurable ProjectionValuedMeasure)
open Hilbert6.Spectral.Unbounded (spectralMeasure functionalCalculus UnitaryCommutes
  functionalCalculus_of_bddMeasurable functionalCalculus_unitaryConj_of_bounded)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A unitary commuting with `A` leaves the graph of `A` invariant under `V × V`. -/
private theorem sx_graph_map {A : H →ₗ.[ℂ] H} (V : H ≃ₗᵢ[ℂ] H) (hV : UnitaryCommutes V A) :
    A.graph.map (LinearMap.prodMap (LinearEquiv.toLinearMap (LinearIsometryEquiv.toLinearEquiv V))
      (LinearEquiv.toLinearMap (LinearIsometryEquiv.toLinearEquiv V))) = A.graph := by
  ext ⟨x, y⟩
  rw [Submodule.mem_map, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    rw [LinearPMap.mem_graph_iff] at hab
    obtain ⟨⟨a', ha'⟩, rfl, rfl⟩ := hab
    simp only [LinearMap.prodMap_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h, hEq⟩ := hV.1 a' ha'
    exact ⟨⟨V a', h⟩, rfl, hEq⟩
  · rintro ⟨⟨z, hz⟩, h1, h2⟩
    obtain ⟨h, hEq⟩ := hV.2 z hz
    refine ⟨(V.symm z, A ⟨V.symm z, h⟩), A.mem_graph ⟨V.symm z, h⟩, ?_⟩
    simp only [LinearMap.prodMap_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply, hEq]
    exact Prod.ext h1 h2

omit [CompleteSpace H] in
/-- Domain-onto plus commutation gives Hilbert6's `UnitaryCommutes`. -/
private theorem sx_uc_of {A : H →ₗ.[ℂ] H} (V : H ≃ₗᵢ[ℂ] H)
    (hDom : ∀ x, V x ∈ A.domain ↔ x ∈ A.domain)
    (hAct : ∀ x (hx : x ∈ A.domain) (h : V x ∈ A.domain), A ⟨V x, h⟩ = V (A ⟨x, hx⟩)) :
    UnitaryCommutes V A := by
  refine ⟨fun x hx => ⟨(hDom x).2 hx, hAct x hx _⟩, fun x hx => ?_⟩
  have hx' : V (V.symm x) ∈ A.domain := by rw [V.apply_symm_apply]; exact hx
  have h' : V.symm x ∈ A.domain := (hDom _).1 hx'
  refine ⟨h', ?_⟩
  apply V.injective
  rw [V.apply_symm_apply, ← hAct _ h' hx']
  congr 1
  exact Subtype.ext (V.apply_symm_apply x)

/-- **Unitaries commuting with `A` commute with its bounded functional calculus.** If the
unitary `V` maps `dom A` onto itself and commutes with the self-adjoint `A` there, then
`V f(A) = f(A) V` for every bounded Borel `f` (`f(A)` the spectral integral). -/
theorem unitary_commute_bddFunctionalCalculus {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (V : H ≃ₗᵢ[ℂ] H) (hDom : ∀ x, V x ∈ A.domain ↔ x ∈ A.domain)
    (hAct : ∀ x (hx : x ∈ A.domain) (h : V x ∈ A.domain), A ⟨V x, h⟩ = V (A ⟨x, hx⟩))
    {f : ℝ → ℂ} (hf : f ∈ BddMeasurable ℝ) (ψ : H) :
    V ((spectralMeasure hA).integral f ψ) = (spectralMeasure hA).integral f (V ψ) := by
  have hg := functionalCalculus_unitaryConj_of_bounded V hA hA
    (sx_graph_map V (sx_uc_of V hDom hAct)).symm hf.1 hf.2
  rw [(functionalCalculus_of_bddMeasurable hA hf).2] at hg
  set T := (spectralMeasure hA).integral f
  have hm0 := Submodule.mem_map_of_mem
    (f := LinearMap.prodMap (LinearEquiv.toLinearMap (LinearIsometryEquiv.toLinearEquiv V))
      (LinearEquiv.toLinearMap (LinearIsometryEquiv.toLinearEquiv V)))
    (((T : H →ₗ[ℂ] H).toPMap ⊤).mem_graph ⟨ψ, Submodule.mem_top⟩)
  rw [← hg, LinearPMap.mem_graph_iff] at hm0
  obtain ⟨⟨y, hy⟩, h1, h2⟩ := hm0
  simp only [LinearMap.prodMap_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv] at h1 h2
  subst h1
  exact h2.symm

omit [CompleteSpace H] in
/-- A unitary commuting with every `U t` maps the generator's domain into itself and commutes
with the generator. -/
private theorem sx_gen (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (A : H →ₗ.[ℂ] H) (hgen : generator U = A)
    (W : H ≃ₗᵢ[ℂ] H) (hW : ∀ t x, U t (W x) = W (U t x)) (x : H) (hx : x ∈ A.domain) :
    ∃ h : W x ∈ A.domain, A ⟨W x, h⟩ = W (A ⟨x, hx⟩) := by
  subst hgen
  rw [exists_generator_eq_iff]
  have hq : generatorQuotient U (W x) = fun t => W (generatorQuotient U x t) := by
    funext t
    simp only [generatorQuotient, hW, map_sub, map_smul]
  rw [hq]
  exact (W.continuous.tendsto _).comp ((exists_generator_eq_iff U x _).1 ⟨hx, rfl⟩)

private theorem sx_indicator {E : Set ℝ} (hE : MeasurableSet E) :
    E.indicator (1 : ℝ → ℂ) ∈ BddMeasurable ℝ :=
  ⟨measurable_const.indicator hE, 1, fun x => by by_cases hx : x ∈ E <;> simp [hx]⟩

/-- **Strong commutation from commuting unitary groups.** Let `A`, `C` be self-adjoint and let
every `e^{itC}` map `dom A` onto itself and commute with `A` there. Then `e^{itC}` commutes with
every bounded Borel function of `A`, the unitary groups commute, `e^{itC} e^{isA} = e^{isA} e^{itC}`,
and every spectral projection of `A` commutes with every spectral projection of `C`. -/
theorem strongCommute_of_expUnitary_commute {A C : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsSelfAdjoint C)
    (hDom : ∀ (t : ℝ) x, expUnitary hC t x ∈ A.domain ↔ x ∈ A.domain)
    (hAct : ∀ (t : ℝ) x (hx : x ∈ A.domain) (h : expUnitary hC t x ∈ A.domain),
      A ⟨expUnitary hC t x, h⟩ = expUnitary hC t (A ⟨x, hx⟩)) :
    (∀ f : ℝ → ℂ, f ∈ BddMeasurable ℝ → ∀ (t : ℝ) x,
      expUnitary hC t ((spectralMeasure hA).integral f x) =
        (spectralMeasure hA).integral f (expUnitary hC t x)) ∧
    (∀ (s t : ℝ) x, expUnitary hC t (expUnitary hA s x) = expUnitary hA s (expUnitary hC t x)) ∧
    ∀ (E F : Set ℝ) x, spectralMeasure hC F (spectralMeasure hA E x) =
      spectralMeasure hA E (spectralMeasure hC F x) := by
  have h1 : ∀ f : ℝ → ℂ, f ∈ BddMeasurable ℝ → ∀ (t : ℝ) x,
      expUnitary hC t ((spectralMeasure hA).integral f x) =
        (spectralMeasure hA).integral f (expUnitary hC t x) := fun f hf t x =>
    unitary_commute_bddFunctionalCalculus hA (expUnitary hC t) (hDom t) (hAct t) hf x
  refine ⟨h1, fun s t x => h1 _ (expFun_mem_bddMeasurable s) t x, fun E F x => ?_⟩
  by_cases hE : MeasurableSet E
  swap
  · simp [ProjectionValuedMeasure.apply_of_not_measurableSet _ hE]
  by_cases hF : MeasurableSet F
  swap
  · simp [ProjectionValuedMeasure.apply_of_not_measurableSet _ hF]
  set P := spectralMeasure hA E with hPdef
  set Q := spectralMeasure hC F with hQdef
  have hPU : ∀ (t : ℝ) y, P (expUnitary hC t y) = expUnitary hC t (P y) := by
    intro t y
    have h := h1 _ (sx_indicator hE) t y
    rw [ProjectionValuedMeasure.integral_indicator _ hE] at h
    exact h.symm
  have hSP := ProjectionValuedMeasure.isStarProjection_apply (spectralMeasure hA) E
  have hPP : P * P = P := hSP.isIdempotentElem.eq
  have hsP : star P = P := hSP.isSelfAdjoint.star_eq
  have hRR : (1 - P - P) * (1 - P - P) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel
  have hsR : star (1 - P - P) = 1 - P - P := by simp [star_sub, hsP]
  have hRu : (1 - P - P) ∈ unitary (H →L[ℂ] H) := Unitary.mem_iff.2 ⟨by rw [hsR, hRR], by rw [hsR, hRR]⟩
  set W : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨_, hRu⟩ with hWdef
  have hW : ∀ y, W y = y - P y - P y := fun y => rfl
  have hWU : ∀ (t : ℝ) y, expUnitary hC t (W y) = W (expUnitary hC t y) := by
    intro t y
    simp only [hW, map_sub, hPU]
  have hWU' : ∀ (t : ℝ) y, expUnitary hC t (W.symm y) = W.symm (expUnitary hC t y) := by
    intro t y
    apply W.injective
    rw [← hWU, W.apply_symm_apply, W.apply_symm_apply]
  have hgen := (generator_expUnitary hC).2.2
  have hUC : UnitaryCommutes W C :=
    ⟨sx_gen _ C hgen W hWU, sx_gen _ C hgen W.symm hWU'⟩
  have hQW := unitary_commute_bddFunctionalCalculus hC W
    (fun y => ⟨fun h => by simpa using (hUC.2 _ h).1, fun h => (hUC.1 _ h).1⟩)
    (fun y hy h => (hUC.1 y hy).2) (sx_indicator hF) x
  rw [ProjectionValuedMeasure.integral_indicator _ hF, hW, hW, map_sub, map_sub, sub_sub, sub_sub,
    sub_right_inj, ← two_smul ℂ, ← two_smul ℂ] at hQW
  exact ((smul_right_injective H (two_ne_zero : (2 : ℂ) ≠ 0)) hQW).symm

end General

/-! ### The magnetic momentum and the α-gauge Hamiltonian -/

section Landau

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral (BddMeasurable ProjectionValuedMeasure)
open Hilbert6.Spectral.Unbounded (spectralMeasure)

private lemma sx_hbar : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'

/-- **Strong commutation of the magnetic momentum with the α-gauge Hamiltonian.** For every
gauge `α`, all `m, e, B` and every direction `u`: let `U_v` be unitaries acting a.e. as the
magnetic translations `T_v`, let `H` have domain `G(dom H̄)` and act as `G H̄ G⁻¹` (`G` the gauge
unitary `e^{−iκxy}`, `κ = αeB/ħ`; `H̄` the closure of the Schwartz-core Landau-gauge Hamiltonian),
and let `C` be self-adjoint with `e^{iφ(s)} U_{su} = e^{−isC/ħ}`, `φ(s) = (eB/ħ)(2α − 1)u₁u₂s²/2`
(by round 14, `C = K̄_u`). Then every `e^{itC}` maps `dom H` onto itself, commutes with `H`, and
maps each eigenspace of `H` into itself; if `H` is self-adjoint, `e^{itC}` commutes with every
bounded Borel function of `H`, `e^{itC} e^{isH} = e^{isH} e^{itC}`, and the spectral projections of
`C` and `H` commute. -/
theorem magneticMomentum_strongCommute_gaugeHamiltonian (α m e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U v f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (C : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hC : IsSelfAdjoint C)
    (hCU : ∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f = expUnitary hC (-(s / (ℏ : ℝ))) f) :
    (∀ (t : ℝ) f, expUnitary hC t f ∈ H.domain ↔ f ∈ H.domain) ∧
    (∀ (t : ℝ) f (hf : f ∈ H.domain) (h : expUnitary hC t f ∈ H.domain),
      H ⟨expUnitary hC t f, h⟩ = expUnitary hC t (H ⟨f, hf⟩)) ∧
    (∀ (lam : ℂ) (t : ℝ) f (hf : f ∈ H.domain), H ⟨f, hf⟩ = lam • f →
      ∃ h : expUnitary hC t f ∈ H.domain, H ⟨expUnitary hC t f, h⟩ = lam • expUnitary hC t f) ∧
    ∀ hH : IsSelfAdjoint H,
      (∀ g : ℝ → ℂ, g ∈ BddMeasurable ℝ → ∀ (t : ℝ) f,
        expUnitary hC t ((spectralMeasure hH).integral g f) =
          (spectralMeasure hH).integral g (expUnitary hC t f)) ∧
      (∀ (s t : ℝ) f, expUnitary hC t (expUnitary hH s f) = expUnitary hH s (expUnitary hC t f)) ∧
      ∀ (E F : Set ℝ) f, spectralMeasure hC F (spectralMeasure hH E f) =
        spectralMeasure hH E (spectralMeasure hC F f) := by
  set c : ℝ → ℂ := fun t =>
    cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (-((ℏ : ℝ) * t)) ^ 2 / 2 : ℝ) : ℂ))
    with hcdef
  have hc : ∀ t, c t ≠ 0 := fun t => Complex.exp_ne_zero _
  have key : ∀ (t : ℝ) f, expUnitary hC t f = c t • U ((-((ℏ : ℝ) * t)) • u) f := by
    intro t f
    have h := hCU (-((ℏ : ℝ) * t)) f
    rw [show -(-((ℏ : ℝ) * t) / (ℏ : ℝ)) = t by field_simp [sx_hbar]] at h
    exact h.symm
  have hcom := fun t : ℝ => magneticTranslation_L2_commute_gaugeHamiltonian α m e B
    ((-((ℏ : ℝ) * t)) • u).1 ((-((ℏ : ℝ) * t)) • u).2 G hG H hDom hAct
    (U ((-((ℏ : ℝ) * t)) • u)) (hU _)
  have hD : ∀ (t : ℝ) f, expUnitary hC t f ∈ H.domain ↔ f ∈ H.domain := by
    intro t f
    rw [key, Submodule.smul_mem_iff _ (hc t)]
    exact (hcom t).1 f
  have hA : ∀ (t : ℝ) f (hf : f ∈ H.domain) (h : expUnitary hC t f ∈ H.domain),
      H ⟨expUnitary hC t f, h⟩ = expUnitary hC t (H ⟨f, hf⟩) := by
    intro t f hf h
    have hUf : U ((-((ℏ : ℝ) * t)) • u) f ∈ H.domain := ((hcom t).1 f).2 hf
    have hsub : (⟨expUnitary hC t f, h⟩ : H.domain) = c t • ⟨_, hUf⟩ :=
      Subtype.ext (key t f)
    rw [hsub, LinearPMap.map_smul, (hcom t).2 f hf hUf, key]
  refine ⟨hD, hA, fun lam t f hf hEq => ⟨(hD t f).2 hf, by rw [hA t f hf, hEq, map_smul]⟩,
    fun hH => strongCommute_of_expUnitary_commute hH hC hD hA⟩

/-- **Infinite degeneracy of the planar Landau levels.** For `m, e, B > 0`, every unitary `G` and
`H` with domain `G(dom H̄)` acting as `G H̄ G⁻¹` (`H̄` the closure of the Schwartz-core Landau-gauge
Hamiltonian; with `G` the gauge unitary this is the α-gauge Hamiltonian of round 12), each Landau
level `ħω_c(n + 1/2)` carries an orthonormal sequence of eigenvectors of `H`, and its eigenspace
`{f ∈ dom H : H f = ħω_c(n + 1/2) f}` is infinite-dimensional. -/
theorem landauGaugeHamiltonian_infiniteDegeneracy (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) (n : ℕ) :
    (∃ v : ℕ → Lp ℂ 2 (volume : Measure (ℝ × ℝ)), Orthonormal ℂ v ∧
      ∀ j, ∃ h : v j ∈ H.domain, H ⟨v j, h⟩ = (landauLevel m e B n : ℂ) • v j) ∧
    ¬ FiniteDimensional ℂ (Submodule.map H.domain.subtype
      (LinearMap.ker (H.toFun - (landauLevel m e B n : ℂ) • H.domain.subtype))) := by
  set L := landauSchwartzHamiltonian m e B
  set b := landauPlanarBasis m e B hMass hCharge hField
    (cyclotronOscillator m e B hMass hCharge hField)
  have hb : ∀ j : ℕ, ∃ h : b (n, j) ∈ L.closure.domain,
      L.closure ⟨b (n, j), h⟩ = (landauLevel m e B n : ℂ) • b (n, j) := by
    intro j
    obtain ⟨hD, hE⟩ := landauSchwartzHamiltonian_basis m e B hMass hCharge hField
      (cyclotronOscillator m e B hMass hCharge hField) (n, j)
    refine ⟨(LinearPMap.le_closure L).1 hD, ?_⟩
    rw [← (LinearPMap.le_closure L).2 (x := ⟨_, hD⟩) (y := ⟨_, (LinearPMap.le_closure L).1 hD⟩)
      rfl, hE]
  have hv : ∀ j : ℕ, ∃ h : G (b (n, j)) ∈ H.domain,
      H ⟨G (b (n, j)), h⟩ = (landauLevel m e B n : ℂ) • G (b (n, j)) := by
    intro j
    obtain ⟨h1, h2⟩ := hb j
    have h1' : G.symm (G (b (n, j))) ∈ L.closure.domain := by
      rw [G.symm_apply_apply]; exact h1
    have hd : G (b (n, j)) ∈ H.domain := (hDom _).2 h1'
    refine ⟨hd, ?_⟩
    have hsub : (⟨G.symm (G (b (n, j))), h1'⟩ : L.closure.domain) = ⟨b (n, j), h1⟩ :=
      Subtype.ext (G.symm_apply_apply _)
    rw [hAct _ hd h1', hsub, h2, map_smul]
  have hon : Orthonormal ℂ (fun j : ℕ => G (b (n, j))) :=
    (b.orthonormal.comp (fun j : ℕ => (n, j))
      (fun i j hij => (Prod.mk.inj hij).2)).comp_linearIsometryEquiv G
  refine ⟨⟨_, hon, hv⟩, fun hfin => ?_⟩
  set Eig := Submodule.map H.domain.subtype
    (LinearMap.ker (H.toFun - (landauLevel m e B n : ℂ) • H.domain.subtype))
  have hmem : ∀ j : ℕ, G (b (n, j)) ∈ Eig := by
    intro j
    obtain ⟨h, hE⟩ := hv j
    refine ⟨⟨_, h⟩, LinearMap.mem_ker.2 ?_, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply]
    exact sub_eq_zero.2 hE
  have hli : LinearIndependent ℂ (fun j : ℕ => (⟨G (b (n, j)), hmem j⟩ : Eig)) :=
    LinearIndependent.of_comp Eig.subtype hon.linearIndependent
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

end Landau

end Coelestis.AdvancedQuantum
