import Coelestis.AdvancedQuantum.LandauCompactSupportCore

/-!
# QA-19 · Joint spectral data of the pseudo-momentum and the α-gauge Landau Hamiltonian

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). `H_α = G H̄ G⁻¹` is the α-gauge Hamiltonian of
round 12 (`G` the gauge unitary, `H̄` the closure of the Landau-gauge Schwartz-core Hamiltonian),
`K_n` the closed span of `{G Ψ_{n,j}}_j`, which is the eigenspace of `H_α` at the Landau level
`λ_n = ħω_c(n + 1/2)` (round 16), and `C` a self-adjoint operator with `e^{iφ(s)} U_{su} = e^{−isC/ħ}`
(by round 14 `C` is the closed pseudo-momentum `K̄_u`). Proved here:

1. `reducing_of_expUnitary_invariant` (any complex Hilbert space): if a closed subspace `K` is
   invariant under every `e^{itC}` (`C` self-adjoint), then `K` reduces `C`: the orthogonal
   projection `P` onto `K` maps `dom C` into itself with `C P = P C` there; and the part of `C` in
   `K` (domain `K ∩ dom C`, action `C`) is a self-adjoint operator `C_K` on the Hilbert space `K`
   whose unitary group is the restriction of `e^{itC}`.
2. `magneticMomentum_levelReduction`: for every gauge `α`, `m, e, B > 0`, direction `u` and level
   `n`, under round 15/16's hypotheses: the level projection reduces `C`; the part `C_n` of `C` in
   `K_n` is self-adjoint on `K_n` with `e^{itC_n} = e^{itC}|_{K_n}`; and, if `H_α` is self-adjoint,
   the spectral projection `μ^{H_α}({λ_n})` (equal to the projection onto `K_n`) commutes with every
   spectral projection `μ^C(F)`, each of which maps `K_n` into itself.

**Assumptions.** All explicit: in (1) only `C` self-adjoint and `K` complete (closed) and
`e^{itC}`-invariant; in (2) `m, e, B > 0`, the a.e. clauses for the translations `U_v` and the gauge
unitary `G`, the domain/action clauses for `H`, the Stone identification of `C`; self-adjointness
of `H` is a hypothesis of the spectral clause only (it holds for the gauge unitary by QA-19.73).

**Proof sketch.** (1) `e^{itC}` is unitary and `e^{itC}* = e^{−itC}` keeps `K` invariant, so it
also keeps `K^⊥` invariant and commutes with `P`; difference quotients give `P dom C ⊆ dom C`,
`CP = PC` (as round 15 did for `1 − 2P`). The restricted group `W_t = e^{itC}|_K` is a strongly
continuous one-parameter unitary group of `K`; by Stone's theorem (Hilbert6 `stone`) its generator
`C_K` is self-adjoint with `W_t = e^{itC_K}`. The generator quotients of `W` are those of `e^{itC}`
read in `K` (`tendsto_subtype_rng`; `K` closed keeps the limit in `K`), and the generator of
`e^{itC}` is `C` (`generator_expUnitary`), so `dom C_K = K ∩ dom C` and `C_K = C` there.
(2) Invariance of `K_n` is round 16 (`magneticMomentum_unitary_levelEigenspace`); then (1). The
spectral clause is round 15's commutation of spectral projections with round 16's
`μ^{H}({λ_n}) = P_{K_n}`.

**Not covered.** The spectral measure of `C_n` is not identified with the restriction of `μ^C`
(Hilbert6 has no uniqueness theorem for spectral measures); the joint spectrum of `(K̄_u, H_α)` is
not computed.

Catalogue: toward QA-19 (proposed numbering after QA-19.86 in the round-18 report).
-/

set_option autoImplicit false

open MeasureTheory Complex Constants Filter Topology SchwartzMap
open QuantumMechanics.OneDimension
open scoped InnerProductSpace LinearPMap

namespace Coelestis.AdvancedQuantum

section General

open Hilbert6.Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A bounded operator commuting with every `U t` maps the generator's domain into itself and
commutes with the generator. -/
private theorem lj_gen (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (A : H →ₗ.[ℂ] H) (hgen : generator U = A)
    (P : H →L[ℂ] H) (hP : ∀ t x, U t (P x) = P (U t x)) (x : H) (hx : x ∈ A.domain) :
    ∃ h : P x ∈ A.domain, A ⟨P x, h⟩ = P (A ⟨x, hx⟩) := by
  subst hgen
  rw [exists_generator_eq_iff]
  have hq : generatorQuotient U (P x) = fun t => P (generatorQuotient U x t) := by
    funext t
    simp only [generatorQuotient, hP, map_sub, map_smul]
  rw [hq]
  exact (P.continuous.tendsto _).comp ((exists_generator_eq_iff U x _).1 ⟨hx, rfl⟩)

/-- `e^{itC}* = e^{−itC}`. -/
private theorem lj_inner {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C) (t : ℝ) (x y : H) :
    ⟪expUnitary hC t x, y⟫_ℂ = ⟪x, expUnitary hC (-t) y⟫_ℂ := by
  have hgrp := isOneParameterUnitaryGroup_expUnitary hC
  have hy : expUnitary hC t (expUnitary hC (-t) y) = y := by
    rw [← hgrp.map_add, add_neg_cancel, hgrp.map_zero]
  calc ⟪expUnitary hC t x, y⟫_ℂ
      = ⟪expUnitary hC t x, expUnitary hC t (expUnitary hC (-t) y)⟫_ℂ := by rw [hy]
    _ = _ := (expUnitary hC t).inner_map_map x _

/-- An `e^{itC}`-invariant closed subspace: its projection commutes with `e^{itC}`. -/
private theorem lj_proj {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hK : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K) (t : ℝ)
    (x : H) : expUnitary hC t (K.starProjection x) = K.starProjection (expUnitary hC t x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK t _ (K.starProjection_apply_mem x))
  intro w hw
  rw [← map_sub, lj_inner hC]
  exact Submodule.starProjection_inner_eq_zero (K := K) x _ (hK (-t) w hw)

/-- The restriction of `e^{itC}` to an invariant subspace. -/
private noncomputable def lj_W {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C) (K : Submodule ℂ H)
    (hK : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K) (t : ℝ) : K ≃ₗᵢ[ℂ] K where
  toFun x := ⟨expUnitary hC t (x : H), hK t x x.2⟩
  invFun x := ⟨expUnitary hC (-t) (x : H), hK (-t) x x.2⟩
  map_add' x y := Subtype.ext (map_add (expUnitary hC t) (x : H) (y : H))
  map_smul' c x := Subtype.ext (map_smul (expUnitary hC t) c (x : H))
  left_inv x := Subtype.ext (by
    change expUnitary hC (-t) (expUnitary hC t (x : H)) = x
    rw [← (isOneParameterUnitaryGroup_expUnitary hC).map_add, neg_add_cancel,
      (isOneParameterUnitaryGroup_expUnitary hC).map_zero])
  right_inv x := Subtype.ext (by
    change expUnitary hC t (expUnitary hC (-t) (x : H)) = x
    rw [← (isOneParameterUnitaryGroup_expUnitary hC).map_add, add_neg_cancel,
      (isOneParameterUnitaryGroup_expUnitary hC).map_zero])
  norm_map' x := (expUnitary hC t).norm_map (x : H)

private theorem lj_W_coe {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C) (K : Submodule ℂ H)
    (hK : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K) (t : ℝ) (x : K) :
    ((lj_W hC K hK t x : K) : H) = expUnitary hC t (x : H) := rfl

/-- **An `e^{itC}`-invariant closed subspace reduces `C`.** Let `C` be self-adjoint on a complex
Hilbert space and `K` a complete (closed) subspace with `e^{itC} K ⊆ K` for every `t`. Then the
orthogonal projection `P` onto `K` maps `dom C` into itself with `C P x = P C x`, and the part of
`C` in `K` — domain `{x ∈ K : x ∈ dom C}`, action `x ↦ C x` — is a self-adjoint operator `C_K` on
the Hilbert space `K` whose unitary group `e^{itC_K}` is the restriction of `e^{itC}`. -/
theorem reducing_of_expUnitary_invariant {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C)
    (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K) :
    (∀ x (hx : x ∈ C.domain), ∃ h : K.starProjection x ∈ C.domain,
      C ⟨K.starProjection x, h⟩ = K.starProjection (C ⟨x, hx⟩)) ∧
    ∃ (CK : K →ₗ.[ℂ] K) (hCK : IsSelfAdjoint CK),
      (∀ x : K, x ∈ CK.domain ↔ (x : H) ∈ C.domain) ∧
      (∀ (x : K) (hx : x ∈ CK.domain) (hx' : (x : H) ∈ C.domain),
        ((CK ⟨x, hx⟩ : K) : H) = C ⟨x, hx'⟩) ∧
      ∀ (t : ℝ) (x : K), ((expUnitary hCK t x : K) : H) = expUnitary hC t (x : H) := by
  have hgen := (generator_expUnitary hC).2.2
  have hKc : IsClosed (K : Set H) := (completeSpace_coe_iff_isComplete.1 ‹_›).isClosed
  refine ⟨fun x hx => lj_gen _ C hgen K.starProjection (lj_proj hC K hK) x hx, ?_⟩
  set W := lj_W hC K hK with hWdef
  have hWg : IsOneParameterUnitaryGroup W :=
    ⟨fun x => Subtype.ext ((isOneParameterUnitaryGroup_expUnitary hC).map_zero (x : H)),
      fun s t x => Subtype.ext ((isOneParameterUnitaryGroup_expUnitary hC).map_add s t (x : H))⟩
  have hWc : IsStronglyContinuous W := fun x =>
    ((generator_expUnitary hC).2.1 (x : H)).subtype_mk _
  obtain ⟨hA, -, hWA, -⟩ := stone hWg hWc
  -- generator quotients of `W`, read in `H`
  have hq : ∀ (x : K) (t : ℝ),
      ((generatorQuotient W x t : K) : H) = generatorQuotient (expUnitary hC) (x : H) t := by
    intro x t
    simp only [generatorQuotient, Submodule.coe_smul, Submodule.coe_sub, hWdef, lj_W_coe]
  have hlim : ∀ (x : K) (y : K), Tendsto (generatorQuotient W x) (𝓝[≠] 0) (𝓝 y) ↔
      Tendsto (generatorQuotient (expUnitary hC) (x : H)) (𝓝[≠] 0) (𝓝 (y : H)) := by
    intro x y
    rw [tendsto_subtype_rng]
    exact Iff.of_eq (congrArg (fun f => Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 (y : H)))
      (funext (hq x)))
  have hgenC : ∀ (x : H) (y : H), (∃ h : x ∈ C.domain, C ⟨x, h⟩ = y) ↔
      Tendsto (generatorQuotient (expUnitary hC) x) (𝓝[≠] 0) (𝓝 y) := by
    intro x y
    rw [← exists_generator_eq_iff, hgen]
  have hdom : ∀ x : K, x ∈ (generator W).domain ↔ (x : H) ∈ C.domain := by
    intro x
    constructor
    · intro hx
      have h1 := (exists_generator_eq_iff W x _).1 ⟨hx, rfl⟩
      exact ((hgenC _ _).2 ((hlim _ _).1 h1)).1
    · intro hx
      have h1 := (hgenC _ _).1 ⟨hx, rfl⟩
      have hmem : C ⟨x, hx⟩ ∈ K := hKc.mem_of_tendsto h1
        (Eventually.of_forall fun t => by
          rw [← hq x t]
          exact (generatorQuotient W x t).2)
      exact ((exists_generator_eq_iff W x ⟨_, hmem⟩).2 ((hlim _ _).2 h1)).1
  have hact : ∀ (x : K) (hx : x ∈ (generator W).domain) (hx' : (x : H) ∈ C.domain),
      ((generator W ⟨x, hx⟩ : K) : H) = C ⟨x, hx'⟩ := by
    intro x hx hx'
    have h1 := (hlim _ _).1 ((exists_generator_eq_iff W x _).1 ⟨hx, rfl⟩)
    have h2 := (hgenC _ _).1 ⟨hx', rfl⟩
    exact tendsto_nhds_unique h1 h2
  exact ⟨generator W, hA, hdom, hact, fun t x =>
    (congrArg (fun V : K ≃ₗᵢ[ℂ] K => ((V x : K) : H)) (hWA t)).symm.trans (lj_W_coe hC K hK t x)⟩

end General

/-! ### The Landau levels reduce the pseudo-momentum -/

section Landau

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral.Unbounded (spectralMeasure)

/-- **Joint spectral data of `K̄_u` and `H_α` on a Landau level.** For every gauge `α`,
`m, e, B > 0`, direction `u`, planar Landau basis `Ψ` and level `n`, under the hypotheses of
`magneticMomentum_strongCommute_gaugeHamiltonian` (`U_v` acting a.e. as the magnetic translations,
`G` the gauge unitary, `H = G H̄ G⁻¹`, `C` self-adjoint with `e^{iφ(s)}U_{su} = e^{−isC/ħ}`; by
round 14 `C = K̄_u`), let `K_n` be the closed span of `{G Ψ_{n,j}}_j` (the level-`n` eigenspace of
`H`). Then
* the projection `P_n` onto `K_n` maps `dom C` into itself and `C P_n = P_n C` there;
* the part `C_n` of `C` in `K_n` (domain `K_n ∩ dom C`, action `C`) is self-adjoint on `K_n` and
  `e^{itC_n} = e^{itC}` on `K_n`;
* if `H` is self-adjoint, `μ^H({ħω_c(n + 1/2)}) = P_n`, it commutes with every spectral projection
  `μ^C(F)`, and each `μ^C(F)` maps `K_n` into itself. -/
theorem magneticMomentum_levelReduction (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (u : ℝ × ℝ) (Q' : HarmonicOscillator)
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
        U (s • u) f = expUnitary hC (-(s / (ℏ : ℝ))) f) (n : ℕ) :
    (∀ f (hf : f ∈ C.domain), ∃ h : (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection
          f ∈ C.domain,
      C ⟨_, h⟩ = (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection
          (C ⟨f, hf⟩)) ∧
    (∃ (Cn : (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure →ₗ.[ℂ]
        (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure)
        (hCn : IsSelfAdjoint Cn),
      (∀ x, x ∈ Cn.domain ↔ (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∈ C.domain) ∧
      (∀ x (hx : x ∈ Cn.domain) (hx' : (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∈ C.domain),
        ((Cn ⟨x, hx⟩ : _) : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = C ⟨x, hx'⟩) ∧
      ∀ (t : ℝ) x, ((expUnitary hCn t x : _) : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
        expUnitary hC t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) ∧
    ∀ hH : IsSelfAdjoint H,
      spectralMeasure hH {landauLevel m e B n} = (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection ∧
      (∀ (F : Set ℝ) f, spectralMeasure hC F (spectralMeasure hH {landauLevel m e B n} f) =
        spectralMeasure hH {landauLevel m e B n} (spectralMeasure hC F f)) ∧
      ∀ (F : Set ℝ) f, f ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure →
        spectralMeasure hC F f ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure := by
  set K := (Submodule.span ℂ (Set.range fun j : ℕ =>
    G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure with hKdef
  obtain ⟨-, W, hW, -⟩ := magneticMomentum_unitary_levelEigenspace α m e B hMass hCharge hField u Q'
    U hU G hG H hDom hAct C hC hCU n
  have hK : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K := by
    intro t x hx
    have h := (W t ⟨x, hx⟩).2
    rw [hW] at h
    exact h
  obtain ⟨h1, h2⟩ := reducing_of_expUnitary_invariant hC K hK
  refine ⟨h1, h2, fun hH => ?_⟩
  have hP := landauGaugeHamiltonian_levelProjection m e B hMass hCharge hField Q' G H hDom hAct hH n
  have hcomm := ((magneticMomentum_strongCommute_gaugeHamiltonian α m e B u U hU G hG H hDom hAct
    C hC hCU).2.2.2 hH).2.2
  refine ⟨hP, fun F f => hcomm _ F f, fun F f hf => ?_⟩
  have h := hcomm {landauLevel m e B n} F f
  rw [hP, (Submodule.starProjection_eq_self_iff).2 hf] at h
  rw [← Submodule.starProjection_eq_self_iff, ← h]

end Landau

end Coelestis.AdvancedQuantum
