import Coelestis.AdvancedQuantum.LandauPseudoMomentumStrongCommute
import Hilbert6.Spectral.Unbounded.Eigenvector

/-!
# QA-19 · Landau-level eigenspaces, level projections and weak eigenfunctions

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). `H̄` is the closure of the Landau-gauge
Hamiltonian on `𝓢(ℝ²)`, diagonal in every planar Landau basis `Ψ_{n,j}` with eigenvalue
`λ_n = ħω_c(n + 1/2)` (real-tree `LandauClosureSpectrum`); `H_α = G H̄ G⁻¹` is the α-gauge
Hamiltonian of round 12. Proved here (`m, e, B > 0` throughout):

1. `landauSchwartzHamiltonian_closure_levelEigenspace`: `f` is an eigenvector of `H̄` at `λ_n`
   (with `f ∈ dom H̄`) iff its coefficients `⟨Ψ_{k,j}, f⟩` vanish for `k ≠ n`, iff `f` lies in the
   closed linear span of `{Ψ_{n,j}}_j`;
2. `landauGaugeHamiltonian_levelEigenspace`: for every unitary `G` and `H` with domain `G(dom H̄)`
   acting as `G H̄ G⁻¹`, the eigenspace `{f ∈ dom H : H f = λ_n f}` equals the closed span of
   `{G Ψ_{n,j}}_j`;
3. `landauGaugeHamiltonian_levelProjection`: if moreover `H` is self-adjoint, its spectral
   projection `μ^H({λ_n})` is the orthogonal projection onto that closed span;
4. `magneticMomentum_unitary_levelEigenspace`: in gauge `α`, for every self-adjoint `C` generating
   the rephased magnetic translations (`C = K̄_u` by round 14), each `e^{itC}` restricts to a unitary
   `W_t` of the infinite-dimensional level eigenspace, with `W_{s+t} = W_s W_t`;
5. `landauGaugeHamiltonian_weakEigenfunction`: if `ψ ∈ L²(ℝ²)` and
   `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every Schwartz `φ` (`H_α φ` the pointwise differential
   expression), then `ψ ∈ dom H_α`, `H_α ψ = E ψ`, and for `ψ ≠ 0`, `E` is a Landau level `λ_n`
   and `ψ` lies in the closed span of `{G Ψ_{n,j}}_j`.

**Proof sketch.** (1) `H̄` multiplies the coordinate of `Ψ_i` by `λ_{i.1}`
(`landauSchwartzHamiltonian_closure_repr`); the levels are distinct, so `H̄ f = λ_n f` kills every
coordinate off level `n`; conversely those coefficients make `(λ_{i.1}⟨Ψ_i, f⟩)` equal to
`λ_n⟨Ψ_i, f⟩ ∈ ℓ²` (`landauSchwartzHamiltonian_closure_domain`). The closed span is the set where
the off-level coefficients vanish (closed, contains the generators; conversely the Hilbert-basis
expansion of `f` has partial sums in the span). (2) Transport by `G`. (3) Both projections are
bounded and agree on the orthonormal basis `G Ψ_i`: the eigenvector property gives
`μ^H({λ_n}) G Ψ_i = 1_{λ_n}(λ_{i.1}) G Ψ_i` (Hilbert6 `spectralMeasure_integral_apply_of_eigenvector`).
(4) Round 15 maps level eigenvectors to level eigenvectors under `e^{itC}`; the group law gives the
inverse. (5) The weak equation says `ψ ∈ dom L_α†` with `L_α† ψ = Ē ψ` (`L_α` = `H_α` on `𝓢`);
QA-19.75 gives `L_α† = (closure L_α)† = closure L_α = H_α`; the diagonal description forces
`Ē = λ_n` whenever `ψ ≠ 0`.

**Assumptions.** All explicit: `m, e, B > 0`; in (2)–(3) `G` any unitary and `H` given by its domain
and action clauses (self-adjointness of `H` an explicit hypothesis in (3); it holds for the gauge
unitary by QA-19.73); in (4) round 15's hypotheses (a.e. clauses for `U_v` and `G`, the Stone
identification of `C`); in (5) the gauge clause for `G` and the weak equation with the integrals as
written (Bochner integrals; both are finite since `H_α φ, φ ∈ 𝓢`).

**Not covered.** Weak eigenfunctions only in `L²(ℝ²)` (not `L²_loc`/`𝒟'`); joint spectral
resolution of `(K̄_u, H_α)`.

Catalogue: toward QA-19 (proposed numbering after QA-19.80 in the round-16 report).
-/

set_option autoImplicit false

open MeasureTheory Complex Constants Filter Topology SchwartzMap
open QuantumMechanics.OneDimension
open scoped InnerProductSpace LinearPMap

namespace Coelestis.AdvancedQuantum

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Membership in the eigenspace written as a submodule. -/
private theorem le_mem_eig (H : E →ₗ.[ℂ] E) (c : ℂ) (f : E) :
    f ∈ Submodule.map H.domain.subtype (LinearMap.ker (H.toFun - c • H.domain.subtype)) ↔
      ∃ hf : f ∈ H.domain, H ⟨f, hf⟩ = c • f := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have h := LinearMap.mem_ker.1 hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h
    exact h
  · rintro ⟨hf, hE⟩
    refine ⟨⟨f, hf⟩, LinearMap.mem_ker.2 ?_, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply]
    exact sub_eq_zero.2 hE

/-- For an orthonormal family `v` indexed by `ℕ × ℕ` with `f = ∑ ⟨v i, f⟩ v i`, the closed span of
the `n`-th row is the set of vectors whose coefficients vanish off that row. -/
private theorem le_closedSpan_iff (v : ℕ × ℕ → E) (hv : Orthonormal ℂ v)
    (hsum : ∀ f : E, HasSum (fun i => ⟪v i, f⟫_ℂ • v i) f) (n : ℕ) (f : E) :
    f ∈ (Submodule.span ℂ (Set.range fun j : ℕ => v (n, j))).topologicalClosure ↔
      ∀ i : ℕ × ℕ, i.1 ≠ n → ⟪v i, f⟫_ℂ = 0 := by
  constructor
  · intro hf
    let K : Submodule ℂ E :=
      { carrier := {g | ∀ i : ℕ × ℕ, i.1 ≠ n → ⟪v i, g⟫_ℂ = 0}
        add_mem' := fun {a b} ha hb i hi => by rw [inner_add_right, ha i hi, hb i hi, add_zero]
        zero_mem' := fun i _ => inner_zero_right _
        smul_mem' := fun c a ha i hi => by rw [inner_smul_right, ha i hi, mul_zero] }
    have hK : IsClosed (K : Set E) := by
      have hset : (K : Set E) = ⋂ i : ℕ × ℕ, ⋂ (_ : i.1 ≠ n), {g | ⟪v i, g⟫_ℂ = 0} := by
        ext g
        simp [K]
      rw [hset]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hle : Submodule.span ℂ (Set.range fun j : ℕ => v (n, j)) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩ i hi
      exact hv.2 fun h => hi (by rw [h])
    exact Submodule.topologicalClosure_minimal _ hle hK hf
  · intro hf
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hsum f)
      (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
    obtain ⟨a, j⟩ := i
    by_cases hi : a = n
    · subst hi
      exact Submodule.le_topologicalClosure _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    · rw [hf (a, j) hi, zero_smul]
      exact Submodule.zero_mem _

end General

section Landau

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral (BddMeasurable ProjectionValuedMeasure)
open Hilbert6.Spectral.Unbounded (spectralMeasure)

/-- Distinct Landau levels for `m, e, B > 0`. -/
private theorem le_level_inj (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {k n : ℕ} (h : (landauLevel m e B k : ℂ) = landauLevel m e B n) : k = n := by
  have hω : (ℏ : ℝ) * cyclotronFrequency m e B ≠ 0 := by
    have := ℏ_pos
    unfold cyclotronFrequency
    positivity
  have h' : landauLevel m e B k = landauLevel m e B n := by exact_mod_cast h
  unfold landauLevel at h'
  have h'' := mul_left_cancel₀ hω h'
  exact_mod_cast (by linarith : (k : ℝ) = n)

/-- An eigenvector of `H̄` with eigenvalue `μ` has `(λ_{i.1} − μ)⟨Ψ_i, f⟩ = 0` for all `i`. -/
private theorem le_closure_eig (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (μ : ℂ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hE : (landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩ = μ • f) (i : ℕ × ℕ) :
    ((landauLevel m e B i.1 : ℂ) - μ) *
      (landauPlanarBasis m e B hMass hCharge hField Q').repr f i = 0 := by
  have h := landauSchwartzHamiltonian_closure_repr m e B hMass hCharge hField Q' ⟨f, hf⟩ i
  rw [hE, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
  have h' : μ * (landauPlanarBasis m e B hMass hCharge hField Q').repr f i =
      (landauLevel m e B i.1 : ℂ) * (landauPlanarBasis m e B hMass hCharge hField Q').repr f i := h
  linear_combination -h'

/-- Level-`n` eigenvectors of `H̄` are exactly the vectors with no coefficient off level `n`. -/
private theorem le_closure_eig_iff (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (n : ℕ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (∃ hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain,
        (landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩ = (landauLevel m e B n : ℂ) • f) ↔
      ∀ i : ℕ × ℕ, i.1 ≠ n →
        ⟪landauPlanarBasis m e B hMass hCharge hField Q' i, f⟫_ℂ = 0 := by
  have hrepr := landauSchwartzHamiltonian_closure_repr m e B hMass hCharge hField Q'
  have hdom := landauSchwartzHamiltonian_closure_domain m e B hMass hCharge hField Q' f
  set b := landauPlanarBasis m e B hMass hCharge hField Q'
  constructor
  · rintro ⟨hf, hE⟩ i hi
    have h := le_closure_eig m e B hMass hCharge hField Q' _ f hf hE i
    rw [← b.repr_apply_apply]
    exact (mul_eq_zero.1 h).resolve_left fun h0 =>
      hi (le_level_inj m e B hMass hCharge hField (sub_eq_zero.1 h0))
  · intro h0
    have hc : ∀ i : ℕ × ℕ, (landauLevel m e B i.1 : ℂ) * b.repr f i =
        (landauLevel m e B n : ℂ) * b.repr f i := by
      intro i
      by_cases hi : i.1 = n
      · rw [hi]
      · rw [b.repr_apply_apply, h0 i hi, mul_zero, mul_zero]
    have hmem : Memℓp (fun i : ℕ × ℕ => (landauLevel m e B i.1 : ℂ) * b.repr f i) 2 := by
      have hfun : (fun i : ℕ × ℕ => (landauLevel m e B i.1 : ℂ) * b.repr f i) =
          fun i => (landauLevel m e B n : ℂ) * b.repr f i := funext hc
      rw [hfun]
      exact (lp.memℓp (b.repr f)).const_mul _
    have hf := hdom.2 hmem
    refine ⟨hf, b.repr.injective (lp.ext (funext fun i => ?_))⟩
    rw [hrepr ⟨f, hf⟩ i, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact hc i

/-- Transport of eigenvectors through `H = G H̄ G⁻¹`. -/
private theorem le_transfer (m e B : ℝ)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (c : ℂ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (∃ hf : f ∈ H.domain, H ⟨f, hf⟩ = c • f) ↔
      ∃ hg : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain,
        (landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hg⟩ = c • G.symm f := by
  constructor
  · rintro ⟨hf, hE⟩
    have hg := (hDom f).1 hf
    refine ⟨hg, ?_⟩
    have h := congrArg G.symm (hAct f hf hg)
    rw [G.symm_apply_apply] at h
    rw [← h, hE, map_smul]
  · rintro ⟨hg, hE⟩
    have hf := (hDom f).2 hg
    exact ⟨hf, by rw [hAct f hf hg, hE, map_smul, G.apply_symm_apply]⟩

private theorem le_inner_symm
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (x f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : ⟪x, G.symm f⟫_ℂ = ⟪G x, f⟫_ℂ := by
  rw [← G.inner_map_map, G.apply_symm_apply]

private theorem le_hasSum (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    HasSum (fun i => ⟪G (landauPlanarBasis m e B hMass hCharge hField Q' i), f⟫_ℂ •
      G (landauPlanarBasis m e B hMass hCharge hField Q' i)) f := by
  set b := landauPlanarBasis m e B hMass hCharge hField Q'
  have h := (b.hasSum_repr (G.symm f)).map G G.continuous
  rw [G.apply_symm_apply] at h
  have hfun : (fun i => ⟪G (b i), f⟫_ℂ • G (b i)) = (G ∘ fun i => b.repr (G.symm f) i • b i) :=
    funext fun i => by
      rw [Function.comp_apply, map_smul, b.repr_apply_apply, le_inner_symm]
  rw [hfun]
  exact h

/-- **Level eigenspace of the closed Landau-gauge Hamiltonian.** For `m, e, B > 0`, every planar
Landau basis `Ψ` and every level `n`: `f ∈ dom H̄` with `H̄ f = ħω_c(n + 1/2) f` holds exactly when
the coefficients `⟨Ψ_{k,j}, f⟩` vanish for `k ≠ n`, and exactly when `f` lies in the closed linear
span of `{Ψ_{n,j}}_j`. -/
theorem landauSchwartzHamiltonian_closure_levelEigenspace (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (Q' : HarmonicOscillator) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ((∃ hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain,
        (landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩ = (landauLevel m e B n : ℂ) • f) ↔
      ∀ i : ℕ × ℕ, i.1 ≠ n → (landauPlanarBasis m e B hMass hCharge hField Q').repr f i = 0) ∧
    ((∃ hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain,
        (landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩ = (landauLevel m e B n : ℂ) • f) ↔
      f ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
        landauPlanarBasis m e B hMass hCharge hField Q' (n, j))).topologicalClosure) := by
  have h1 := le_closure_eig_iff m e B hMass hCharge hField Q' n f
  have h2 := le_closedSpan_iff _ (landauPlanarBasis m e B hMass hCharge hField Q').orthonormal
    (fun g => by simpa [HilbertBasis.repr_apply_apply] using
      (landauPlanarBasis m e B hMass hCharge hField Q').hasSum_repr g) n f
  refine ⟨h1.trans ?_, h1.trans h2.symm⟩
  simp only [HilbertBasis.repr_apply_apply]

/-- **Level eigenspace of the conjugated Hamiltonian.** For `m, e, B > 0`, every planar Landau
basis `Ψ`, every unitary `G` and `H` with domain `G(dom H̄)` acting as `G H̄ G⁻¹` (with `G` the
gauge unitary this is the α-gauge Hamiltonian of round 12): the eigenspace
`{f ∈ dom H : H f = ħω_c(n + 1/2) f}` is the closed linear span of `{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_levelEigenspace (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) (n : ℕ) :
    Submodule.map H.domain.subtype
        (LinearMap.ker (H.toFun - (landauLevel m e B n : ℂ) • H.domain.subtype)) =
      (Submodule.span ℂ (Set.range fun j : ℕ =>
        G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure := by
  ext f
  refine (le_mem_eig H _ f).trans ((le_transfer m e B G H hDom hAct _ f).trans
    ((le_closure_eig_iff m e B hMass hCharge hField Q' n (G.symm f)).trans ?_))
  refine Iff.trans ?_ (le_closedSpan_iff (fun i => G (landauPlanarBasis m e B hMass hCharge hField Q' i))
    ((landauPlanarBasis m e B hMass hCharge hField Q').orthonormal.comp_linearIsometryEquiv G)
    (le_hasSum m e B hMass hCharge hField Q' G) n f).symm
  simp only [le_inner_symm]

/-- **Spectral projection onto a Landau level.** Under the hypotheses of
`landauGaugeHamiltonian_levelEigenspace`, if `H` is self-adjoint then its spectral projection
`μ^H({ħω_c(n + 1/2)})` is the orthogonal projection onto the closed span of `{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_levelProjection (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (hH : IsSelfAdjoint H) (n : ℕ) :
    spectralMeasure hH {landauLevel m e B n} =
      (Submodule.span ℂ (Set.range fun j : ℕ =>
        G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection := by
  set b := landauPlanarBasis m e B hMass hCharge hField Q'
  set K := (Submodule.span ℂ (Set.range fun j : ℕ => G (b (n, j)))).topologicalClosure
  have hv : Orthonormal ℂ (fun i => G (b i)) := b.orthonormal.comp_linearIsometryEquiv G
  have hsum : ∀ f, HasSum (fun i => ⟪G (b i), f⟫_ℂ • G (b i)) f :=
    le_hasSum m e B hMass hCharge hField Q' G
  have hK : ∀ f, f ∈ K ↔ ∀ i : ℕ × ℕ, i.1 ≠ n → ⟪G (b i), f⟫_ℂ = 0 :=
    le_closedSpan_iff (fun i => G (b i)) hv hsum n
  -- every `G Ψ_i` is an eigenvector of `H` at `λ_{i.1}`
  have heig : ∀ i : ℕ × ℕ, ∃ h : G (b i) ∈ H.domain,
      H ⟨G (b i), h⟩ = ((landauLevel m e B i.1 : ℝ) : ℂ) • G (b i) := by
    intro i
    refine (le_transfer m e B G H hDom hAct _ _).2 ?_
    rw [G.symm_apply_apply]
    refine (le_closure_eig_iff m e B hMass hCharge hField Q' i.1 (b i)).2 fun k hk => ?_
    exact b.orthonormal.2 fun h => hk (by rw [h])
  have hbasis : ∀ i : ℕ × ℕ, spectralMeasure hH {landauLevel m e B n} (G (b i)) =
      K.starProjection (G (b i)) := by
    intro i
    obtain ⟨h, hE⟩ := heig i
    have hind : ({landauLevel m e B n} : Set ℝ).indicator (1 : ℝ → ℂ) ∈ BddMeasurable ℝ :=
      ⟨measurable_const.indicator (measurableSet_singleton _), 1, fun x => by
        by_cases hx : x = landauLevel m e B n <;> simp [hx]⟩
    have hP := Hilbert6.Spectral.Unbounded.spectralMeasure_integral_apply_of_eigenvector hH h hE hind
    rw [ProjectionValuedMeasure.integral_indicator _ (measurableSet_singleton _)] at hP
    rw [hP]
    by_cases hi : i.1 = n
    · have hmem : G (b i) ∈ K := by
        obtain ⟨a, j⟩ := i
        simp only at hi
        subst hi
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [Submodule.starProjection_eq_self_iff.2 hmem, hi]
      simp
    · have hne : landauLevel m e B i.1 ≠ landauLevel m e B n := fun h' =>
        hi (le_level_inj m e B hMass hCharge hField (by rw [h']))
      have horth : G (b i) ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [inner_eq_zero_symm]
        exact (hK u).1 hu i hi
      rw [(Submodule.starProjection_apply_eq_zero_iff K).2 horth]
      simp [hne]
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 := (spectralMeasure hH {landauLevel m e B n}).hasSum (hsum f)
  have h2 := K.starProjection.hasSum (hsum f)
  have hfun : (fun i => spectralMeasure hH {landauLevel m e B n} (⟪G (b i), f⟫_ℂ • G (b i))) =
      fun i => K.starProjection (⟪G (b i), f⟫_ℂ • G (b i)) :=
    funext fun i => by rw [map_smul, map_smul, hbasis i]
  rw [hfun] at h1
  exact h1.unique h2

/-- **The magnetic momentum acts unitarily on each Landau level.** In gauge `α` with `m, e, B > 0`,
under the hypotheses of `magneticMomentum_strongCommute_gaugeHamiltonian` (`U_v` acting a.e. as the
magnetic translations, `G` the gauge unitary, `H = G H̄ G⁻¹`, `C` self-adjoint with
`e^{iφ(s)}U_{su} = e^{−isC/ħ}`; by round 14 `C = K̄_u`), for every planar Landau basis `Ψ` and every
level `n` the closed span `K_n` of `{G Ψ_{n,j}}_j` (the level eigenspace of `H`) is
infinite-dimensional and each `e^{itC}` restricts to a unitary `W_t` of `K_n`, with
`W_{s+t} = W_s W_t`. -/
theorem magneticMomentum_unitary_levelEigenspace (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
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
    ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : ℕ =>
        G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure ∧
    ∃ W : ℝ → ((Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure ≃ₗᵢ[ℂ]
        (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure),
      (∀ (t : ℝ) x, (W t x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
        expUnitary hC t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) ∧
      ∀ (s t : ℝ) x, W (s + t) x = W s (W t x) := by
  set b := landauPlanarBasis m e B hMass hCharge hField Q'
  set K := (Submodule.span ℂ (Set.range fun j : ℕ => G (b (n, j)))).topologicalClosure
  have hEig : Submodule.map H.domain.subtype
      (LinearMap.ker (H.toFun - (landauLevel m e B n : ℂ) • H.domain.subtype)) = K :=
    landauGaugeHamiltonian_levelEigenspace m e B hMass hCharge hField Q' G H hDom hAct n
  have hinv := (magneticMomentum_strongCommute_gaugeHamiltonian α m e B u U hU G hG H hDom hAct C hC
    hCU).2.2.1
  have hgrp := isOneParameterUnitaryGroup_expUnitary hC
  have hKt : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K := by
    intro t x hx
    rw [← hEig, le_mem_eig] at hx ⊢
    obtain ⟨hx, hE⟩ := hx
    exact hinv _ t x hx hE
  refine ⟨fun hfin => ?_, ?_⟩
  · have hon : Orthonormal ℂ (fun j : ℕ => G (b (n, j))) :=
      (b.orthonormal.comp (fun j : ℕ => (n, j))
        (fun i j hij => (Prod.mk.inj hij).2)).comp_linearIsometryEquiv G
    have hmem : ∀ j : ℕ, G (b (n, j)) ∈ K := fun j =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
    have hli : LinearIndependent ℂ (fun j : ℕ => (⟨G (b (n, j)), hmem j⟩ : K)) :=
      LinearIndependent.of_comp K.subtype hon.linearIndependent
    exact Module.Finite.not_linearIndependent_of_infinite _ hli
  · let W : ℝ → (K ≃ₗᵢ[ℂ] K) := fun t =>
      { toFun := fun x => ⟨expUnitary hC t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), hKt t x x.2⟩
        invFun := fun x =>
          ⟨expUnitary hC (-t) (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), hKt (-t) x x.2⟩
        map_add' := fun x y => Subtype.ext (map_add (expUnitary hC t)
          (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (y : Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
        map_smul' := fun c x => Subtype.ext (map_smul (expUnitary hC t) c
          (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
        left_inv := fun x => Subtype.ext (by
          change expUnitary hC (-t) (expUnitary hC t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) = x
          rw [← hgrp.map_add, neg_add_cancel, hgrp.map_zero])
        right_inv := fun x => Subtype.ext (by
          change expUnitary hC t (expUnitary hC (-t) (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) = x
          rw [← hgrp.map_add, add_neg_cancel, hgrp.map_zero])
        norm_map' := fun x =>
          (expUnitary hC t).norm_map (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) }
    refine ⟨W, fun t x => rfl, fun s t x => Subtype.ext ?_⟩
    exact hgrp.map_add s t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))

/-- **Weak eigenfunctions are eigenfunctions.** For every gauge `α` and `m, e, B > 0`, let `G` be
a unitary acting a.e. as the gauge phase `e^{−iκxy}` (`κ = αeB/ħ`) and `H` have domain `G(dom H̄)`
and act as `G H̄ G⁻¹` (the α-gauge Hamiltonian of round 12). If `ψ ∈ L²(ℝ²)` satisfies the weak
eigen-equation `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every Schwartz `φ` (`H_α φ` the pointwise
differential expression), then `ψ ∈ dom H` and `H ψ = E ψ`; if `ψ ≠ 0`, `E` is a Landau level
`ħω_c(n + 1/2)` and, for every planar Landau basis `Ψ`, `ψ` lies in the closed span of
`{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_weakEigenfunction (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (ψ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (E : ℂ)
    (hW : ∀ φ : 𝓢(ℝ × ℝ, ℂ),
      ∫ p, starRingEnd ℂ (ψ p) * magneticHamiltonian α m e B (fun x y => φ (x, y)) p.1 p.2 =
        E * ∫ p, starRingEnd ℂ (ψ p) * φ p) :
    ∃ hψ : ψ ∈ H.domain, H ⟨ψ, hψ⟩ = E • ψ ∧
      (ψ ≠ 0 → ∃ n : ℕ, E = landauLevel m e B n ∧ ∀ Q' : HarmonicOscillator,
        ψ ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure) := by
  obtain ⟨G', hG', H', hDom', hAct', L, hLdom, hLact, hLcl, hLclH, hLess, -⟩ :=
    landauGaugeHamiltonian_schwartz_core α m e B hMass hCharge hField
  have hGG : G = G' := LinearIsometryEquiv.ext fun f => Lp.ext ((hG f).trans (hG' f).symm)
  subst hGG
  have hdense : Dense (L.domain : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) := by
    have hset : (L.domain : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) =
        ((landauSchwartzHamiltonian m e B).domain : Set _) := by
      ext f
      rw [SetLike.mem_coe, hLdom, SetLike.mem_coe, landauSchwartzHamiltonian_domain]
      rfl
    rw [hset]
    exact landauSchwartzHamiltonian_hasDenseDomain m e B
  have hcoe : ∀ s : 𝓢(ℝ × ℝ, ℂ), (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s := fun s =>
    s.coeFn_toLp two_ne_zero volume
  have key : ∀ x : L.domain, ⟪starRingEnd ℂ E • ψ, (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))⟫_ℂ =
      ⟪ψ, L x⟫_ℂ := by
    rintro ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := (hLdom x).1 hx
    have h1 : ⟪ψ, schwartzL2 s⟫_ℂ = ∫ p, starRingEnd ℂ (ψ p) * s p := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe s] with p hp
      rw [hp]
      simp [mul_comm]
    have h2 : ⟪ψ, L ⟨schwartzL2 s, hx⟩⟫_ℂ = ∫ p, starRingEnd ℂ (ψ p) *
        magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hLact s hx] with p hp
      rw [hp]
      simp [mul_comm]
    rw [inner_smul_left, Complex.conj_conj, h2, hW s, h1]
  have hmem : ψ ∈ L†.domain := LinearPMap.mem_adjoint_domain_of_exists ψ ⟨_, key⟩
  have hadj : L† ⟨ψ, hmem⟩ = starRingEnd ℂ E • ψ := LinearPMap.adjoint_apply_eq hdense _ key
  have hLadj : L† = H' := by
    rw [← LinearPMap.IsUnbounded.adjoint_closure_eq_adjoint ⟨hdense, hLcl⟩, ← hLclH]
    exact hLess
  subst hLadj
  -- `ψ` is an eigenvector of `H` with eigenvalue `Ē`
  have hψ : ψ ∈ H.domain := (hDom ψ).2 ((hDom' ψ).1 hmem)
  have hHψ : H ⟨ψ, hψ⟩ = starRingEnd ℂ E • ψ := by
    rw [hAct ψ hψ ((hDom' ψ).1 hmem), ← hAct' ψ hmem, hadj]
  obtain ⟨hg, hgE⟩ := (le_transfer m e B G H hDom hAct _ ψ).1 ⟨hψ, hHψ⟩
  by_cases hψ0 : ψ = 0
  · refine ⟨hψ, ?_, fun h => absurd hψ0 h⟩
    rw [hHψ, hψ0, smul_zero, smul_zero]
  · have hc := le_closure_eig m e B hMass hCharge hField
      (cyclotronOscillator m e B hMass hCharge hField) _ _ hg hgE
    obtain ⟨i, hi⟩ : ∃ i, (landauPlanarBasis m e B hMass hCharge hField
        (cyclotronOscillator m e B hMass hCharge hField)).repr (G.symm ψ) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hψ0
      have h0 : (landauPlanarBasis m e B hMass hCharge hField
          (cyclotronOscillator m e B hMass hCharge hField)).repr (G.symm ψ) = 0 :=
        lp.ext (funext hall)
      rw [LinearIsometryEquiv.map_eq_zero_iff, LinearIsometryEquiv.map_eq_zero_iff] at h0
      exact h0
    have hlev : starRingEnd ℂ E = landauLevel m e B i.1 := by
      have h := (mul_eq_zero.1 (hc i)).resolve_right hi
      rw [sub_eq_zero] at h
      exact h.symm
    have hE : E = landauLevel m e B i.1 := by
      rw [← Complex.conj_conj E, hlev, Complex.conj_ofReal]
    refine ⟨hψ, by rw [hHψ, hlev, hE], fun _ => ⟨i.1, hE, fun Q' => ?_⟩⟩
    rw [← landauGaugeHamiltonian_levelEigenspace m e B hMass hCharge hField Q' G H hDom hAct i.1,
      le_mem_eig]
    exact ⟨hψ, by rw [hHψ, hlev]⟩

end Landau

end Coelestis.AdvancedQuantum
