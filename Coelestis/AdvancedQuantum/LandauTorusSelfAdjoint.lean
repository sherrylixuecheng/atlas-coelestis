import Coelestis.AdvancedQuantum.LandauTorusCellL2Basis
import Coelestis.AdvancedQuantum.LandauTorusCellSpectrum
import Coelestis.AdvancedQuantum.LandauTorusDegeneracy
import Coelestis.AdvancedQuantum.LandauClosureSpectrum

/-!
# QA-19 · The self-adjoint Landau Hamiltonian on the magnetic torus cell

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux
`e B Lx Ly = 2π ħ N`, the Landau Hamiltonian is a self-adjoint operator on `L²` of the cell
`(0, Lx] × (0, Ly]`. Its spectrum is exactly `{ħω_c(n + 1/2) : n ∈ ℕ}`, and each level is an
eigenvalue of multiplicity `N`, with eigenspace spanned by `N` orthonormal torus level states.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, integer flux
(explicit hypothesis `hFlux`), boundary conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`). The
level spaces are the smooth spaces `landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`.

**Results.**
* `landau_torus_hilbertBasis_cellL2`: a Hilbert basis `b` of `L²(cell)` indexed by `ℕ × Fin N`
  whose vector `b (n, j)` is (the class of) a state of level `n`.
* `landau_torus_selfAdjoint_hamiltonian`: for such a basis, an operator `H` on `L²(cell)` that is
  self-adjoint, has domain `{f : (ħω_c(n + 1/2) ⟨b_(n,j), f⟩) ∈ ℓ²}` and acts diagonally there;
  for every smooth magnetic-periodic `ψ` the class of `ψ` lies in the domain and `H [ψ]` is the
  class of the differential magnetic Hamiltonian `[Hψ]`; its spectrum (`pmapSpectrum`, Hilbert6)
  is `{ħω_c(n + 1/2)}`; and the `ħω_c(n + 1/2)`-eigenspace is the span of `b (n, 0), …, b (n, N−1)`.

**Proof sketch.** (1) The class map `V_n → L²(cell)` is injective: a level state vanishing a.e.
on the cell vanishes on the open cell (continuity), hence on the closed cell, hence everywhere
(the two boundary conditions reduce every point to the closed cell, `cov_period`, `cov_shift`).
So its image `W_n` has dimension `N` (QA-19.44); take an orthonormal basis of `W_n`. Images of
different levels are orthogonal (QA-19.52), and the union spans a dense subspace (QA-19.56); this
gives the Hilbert basis. (2) `H` is the closure of the diagonal operator with eigenvalues
`ħω_c(n + 1/2)` on that basis; self-adjointness, domain, action and spectrum are the general
diagonal-operator results of `LandauClosureSpectrum` (reused, not reproved), with the Landau levels
closed in `ℂ`. (3) For smooth magnetic-periodic `ψ`, symmetry of `H` on the cell (QA-19.51) gives
`⟨b_i, [Hψ]⟩ = ħω_c(n_i + 1/2) ⟨b_i, [ψ]⟩`, which puts `[ψ]` in the closure's domain with image
`[Hψ]`. Eigenspaces: coordinates outside level `n` vanish because the levels are distinct.

**Not covered.** Uniqueness of the self-adjoint extension beyond the smooth magnetic-periodic
functions (the operator is fixed here by its values on them, which are dense); spectral
projections as an operator-valued measure; other gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter LinearPMap
open scoped ContDiff Real ComplexConjugate InnerProductSpace
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

noncomputable section

/-! ## The class map of a level into `L²(cell)` -/

private lemma ls_restrict (Lx Ly : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly) =
      (volume : Measure (ℝ × ℝ)).restrict (ParticlePhysics.torusCell Lx Ly) := by
  rw [ParticlePhysics.torusCell, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict, Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := Lx)),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := Ly))]

private lemma ls_memLp {Lx Ly : ℝ} {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) := by
  rw [ls_restrict]
  exact ParticlePhysics.memLp_cell hf

private lemma ls_inner {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ p, conj (f p) * g p ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h1 h2
  rw [RCLike.inner_apply', h1, h2]

private lemma ls_cov {m e B Lx Ly : ℝ} {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) :
    ContDiff ℝ ∞ (Function.uncurry ψ) ∧ magneticTranslation 0 e B Lx 0 ψ = ψ ∧
      magneticTranslation 0 e B 0 Ly ψ = ψ ∧
      magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ := by
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hψ
  exact ⟨(mem_landauLevelSpace.1 hlev).1, by simpa using hcov (Lx, 0) (by simp),
    by simpa using hcov (0, Ly) (by simp), (mem_landauLevelSpace.1 hlev).2⟩

/-- A continuous magnetic-periodic function vanishing a.e. on the cell vanishes. -/
private lemma ls_zero_ext {e B Lx Ly : ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {ψ : ℝ → ℝ → ℂ}
    (hc : Continuous (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (h0 : Function.uncurry ψ =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)] 0) :
    ψ = 0 := by
  have hU : IsOpen (Ioo 0 Lx ×ˢ Ioo 0 Ly : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_Ioo
  have hEq : EqOn (Function.uncurry ψ) 0 (Ioo 0 Lx ×ˢ Ioo 0 Ly) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
      (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self) h0) hU hc.continuousOn
      continuousOn_const
  have hcl := hEq.closure hc continuous_const
  rw [closure_prod_eq, closure_Ioo hLx.ne, closure_Ioo hLy.ne] at hcl
  have hy : ∀ x, Function.Periodic (ψ x) Ly := fun x t => cov_period hTy x t
  have hx : Function.Periodic (fun x => ∀ t ∈ Icc 0 Ly, ψ x t = 0) Lx := by
    intro x
    have hs : ∀ t, ψ (x + Lx) t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ x t := by
      intro t
      have h := cov_shift hLy hFlux hTx (x + Lx) t
      rwa [add_sub_cancel_right] at h
    apply propext
    constructor
    · intro h t ht
      have h' := h t ht
      rw [hs, mul_eq_zero] at h'
      exact h'.resolve_left (Complex.exp_ne_zero _)
    · intro h t ht
      rw [hs, h t ht, mul_zero]
  funext x t
  have hxm := toIcoMod_mem_Ico hLx 0 x
  have htm := toIcoMod_mem_Ico hLy 0 t
  rw [zero_add] at hxm htm
  have h1 : ∀ t ∈ Icc 0 Ly, ψ x t = 0 := by
    have hper := hx.sub_zsmul_eq (x := x) (toIcoDiv hLx 0 x)
    simp only [self_sub_toIcoDiv_zsmul] at hper
    rw [← hper]
    intro t ht
    exact hcl (show (toIcoMod hLx 0 x, t) ∈ Icc 0 Lx ×ˢ Icc 0 Ly from
      ⟨Ico_subset_Icc_self hxm, ht⟩)
  rw [← (hy x).sub_zsmul_eq (toIcoDiv hLy 0 t), self_sub_toIcoDiv_zsmul]
  exact h1 _ (Ico_subset_Icc_self htm)

/-- Integer flux with positive data forces `N > 0`. -/
private lemma ls_flux_pos {e B Lx Ly : ℝ} {N : ℕ} (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exfalso
    rw [h, Nat.cast_zero, mul_zero] at hFlux
    have : 0 < e * B * (Lx * Ly) := by positivity
    linarith
  · exact h

/-- The `L²(cell)` class of a level state, as a linear map on the level space. -/
private def lsClass (m e B Lx Ly : ℝ) (n : ℕ) :
    landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n →ₗ[ℂ]
      Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) where
  toFun ψ := (ls_memLp (ls_cov ψ.2).1.continuous).toLp _
  map_add' ψ φ := by
    rw [← MemLp.toLp_add]
    rfl
  map_smul' c ψ := by
    rw [← MemLp.toLp_const_smul]
    rfl

private lemma lsClass_ae (m e B Lx Ly : ℝ) (n : ℕ)
    (ψ : landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) :
    (lsClass m e B Lx Ly n ψ : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict
      (Ioc 0 Lx ×ˢ Ioc 0 Ly)] Function.uncurry (ψ : ℝ → ℝ → ℂ) :=
  (ls_memLp (ls_cov ψ.2).1.continuous).coeFn_toLp

private lemma lsClass_injective {m e B Lx Ly : ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Function.Injective (lsClass m e B Lx Ly n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ hψ
  obtain ⟨hs, hTx, hTy, -⟩ := ls_cov ψ.2
  refine Subtype.ext (ls_zero_ext hLx hLy hFlux hs.continuous hTx hTy ?_)
  have h0 := (Lp.eq_zero_iff_ae_eq_zero).1 hψ
  filter_upwards [h0, lsClass_ae m e B Lx Ly n ψ] with p h1 h2
  rw [← h2, h1]

/-- Classes of states of different levels are orthogonal in `L²(cell)` (QA-19.52). -/
private lemma lsClass_orth {m e B Lx Ly : ℝ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) {n n' : ℕ} (hnn : n ≠ n')
    {g g' : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))}
    (hg : g ∈ LinearMap.range (lsClass m e B Lx Ly n))
    (hg' : g' ∈ LinearMap.range (lsClass m e B Lx Ly n')) : ⟪g, g'⟫_ℂ = 0 := by
  obtain ⟨ψ, rfl⟩ := hg
  obtain ⟨φ, rfl⟩ := hg'
  rw [show lsClass m e B Lx Ly n ψ = (ls_memLp (ls_cov ψ.2).1.continuous).toLp _ from rfl,
    show lsClass m e B Lx Ly n' φ = (ls_memLp (ls_cov φ.2).1.continuous).toLp _ from rfl, ls_inner]
  exact landau_torus_levels_orthogonal hMass hCharge hField hLx hLy hnn ψ.2 φ.2

/-! ## The Hilbert basis -/

/-- **A Hilbert basis of `L²(cell)` made of torus Landau level states.** For `m, e, B, Lx, Ly > 0`
and integer flux `e B Lx Ly = 2π ħ N`, there is a Hilbert basis `b` of `L²((0, Lx] × (0, Ly])`
indexed by `ℕ × Fin N` such that each `b (n, j)` is the class of a smooth magnetic-periodic state
of Landau level `n`. -/
theorem landau_torus_hilbertBasis_cellL2 {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ b : HilbertBasis (ℕ × Fin N) ℂ
        (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
      ∀ i : ℕ × Fin N, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
        (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2 := by
  set μ := (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly) with hμ
  set W := fun n : ℕ => LinearMap.range (lsClass m e B Lx Ly n) with hWdef
  have hW : ∀ n, Module.finrank ℂ (W n) = N := fun n => by
    rw [hWdef, LinearMap.finrank_range_of_inj (lsClass_injective hLx hLy hFlux n)]
    exact landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n
  have hNpos : 0 < N := ls_flux_pos hCharge hField hLx hLy hFlux
  have hfin : ∀ n, FiniteDimensional ℂ (W n) := fun n =>
    Module.finite_of_finrank_pos (by rw [hW n]; exact hNpos)
  have hONB : ∀ n, ∃ v : Fin N → Lp ℂ 2 μ, Orthonormal ℂ v ∧ ∀ j, v j ∈ W n := by
    intro n
    have := hfin n
    let s := (stdOrthonormalBasis ℂ (W n)).reindex (finCongr (hW n))
    exact ⟨(W n).subtypeₗᵢ ∘ s, s.orthonormal.comp_linearIsometry _, fun j => (s j).2⟩
  choose v hv hvW using hONB
  have hspan : ∀ n, Submodule.span ℂ (Set.range (v n)) = W n := by
    intro n
    have := hfin n
    have hle : Submodule.span ℂ (Set.range (v n)) ≤ W n :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hvW n j)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card (hv n).linearIndependent, Fintype.card_fin, hW n]
  set u : ℕ × Fin N → Lp ℂ 2 μ := fun i => v i.1 i.2 with hu
  have hmemW : ∀ i, u i ∈ W i.1 := fun i => hvW i.1 i.2
  have hortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    rintro ⟨n, j⟩ ⟨n', j'⟩
    by_cases hn : n = n'
    · subst hn
      have h := (orthonormal_iff_ite.1 (hv n)) j j'
      simp only [hu, h, Prod.mk.injEq, true_and]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hn]))]
      exact lsClass_orth hMass hCharge hField hLx hLy hn (hmemW (n, j)) (hmemW (n', j'))
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range u)).topologicalClosure := by
    rw [← landau_torus_levels_dense_cellL2 hMass hCharge hField hLx hLy hFlux]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro g ⟨n, ψ, hψ, hg⟩
    have hgc : g = lsClass m e B Lx Ly n ⟨ψ, hψ⟩ :=
      Lp.ext (hg.trans (lsClass_ae m e B Lx Ly n ⟨ψ, hψ⟩).symm)
    have hgW : g ∈ W n := hgc ▸ LinearMap.mem_range_self _ _
    rw [← hspan n] at hgW
    refine Submodule.span_mono ?_ hgW
    rintro _ ⟨j, rfl⟩
    exact ⟨(n, j), rfl⟩
  refine ⟨HilbertBasis.mk hortho hdense, fun i => ?_⟩
  rw [HilbertBasis.coe_mk]
  obtain ⟨ψ, hψ⟩ := hmemW i
  exact ⟨ψ, ψ.2, by rw [← hψ]; exact lsClass_ae m e B Lx Ly i.1 ψ⟩

/-! ## The self-adjoint Hamiltonian -/

private lemma ls_level_injective {m e B : ℝ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) {n n' : ℕ} (h : (landauLevel m e B n : ℂ) = landauLevel m e B n') :
    n = n' := by
  have hω : 0 < (ℏ : ℝ) * cyclotronFrequency m e B := by
    have := ℏ_pos
    unfold cyclotronFrequency
    positivity
  have h' : landauLevel m e B n = landauLevel m e B n' := by exact_mod_cast h
  unfold landauLevel at h'
  have : (n : ℝ) = n' := by
    have := mul_left_cancel₀ hω.ne' h'
    linarith
  exact_mod_cast this

/-- **The self-adjoint Landau Hamiltonian on the magnetic torus cell.** For `m, e, B, Lx, Ly > 0`
and integer flux `e B Lx Ly = 2π ħ N`, there are a Hilbert basis `b` of `L²((0, Lx] × (0, Ly])`
whose vector `b (n, j)` is a level-`n` torus state and an operator `H` on `L²(cell)` such that:
`H` is self-adjoint; `f` is in its domain iff `(ħω_c(n + 1/2) ⟨b_(n,j), f⟩)_(n,j)` is square
summable, and then `⟨b_(n,j), H f⟩ = ħω_c(n + 1/2) ⟨b_(n,j), f⟩`; every smooth magnetic-periodic
`ψ` has its class in the domain, with `H [ψ] = [H_diff ψ]` (the differential magnetic
Hamiltonian); the spectrum of `H` is `{ħω_c(n + 1/2) : n ∈ ℕ}`; and the `ħω_c(n + 1/2)`-eigenspace
of `H` is the span of the `N` orthonormal vectors `b (n, j)`. -/
theorem landau_torus_selfAdjoint_hamiltonian {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ b : HilbertBasis (ℕ × Fin N) ℂ
        (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
      (∀ i : ℕ × Fin N, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
        (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) ∧
      ∃ H : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
        IsSelfAdjoint H ∧
        (∀ f, f ∈ H.domain ↔
          Memℓp (fun i : ℕ × Fin N => (landauLevel m e B i.1 : ℂ) * b.repr f i) 2) ∧
        (∀ (f : H.domain) (i : ℕ × Fin N),
          b.repr (H f) i = (landauLevel m e B i.1 : ℂ) * b.repr f i) ∧
        (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H.domain), H ⟨_, hd⟩ = hHψ.toLp _) ∧
        pmapSpectrum H = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) ∧
        ∀ (n : ℕ) (f : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
          (∃ h : f ∈ H.domain, H ⟨f, h⟩ = (landauLevel m e B n : ℂ) • f) ↔
            f ∈ Submodule.span ℂ (Set.range fun j : Fin N => b (n, j)) := by
  have hNpos : 0 < N := ls_flux_pos hCharge hField hLx hLy hFlux
  obtain ⟨b, hb⟩ := landau_torus_hilbertBasis_cellL2 hMass hCharge hField hLx hLy hFlux
  set lam : ℕ × Fin N → ℝ := fun i => landauLevel m e B i.1 with hlam
  -- each basis vector as the class of its level state
  have hbc : ∀ i, ∃ φ : ℝ → ℝ → ℂ, ∃ hφ : φ ∈ landauCovariantLevelSpace 0 m e B
      ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
      b i = (ls_memLp (ls_cov hφ).1.continuous).toLp (Function.uncurry φ) := by
    intro i
    obtain ⟨φ, hφ, hae⟩ := hb i
    exact ⟨φ, hφ, Lp.ext (hae.trans (MemLp.coeFn_toLp _).symm)⟩
  refine ⟨b, hb, (diagonalOperator b lam).closure, ?_, fun f => ?_, fun f i => ?_, ?_, ?_, ?_⟩
  · exact diagonalOperator_isEssentiallySelfAdjoint b lam
  · exact diagonalOperator_closure_domain b lam f
  · exact diagonalOperator_closure_repr b lam f i
  · -- agreement with the differential Hamiltonian on smooth magnetic-periodic functions
    intro ψ hψ hTx hTy
    have hHc : Continuous (Function.uncurry (magneticHamiltonian 0 m e B ψ)) :=
      ((contDiff_kineticX (contDiff_kineticX (α := 0) (e := e) (B := B) hψ)).continuous.add
        (contDiff_kineticY (contDiff_kineticY (α := 0) (e := e) (B := B) hψ)).continuous).div_const _
    have hm : MemLp (Function.uncurry ψ) 2
        ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) := ls_memLp hψ.continuous
    have hHm : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
        ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) := ls_memLp hHc
    obtain ⟨hd, hHd⟩ := diagonalOperator_closure_mem_domain b lam (hm.toLp _) (hHm.toLp _)
      (fun i => by
        obtain ⟨φ, hφ, hbi⟩ := hbc i
        obtain ⟨hφs, hφx, hφy, hφH⟩ := ls_cov hφ
        rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hbi, ls_inner, ls_inner]
        have hsym := landau_torus_hamiltonian_symmetric (m := m) hLx hLy hφs hψ hφx hφy hTx hTy
        change ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (φ p.1 p.2) *
            magneticHamiltonian 0 m e B ψ p.1 p.2 = _
        rw [hsym, hφH, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, hlam]
        rw [mul_assoc]
        rfl)
    exact ⟨hm, hHm, hd, hHd⟩
  · rw [diagonalOperator_closure_pmapSpectrum]
    have hrange : (Set.range fun i : ℕ × Fin N => ((lam i : ℝ) : ℂ)) =
        Set.range fun n : ℕ => (landauLevel m e B n : ℂ) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(n, ⟨0, hNpos⟩), rfl⟩
    rw [hrange, (landauLevel_range_isClosed m e B hMass hCharge hField).closure_eq]
  · intro n f
    -- vectors of the span have no coordinates outside level `n`
    have hspan0 : ∀ g ∈ Submodule.span ℂ (Set.range fun j : Fin N => b (n, j)),
        ∀ i : ℕ × Fin N, i.1 ≠ n → b.repr g i = 0 := by
      intro g hg i hi
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨j, rfl⟩ := hg
        rw [HilbertBasis.repr_apply_apply]
        exact b.orthonormal.2 (fun h => hi (by rw [h]))
      | zero => simp
      | add g g' _ _ h h' => simp [h, h']
      | smul c g _ h => simp [h]
    constructor
    · rintro ⟨hf, hHf⟩
      have hzero : ∀ i : ℕ × Fin N, i.1 ≠ n → b.repr f i = 0 := by
        intro i hi
        have h1 := diagonalOperator_closure_repr b lam ⟨f, hf⟩ i
        rw [show (diagonalOperator b lam).closure ⟨f, hf⟩ = (landauLevel m e B n : ℂ) • f from hHf,
          _root_.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
        have hne : (landauLevel m e B n : ℂ) ≠ (lam i : ℂ) := fun h =>
          hi (ls_level_injective hMass hCharge hField h).symm
        have h2 : ((landauLevel m e B n : ℂ) - lam i) * b.repr f i = 0 := by
          rw [sub_mul, h1]
          simp
        exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
      have hsum : HasSum (fun i => b.repr f i • b i)
          (∑ j : Fin N, b.repr f (n, j) • b (n, j)) := by
        have h : HasSum (fun i => b.repr f i • b i)
            (∑ i ∈ Finset.univ.image (fun j : Fin N => (n, j)), b.repr f i • b i) :=
          hasSum_sum_of_ne_finset_zero (fun i hi => by
            have : i.1 ≠ n := fun h => hi (Finset.mem_image.2 ⟨i.2, Finset.mem_univ _,
              by rw [← h]⟩)
            simp [hzero i this])
        rwa [Finset.sum_image (fun j _ j' _ h => (Prod.mk.inj h).2)] at h
      rw [(b.hasSum_repr f).unique hsum]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro hf
      obtain ⟨hd, hHd⟩ := diagonalOperator_closure_mem_domain b lam f
        ((landauLevel m e B n : ℂ) • f) (fun i => by
          rw [_root_.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hi : i.1 = n
          · simp [hlam, hi]
          · simp [hspan0 f hf i hi])
      exact ⟨hd, hHd⟩

end

end Coelestis.AdvancedQuantum
