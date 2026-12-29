import Coelestis.AdvancedQuantum.LandauTorusSelfAdjoint

/-!
# QA-19 · Essential self-adjointness and spectral projections of the torus Landau Hamiltonian

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux
`e B Lx Ly = 2π ħ N`, the differential Landau Hamiltonian `H₀`, taken on the classes in
`L²((0, Lx] × (0, Ly])` of the smooth magnetic-periodic functions, is essentially self-adjoint.
Its closure is therefore its only self-adjoint extension; it equals the closure of the operator
diagonal in *any* Hilbert basis of `L²(cell)` made of level states (so the round-8 Hamiltonian does
not depend on the chosen basis); its spectrum is `{ħω_c(n + 1/2) : n ∈ ℕ}`. The level-`n`
spectral projections `Pₙ` are bounded orthogonal projections onto the level-`n` eigenspaces, mutually
orthogonal, with `∑ₙ Pₙ f = f` for every `f` and `H f = ∑ₙ ħω_c(n + 1/2) Pₙ f` on the domain.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, integer flux
(explicit `hFlux`), boundary conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`).

**Proof sketch.** Let `H` be a self-adjoint operator from QA-19.58 and `D ⊆ L²(cell)` the classes of
smooth magnetic-periodic functions. QA-19.58 puts `D` in the domain of `H` with `H [ψ] = [Hψ]`, so
`H₀ := H|_D` is the differential operator on `D`; it is symmetric as a restriction of `H`. For any
Hilbert basis `b` of level states, the diagonal operator `T_b` on `span b` lies below `H₀` (level
states are smooth magnetic-periodic eigenfunctions), and `T_b` is essentially self-adjoint
(`diagonalOperator_isEssentiallySelfAdjoint`). Uniqueness of self-adjoint extensions of an
essentially self-adjoint operator (Physlib) gives `H = closure T_b`, and
`closure T_b ≤ closure H₀ ≤ H` gives `closure H₀ = closure T_b = H`. Domain and action in every such
basis are then `LandauClosureSpectrum`'s diagonal-closure lemmas. For the projections, take the
basis `b` of QA-19.58 and `Pₙ f = ∑_j ⟨b_(n,j), f⟩ b_(n,j)`; the sums over `n` regroup the Hilbert
basis expansions of `f` and `H f` by level (`HasSum.prod_fiberwise`), and QA-19.58's eigenspace
clause identifies the range of `Pₙ`.

**Not covered.** A projection-valued measure on Borel sets of `ℝ` and the functional calculus;
other gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter LinearPMap
open scoped ContDiff Real ComplexConjugate InnerProductSpace
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

noncomputable section

/-- Classes in `L²(cell)` of smooth magnetic-periodic functions. -/
private def luCore (e B Lx Ly : ℝ) :
    Submodule ℂ (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))) where
  carrier := {f | ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) ∧
    magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
    (f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
      fun p => ψ p.1 p.2}
  add_mem' := by
    rintro f g ⟨ψ, hψ, hψx, hψy, hf⟩ ⟨φ, hφ, hφx, hφy, hg⟩
    refine ⟨ψ + φ, show ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2 + φ p.1 p.2) from hψ.add hφ,
      by rw [magneticTranslation_add, hψx, hφx], by rw [magneticTranslation_add, hψy, hφy], ?_⟩
    filter_upwards [Lp.coeFn_add f g, hf, hg] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_, ?_, ?_⟩
    · funext x y
      simp [magneticTranslation]
    · funext x y
      simp [magneticTranslation]
    · filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict
        (Ioc 0 Lx ×ˢ Ioc 0 Ly))] with p h1
      rw [h1]
      rfl
  smul_mem' := by
    rintro c f ⟨ψ, hψ, hψx, hψy, hf⟩
    refine ⟨c • ψ, show ContDiff ℝ ∞ (fun p : ℝ × ℝ => c • ψ p.1 p.2) from hψ.const_smul c,
      by rw [magneticTranslation_smul, hψx], by rw [magneticTranslation_smul, hψy], ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hf] with p h1 h2
    rw [h1, Pi.smul_apply, h2]
    rfl

private lemma mem_luCore {e B Lx Ly : ℝ}
    {f : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))} :
    f ∈ luCore e B Lx Ly ↔ ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
      (f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
        fun p => ψ p.1 p.2 := Iff.rfl

private lemma lu_cov {m e B Lx Ly : ℝ} {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) :
    ContDiff ℝ ∞ (Function.uncurry ψ) ∧ magneticTranslation 0 e B Lx 0 ψ = ψ ∧
      magneticTranslation 0 e B 0 Ly ψ = ψ ∧
      magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ := by
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hψ
  exact ⟨(mem_landauLevelSpace.1 hlev).1, by simpa using hcov (Lx, 0) (by simp),
    by simpa using hcov (0, Ly) (by simp), (mem_landauLevelSpace.1 hlev).2⟩

/-- The differential operator on the smooth magnetic-periodic classes, built from a self-adjoint
`H` that acts as the differential Hamiltonian on them: its closure is `H` and equals the closure of
the diagonal operator of every Hilbert basis of level states. -/
private lemma lu_core {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    (H : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
      Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
    (hSA : IsSelfAdjoint H)
    (hsm : ∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H.domain), H ⟨_, hd⟩ = hHψ.toLp _) :
    ∃ H₀ : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
      (∀ f, f ∈ H₀.domain ↔ f ∈ luCore e B Lx Ly) ∧
      (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H₀.domain), H₀ ⟨_, hd⟩ = hHψ.toLp _) ∧
      H₀ ≤ H ∧ H₀.closure = H ∧
      ∀ b : HilbertBasis (ℕ × Fin N) ℂ
          (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
        (∀ i : ℕ × Fin N, ∃ ψ ∈
          landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
          (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
            fun p => ψ p.1 p.2) →
        H₀.closure = (diagonalOperator b (fun i => landauLevel m e B i.1)).closure := by
  set lam : ℕ × Fin N → ℝ := fun i => landauLevel m e B i.1 with hlam
  have hcoreLe : luCore e B Lx Ly ≤ H.domain := by
    intro f hf
    obtain ⟨ψ, hψ, hx, hy, hfψ⟩ := mem_luCore.1 hf
    obtain ⟨hm, -, hd, -⟩ := hsm ψ hψ hx hy
    rwa [show f = hm.toLp _ from Lp.ext (hfψ.trans hm.coeFn_toLp.symm)]
  set H₀ := H.domRestrict (luCore e B Lx Ly) with hH₀
  have hdom : ∀ f, f ∈ H₀.domain ↔ f ∈ luCore e B Lx Ly := fun f =>
    ⟨fun h => (Submodule.mem_inf.1 h).1, fun h => Submodule.mem_inf.2 ⟨h, hcoreLe h⟩⟩
  have hact : ∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
      magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
      ∃ (hψ : MemLp (Function.uncurry ψ) 2
          ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
        (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
          ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
        (hd : hψ.toLp _ ∈ H₀.domain), H₀ ⟨_, hd⟩ = hHψ.toLp _ := by
    intro ψ hψ hx hy
    obtain ⟨hm, hHm, hd, heq⟩ := hsm ψ hψ hx hy
    refine ⟨hm, hHm, Submodule.mem_inf.2 ⟨mem_luCore.2 ⟨ψ, hψ, hx, hy, hm.coeFn_toLp⟩, hd⟩, ?_⟩
    rw [← heq]
    exact LinearPMap.domRestrict_apply rfl
  have hle : H₀ ≤ H := LinearPMap.domRestrict_le
  -- the diagonal operator of any Hilbert basis of level states lies below `H₀`
  have hdiag : ∀ b : HilbertBasis (ℕ × Fin N) ℂ
      (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
      (∀ i : ℕ × Fin N, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
        (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) → diagonalOperator b lam ≤ H₀ := by
    intro b hb
    apply LinearPMap.le_of_eqLocus_ge
    change Submodule.span ℂ (Set.range b) ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨φ, hφ, hae⟩ := hb i
    obtain ⟨hs, hx, hy, hH⟩ := lu_cov hφ
    obtain ⟨hm, hHm, hd, heq⟩ := hact φ hs hx hy
    have hbi : b i = hm.toLp _ := Lp.ext (hae.trans hm.coeFn_toLp.symm)
    have hbd : b i ∈ H₀.domain := hbi ▸ hd
    refine ⟨Submodule.subset_span ⟨i, rfl⟩, hbd, ?_⟩
    have e2 : H₀ ⟨b i, hbd⟩ = (lam i : ℂ) • b i := by
      rw [show (⟨b i, hbd⟩ : H₀.domain) = ⟨_, hd⟩ from Subtype.ext hbi, heq]
      refine Lp.ext ?_
      filter_upwards [hHm.coeFn_toLp, Lp.coeFn_smul (lam i : ℂ) (b i), hae] with p h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, hH]
      rfl
    rw [e2]
    exact diagonalOperator_apply_basis b lam i
  have hcl8 : H.IsClosable := hSA.isClosed.isClosable
  have hclos : ∀ b : HilbertBasis (ℕ × Fin N) ℂ
      (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
      (∀ i : ℕ × Fin N, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
        (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) →
      H₀.closure = H ∧ H₀.closure = (diagonalOperator b lam).closure := by
    intro b hb
    have hT := diagonalOperator_isEssentiallySelfAdjoint b lam
    have hTH₀ := hdiag b hb
    have h8 : H = (diagonalOperator b lam).closure :=
      LinearPMap.IsEssentiallySelfAdjoint.unique_self_adjoint_extension hT (hTH₀.trans hle) hSA
    have h1 : (diagonalOperator b lam).closure ≤ H₀.closure :=
      (hcl8.leIsClosable hle).closure_mono hTH₀
    have h2 : H₀.closure ≤ H := by
      have := hcl8.closure_mono hle
      rwa [LinearPMap.IsClosed.closure_eq hSA.isClosed] at this
    have hc : H₀.closure = (diagonalOperator b lam).closure :=
      le_antisymm (h2.trans h8.le) h1
    exact ⟨hc.trans h8.symm, hc⟩
  obtain ⟨b, hb⟩ := landau_torus_hilbertBasis_cellL2 hMass hCharge hField hLx hLy hFlux
  exact ⟨H₀, hdom, hact, hle, (hclos b hb).1, fun b' hb' => (hclos b' hb').2⟩

/-- **Essential self-adjointness of the torus Landau Hamiltonian.** For `m, e, B, Lx, Ly > 0` and
integer flux `e B Lx Ly = 2π ħ N`, let `H₀` be the differential magnetic Hamiltonian on the classes
in `L²((0, Lx] × (0, Ly])` of the smooth magnetic-periodic functions (domain and action are the
first two clauses, which determine `H₀`). Then `H₀` is symmetric and essentially self-adjoint:
its closure is self-adjoint and is the only self-adjoint extension of `H₀`. For every Hilbert basis
`b` of `L²(cell)` whose vector `b (n, j)` is a level-`n` state, the closure equals the closure of
the operator diagonal in `b` with eigenvalues `ħω_c(n + 1/2)`, so its domain is
`{f : (ħω_c(n + 1/2) ⟨b_(n,j), f⟩) ∈ ℓ²}` and it acts diagonally in `b`. Its spectrum is
`{ħω_c(n + 1/2) : n ∈ ℕ}`. -/
theorem landau_torus_hamiltonian_essentiallySelfAdjoint {m e B Lx Ly : ℝ} {N : ℕ}
    (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ H₀ : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
      (∀ f, f ∈ H₀.domain ↔ ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) ∧
        magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
        (f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) ∧
      (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H₀.domain), H₀ ⟨_, hd⟩ = hHψ.toLp _) ∧
      (∀ f g : H₀.domain, ⟪H₀ f, (g : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (Ioc 0 Lx ×ˢ Ioc 0 Ly)))⟫_ℂ = ⟪(f : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (Ioc 0 Lx ×ˢ Ioc 0 Ly))), H₀ g⟫_ℂ) ∧
      IsSelfAdjoint H₀.closure ∧
      (∀ H' : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
        H₀ ≤ H' → IsSelfAdjoint H' → H' = H₀.closure) ∧
      (∀ b : HilbertBasis (ℕ × Fin N) ℂ
          (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
        (∀ i : ℕ × Fin N, ∃ ψ ∈
          landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
          (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
            fun p => ψ p.1 p.2) →
        H₀.closure = (diagonalOperator b (fun i => landauLevel m e B i.1)).closure ∧
        (∀ f, f ∈ H₀.closure.domain ↔
          Memℓp (fun i : ℕ × Fin N => (landauLevel m e B i.1 : ℂ) * b.repr f i) 2) ∧
        ∀ (f : H₀.closure.domain) (i : ℕ × Fin N),
          b.repr (H₀.closure f) i = (landauLevel m e B i.1 : ℂ) * b.repr f i) ∧
      pmapSpectrum H₀.closure = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) := by
  obtain ⟨-, -, H, hSA, -, -, hsm, hspec, -⟩ :=
    landau_torus_selfAdjoint_hamiltonian hMass hCharge hField hLx hLy hFlux
  obtain ⟨H₀, hdom, hact, hle, hH, hclos⟩ :=
    lu_core hMass hCharge hField hLx hLy hFlux H hSA hsm
  have hESA : IsSelfAdjoint H₀.closure := hH ▸ hSA
  refine ⟨H₀, fun f => hdom f, hact,
    (LinearPMap.IsSelfAdjoint.isSymmetric hSA).of_le hle, hESA,
    fun H' hle' hSA' =>
      LinearPMap.IsEssentiallySelfAdjoint.unique_self_adjoint_extension hESA hle' hSA',
    fun b hb => ?_, hH ▸ hspec⟩
  have hc := hclos b hb
  refine ⟨hc, ?_⟩
  rw [hc]
  exact ⟨diagonalOperator_closure_domain b _, diagonalOperator_closure_repr b _⟩

/-- **Spectral projections of the torus Landau Hamiltonian.** With `H₀` the differential magnetic
Hamiltonian on the smooth magnetic-periodic classes in `L²((0, Lx] × (0, Ly])` (as in
`landau_torus_hamiltonian_essentiallySelfAdjoint`) and `H = closure H₀`, there are bounded
operators `Pₙ` (`n ∈ ℕ`) that are orthogonal projections (`Pₙ² = Pₙ`, `Pₙ` symmetric), mutually
orthogonal (`Pₙ Pₙ' = 0` for `n ≠ n'`), whose fixed vectors are exactly the
`ħω_c(n + 1/2)`-eigenvectors of `H`, with `∑ₙ Pₙ f = f` for every `f` and
`H f = ∑ₙ ħω_c(n + 1/2) Pₙ f` for every `f` in the domain of `H`. -/
theorem landau_torus_spectral_projections {m e B Lx Ly : ℝ} {N : ℕ}
    (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ H₀ : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
      (∀ f, f ∈ H₀.domain ↔ ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) ∧
        magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
        (f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) ∧
      (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H₀.domain), H₀ ⟨_, hd⟩ = hHψ.toLp _) ∧
      IsSelfAdjoint H₀.closure ∧
      ∃ P : ℕ → Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →L[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
        (∀ n f, P n (P n f) = P n f) ∧
        (∀ n f g, ⟪P n f, g⟫_ℂ = ⟪f, P n g⟫_ℂ) ∧
        (∀ n n', n ≠ n' → ∀ f, P n (P n' f) = 0) ∧
        (∀ n f, P n f = f ↔
          ∃ h : f ∈ H₀.closure.domain, H₀.closure ⟨f, h⟩ = (landauLevel m e B n : ℂ) • f) ∧
        (∀ f, HasSum (fun n => P n f) f) ∧
        ∀ f : H₀.closure.domain,
          HasSum (fun n => (landauLevel m e B n : ℂ) • P n f) (H₀.closure f) := by
  obtain ⟨b, -, H, hSA, -, hrepr, hsm, -, heig⟩ :=
    landau_torus_selfAdjoint_hamiltonian hMass hCharge hField hLx hLy hFlux
  obtain ⟨H₀, hdom, hact, -, hH, -⟩ :=
    lu_core hMass hCharge hField hLx hLy hFlux H hSA hsm
  refine ⟨H₀, fun f => hdom f, hact, hH ▸ hSA, ?_⟩
  rw [hH]
  set P : ℕ → Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →L[ℂ]
      Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) :=
    fun n => ∑ j : Fin N, (innerSL ℂ (b (n, j))).smulRight (b (n, j)) with hPdef
  have hP : ∀ n f, P n f = ∑ j : Fin N, ⟪b (n, j), f⟫_ℂ • b (n, j) := by
    intro n f
    simp [hPdef, innerSL_apply_apply]
  have hon : ∀ n, Orthonormal ℂ (fun j : Fin N => b (n, j)) := fun n =>
    b.orthonormal.comp _ (fun j j' h => (Prod.mk.inj h).2)
  have hin : ∀ n f j, ⟪b (n, j), P n f⟫_ℂ = ⟪b (n, j), f⟫_ℂ := by
    intro n f j
    rw [hP]
    exact (hon n).inner_right_fintype _ j
  have hoff : ∀ n n', n ≠ n' → ∀ f j, ⟪b (n, j), P n' f⟫_ℂ = 0 := by
    intro n n' hn f j
    rw [hP, inner_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [inner_smul_right, b.orthonormal.2 (fun h => hn (Prod.mk.inj h).1), mul_zero]
  have hfib : ∀ f n, HasSum (fun j : Fin N => b.repr f (n, j) • b (n, j)) (P n f) := by
    intro f n
    rw [hP]
    simp only [HilbertBasis.repr_apply_apply]
    exact hasSum_fintype _
  refine ⟨P, fun n f => ?_, fun n f g => ?_, fun n n' hn f => ?_, fun n f => ?_,
    fun f => (b.hasSum_repr f).prod_fiberwise (hfib f), fun f => ?_⟩
  · rw [hP n (P n f)]
    simp only [hin]
    exact (hP n f).symm
  · rw [hP, hP, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  · rw [hP]
    simp [hoff n n' hn]
  · rw [heig n f]
    constructor
    · intro h
      rw [← h, hP]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨j', rfl⟩ := hg
        rw [hP]
        simp [orthonormal_iff_ite.mp (hon n)]
      | zero => simp
      | add g g' _ _ h h' => rw [_root_.map_add, h, h']
      | smul c g _ h => rw [_root_.map_smul, h]
  · refine (b.hasSum_repr (H f)).prod_fiberwise fun n => ?_
    have h := (hfib f n).const_smul (landauLevel m e B n : ℂ)
    convert h using 1
    funext j
    rw [hrepr f (n, j), mul_smul]
