import Coelestis.AdvancedQuantum.LandauMagneticTranslation
import Coelestis.ParticlePhysics.AxialAnomalyTorusCellL2
import Coelestis.ParticlePhysics.AxialAnomalyTorusLandauBasis

/-!
# QA-19 · The Landau levels form a complete system in `L²` of the magnetic torus cell

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux, the torus
states of all Landau levels together are complete in `L²(cell)`: a square-integrable function on
the cell `(0, Lx] × (0, Ly]` whose pairing `∫_cell conj ψ · f` with every state `ψ` of every level
vanishes is zero almost everywhere; equivalently, the restrictions of the level states span a
dense subspace of `L²(cell)`. With QA-19.52 (orthogonality of different levels) and QA-19.44
(dimension `N` of each level), orthonormal bases of the level spaces, taken over all `n`, form an
orthonormal basis of `L²(cell)`.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, integer flux
`e B Lx Ly = 2π ħ N`, boundary conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`) for the
level states. The level spaces are `landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`.
The tested `f` is only assumed to be in `L²(cell)`; it needs no boundary condition (the cell is a
fundamental domain, so every `L²(cell)` class extends uniquely to a magnetic-periodic one).

**Proof sketch.** PP-10 (`AxialAnomalyTorusLandauBasis`, `AxialAnomalyTorusCellL2`) works with
`ħ = 1` and `K = eB`; here `K = eB/ħ`. (1) The PP-10 torus space `torusSmooth K Lx Ly` (smooth,
`ψ(x, y + Ly) = ψ`, `ψ(x + Lx, y) = e^{iK Lx y} ψ`) lies in the QA-46 covariant space: the Landau-
gauge translation `T_(Lx,0)` carries exactly the phase `e^{i(eB/ħ)Lx y}`, and `T_(0,Ly)` none.
(2) The ladder operators agree up to nonzero constants: `a_QA = −iħ s · a_PP`,
`a†_QA = iħ s · a†_PP` with `s = (2ħeB)^{−1/2}` (slice derivatives equal the Fréchet partials).
Hence a PP-10 lowest-level frame vector (`a_PP θ = 0`) has `a†a θ = 0`, so lies in QA level `0`,
and `(a†_PP)^ℓ θ` lies in QA level `ℓ` (QA-46 raising). So every PP-10 scalar Landau state
`e_{ℓ,j}` is a QA-19 level-`ℓ` torus state. (3) Given `f ∈ L²(cell)` orthogonal to all level
states, the spinor `(f, 0) ∈ L²(cell)²` is the image of some `z` in the completion of the smooth
torus spinors (`cellEmbedCompletion_surjective`); by isometry `z` is orthogonal to every Landau
spinor `(e_{ℓ,j}, 0)`, `(0, e_{ℓ,j})`, whose span is dense (`torusLandauSpinor_total`), so `z = 0`
and `f = 0` a.e. The cell `(0, Lx] × (0, Ly]` and PP-10's `[0, Lx] × [0, Ly]` differ by a null set.
(4) Density of the span follows from (3) by `Kᗮ = ⊥ ↔ closure K = ⊤`.

**Not covered.** The torus Hamiltonian as a self-adjoint operator on `L²(cell)`, its domain and
spectral projections. Other gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter
open scoped ContDiff Real ComplexConjugate InnerProductSpace

namespace Coelestis.AdvancedQuantum

noncomputable section

/-! ## The two cells -/

private lemma lb_restrict (Lx Ly : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly) =
      (volume : Measure (ℝ × ℝ)).restrict (ParticlePhysics.torusCell Lx Ly) := by
  rw [ParticlePhysics.torusCell, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict, Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := Lx)),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := Ly))]

/-! ## The PP-10 torus space inside the QA-46 covariant space -/

private lemma lb_partialX {u : ℝ → ℝ → ℂ} (hu : Differentiable ℝ (Function.uncurry u))
    (x y : ℝ) : partialX u x y = ParticlePhysics.partialX u x y :=
  (ParticlePhysics.hasDerivAt_partialX (hu (x, y))).deriv

private lemma lb_partialY {u : ℝ → ℝ → ℂ} (hu : Differentiable ℝ (Function.uncurry u))
    (x y : ℝ) : partialY u x y = ParticlePhysics.partialY u x y :=
  (ParticlePhysics.hasDerivAt_partialY (hu (x, y))).deriv

private lemma lb_lower (e B : ℝ) {u : ℝ → ℝ → ℂ} (hu : Differentiable ℝ (Function.uncurry u)) :
    ladderLower 0 e B u =
      ((ladderScale e B : ℂ) * (-(I * (ℏ : ℝ)))) • ParticlePhysics.landauLower (e * B / ℏ) u := by
  have hħ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ℏ_pos.ne'
  funext x y
  simp only [ladderLower, kineticX, kineticY, ParticlePhysics.landauLower, lb_partialX hu,
    lb_partialY hu, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma lb_raise (e B : ℝ) {u : ℝ → ℝ → ℂ} (hu : Differentiable ℝ (Function.uncurry u)) :
    ladderRaise 0 e B u =
      ((ladderScale e B : ℂ) * (I * (ℏ : ℝ))) • ParticlePhysics.landauRaise (e * B / ℏ) u := by
  have hħ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ℏ_pos.ne'
  funext x y
  simp only [ladderRaise, kineticX, kineticY, ParticlePhysics.landauRaise, lb_partialX hu,
    lb_partialY hu, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma lb_cov {e B Lx Ly : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : u ∈ ParticlePhysics.torusSmooth (e * B / ℏ) Lx Ly) :
    u ∈ magneticCovariantSpace 0 e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) := by
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · funext x y
    have h := hu.2.2 (x - Lx) y
    rw [sub_add_cancel] at h
    simp only [magneticTranslation, magneticPhase, Pi.smul_apply, one_smul, sub_zero, h]
    congr 1
    congr 1
    push_cast
    ring
  · funext x y
    have h := hu.2.1 x (y - Ly)
    rw [sub_add_cancel] at h
    simp only [magneticTranslation, magneticPhase, Pi.smul_apply, one_smul, sub_zero, ← h]
    simp

private lemma lb_scale_ne (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) :
    (ladderScale e B : ℂ) * (I * (ℏ : ℝ)) ≠ 0 := by
  have hs : 0 < ladderScale e B := by
    have := ℏ_pos
    unfold ladderScale
    positivity
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (mul_ne_zero I_ne_zero ?_)
  exact Complex.ofReal_ne_zero.2 ℏ_pos.ne'

/-- `(a†_PP)^ℓ θ` lies in QA level `ℓ` when `a_PP θ = 0`. -/
private lemma lb_level {m e B Lx Ly : ℝ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {θ : ParticlePhysics.torusSmooth (e * B / ℏ) Lx Ly}
    (hθ : ParticlePhysics.smoothLower (e * B / ℏ) Lx Ly θ = 0) (ℓ : ℕ) :
    (((ParticlePhysics.smoothRaise (e * B / ℏ) Lx Ly ^ ℓ) θ :
        ParticlePhysics.torusSmooth (e * B / ℏ) Lx Ly) : ℝ → ℝ → ℂ) ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) ℓ := by
  induction ℓ with
  | zero =>
    rw [pow_zero]
    change ((θ : ParticlePhysics.torusSmooth (e * B / ℏ) Lx Ly) : ℝ → ℝ → ℂ) ∈ _
    refine Submodule.mem_inf.2 ⟨?_, lb_cov θ.2⟩
    refine (mem_landauLevelSpace_iff_number hMass hCharge hField 0).2 ⟨θ.2.1, ?_⟩
    have hL : ParticlePhysics.landauLower (e * B / ℏ) (θ : ℝ → ℝ → ℂ) = 0 :=
      congrArg Subtype.val hθ
    have hd : Differentiable ℝ (Function.uncurry (θ : ℝ → ℝ → ℂ)) :=
      θ.2.1.differentiable (by simp)
    rw [lb_lower e B hd, hL, smul_zero]
    funext x y
    simp [ladderRaise, kineticX, kineticY, partialX, partialY]
  | succ ℓ ih =>
    set v := (ParticlePhysics.smoothRaise (e * B / ℏ) Lx Ly ^ ℓ) θ with hv
    have hstep : (ParticlePhysics.smoothRaise (e * B / ℏ) Lx Ly ^ (ℓ + 1)) θ =
        ParticlePhysics.smoothRaise (e * B / ℏ) Lx Ly v := by
      rw [pow_succ']
      rfl
    rw [hstep]
    have hd : Differentiable ℝ (Function.uncurry (v : ℝ → ℝ → ℂ)) :=
      v.2.1.differentiable (by simp)
    have h := ladderRaise_mem_landauCovariantLevelSpace hMass hCharge hField ih
    rw [lb_raise e B hd] at h
    have h' := Submodule.smul_mem _ ((ladderScale e B : ℂ) * (I * (ℏ : ℝ)))⁻¹ h
    rw [inv_smul_smul₀ (lb_scale_ne e B hCharge hField)] at h'
    exact h'

/-! ## Completeness in `L²(cell)` -/

/-- **The Landau levels are complete in `L²` of the torus cell.** For `m, e, B, Lx, Ly > 0` and
integer flux `e B Lx Ly = 2π ħ N`, a function that is square integrable on the cell
`(0, Lx] × (0, Ly]` and whose cell pairing with every state of every Landau level on the torus
(Landau gauge, `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ`) vanishes is zero almost everywhere on the
cell. -/
theorem landau_torus_levels_complete_cellL2 {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {f : ℝ → ℝ → ℂ}
    (hf : MemLp (Function.uncurry f) 2
      ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
    (hOrth : ∀ n : ℕ, ∀ ψ ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * f p.1 p.2 = 0) :
    Function.uncurry f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)] 0 := by
  classical
  have : Fact (0 < Lx) := ⟨hLx⟩
  have : Fact (0 < Ly) := ⟨hLy⟩
  have hħ : (0 : ℝ) < ℏ := ℏ_pos
  have hK : 0 < e * B / (ℏ : ℝ) := by positivity
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h, Nat.cast_zero, mul_zero] at hFlux
      have : 0 < e * B * (Lx * Ly) := by positivity
      linarith
    · exact h
  have hFluxK : e * B / (ℏ : ℝ) * Lx * Ly = 2 * Real.pi * N := by
    have h1 : e * B / (ℏ : ℝ) * Lx * Ly = e * B * (Lx * Ly) / ℏ := by ring
    rw [h1, hFlux]
    field_simp
  have hFluxZ : e * B / (ℏ : ℝ) * Lx * Ly = 2 * Real.pi * ((N : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    exact hFluxK
  rw [lb_restrict] at hf ⊢
  simp only [lb_restrict] at hOrth
  set μ := (volume : Measure (ℝ × ℝ)).restrict (ParticlePhysics.torusCell Lx Ly) with hμ
  set F : Lp ℂ 2 μ := hf.toLp (Function.uncurry f) with hFdef
  set x : ParticlePhysics.CellL2 Lx Ly :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then F else 0) with hxdef
  obtain ⟨z, hz⟩ := ParticlePhysics.cellEmbedCompletion_surjective (K := e * B / ℏ) (N : ℤ)
    hFluxZ x
  -- every component `.1` of a Landau spinor is a QA level state
  have hmem : ∀ i : Bool × (ℕ × Fin N),
      (((ParticlePhysics.torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hNpos hFluxK i).1 :
        ParticlePhysics.torusSmooth (e * B / ℏ) Lx Ly) : ℝ → ℝ → ℂ) ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1)
        i.2.1 := by
    rintro ⟨_ | _, l, j⟩
    · exact Submodule.zero_mem _
    · show ((ParticlePhysics.torusLandauState (Lx := Lx) (Ly := Ly) hK N hNpos hFluxK (l, j) :
          ParticlePhysics.torusSmooth (e * B / ℏ) Lx Ly) : ℝ → ℝ → ℂ) ∈ _
      unfold ParticlePhysics.torusLandauState
      rw [Submodule.coe_smul]
      refine Submodule.smul_mem _ _ (lb_level hMass hCharge hField ?_ l)
      exact (Classical.choose_spec
        (ParticlePhysics.exists_torusLLLFrame (Lx := Lx) (Ly := Ly) hK N hNpos hFluxK)).1 j
  have hgen : ∀ i : Bool × (ℕ × Fin N),
      inner ℂ ((ParticlePhysics.torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hNpos hFluxK i :
        ParticlePhysics.TorusL2 (e * B / ℏ) Lx Ly) :
          UniformSpace.Completion (ParticlePhysics.TorusL2 (e * B / ℏ) Lx Ly)) z = 0 := by
    intro i
    set ψ := ParticlePhysics.torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hNpos hFluxK i
    have hc : ParticlePhysics.cellEmbedCompletion (e * B / ℏ) Lx Ly
        (ψ : UniformSpace.Completion (ParticlePhysics.TorusL2 (e * B / ℏ) Lx Ly)) =
        ParticlePhysics.cellEmbed (e * B / ℏ) Lx Ly ψ :=
      LinearIsometry.fromCompletion_apply_coe _ ψ
    rw [← (ParticlePhysics.cellEmbedCompletion (e * B / ℏ) Lx Ly).inner_map_map, hz, hc,
      PiLp.inner_apply, Fin.sum_univ_two]
    have hx0 : x 0 = F := by simp [hxdef]
    have hx1 : x 1 = 0 := by simp [hxdef]
    rw [hx0, hx1, inner_zero_right, add_zero, L2.inner_def]
    rw [← hOrth i.2.1 _ (hmem i)]
    refine integral_congr_ae ?_
    filter_upwards [(ParticlePhysics.cellEmbed_coeFn (e * B / ℏ) Lx Ly ψ).1, hf.coeFn_toLp]
      with p h1 h2
    rw [RCLike.inner_apply', h1, hFdef, h2]
    rfl
  have hz0 : z = 0 := by
    have htot := ParticlePhysics.torusLandauSpinor_total (Lx := Lx) (Ly := Ly) hK N hNpos hFluxK
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at htot
    apply htot
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact hgen i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have hx : x = 0 := by rw [← hz, hz0, map_zero]
  have hF0 : F = 0 := by
    have h := congrArg (fun w : ParticlePhysics.CellL2 Lx Ly => w 0) hx
    simpa [hxdef] using h
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with p h1 h2
  rw [← h1, ← hFdef, hF0, h2]

/-- **The Landau level states span a dense subspace of `L²` of the torus cell.** Under the
hypotheses of `landau_torus_levels_complete_cellL2`, the `L²(cell)` classes of the torus states
of all Landau levels span a dense subspace of `L²((0, Lx] × (0, Ly])`. -/
theorem landau_torus_levels_dense_cellL2 {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    (Submodule.span ℂ {g : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) |
      ∃ n : ℕ, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
        (g : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  refine (Lp.eq_zero_iff_ae_eq_zero).2
    (landau_torus_levels_complete_cellL2 (f := fun a b => F (a, b)) hMass hCharge hField hLx hLy
      hFlux (Lp.memLp F) ?_)
  intro n ψ hψ
  have hcont : Continuous (fun p : ℝ × ℝ => ψ p.1 p.2) :=
    (mem_landauLevelSpace.1 (Submodule.mem_inf.1 hψ).1).1.continuous
  have hm : MemLp (fun p : ℝ × ℝ => ψ p.1 p.2) 2
      ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) := by
    rw [lb_restrict]
    exact ParticlePhysics.memLp_cell hcont
  have h0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (by exact ⟨n, ψ, hψ, hm.coeFn_toLp⟩)) hF
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with p hp
  rw [hp, RCLike.inner_apply']

end

end Coelestis.AdvancedQuantum
