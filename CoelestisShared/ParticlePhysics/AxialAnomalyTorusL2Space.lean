import CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# PP-10 · The cell `L²` inner product on magnetic-torus spinors (shared)

Shared, fully proved definitions and lemmas for PP-10, imported by both
`Coelestis.ParticlePhysics.AxialAnomalyTorusL2`/`AxialAnomalyTorusCellL2`/
`AxialAnomalyTorusLandauBasis` and their `CoelestisStatements` twins.

They live here because contract definitions of PP-10 carry their proofs: the `spinorInner_*`
lemmas inside the inner-product core `torusL2Core`, `continuous_torusSmooth`, `memLp_cell`,
`isCompact_torusCell`, `cellLp_add`/`cellLp_smul` and `cellEmbedLin_inner` inside `cellLp`,
`cellEmbedLin` and `cellEmbed`, and `exists_torusLLLFrame` inside `torusLLLFrame` (by choice).
The comparator compares such embedded proofs constant by constant, so they and their proof
closure must be one copy on both sides. Names, statements and definitions are unchanged from the
reviewed statement files.

Contents (setting and assumptions as in `AxialAnomalyTorusL2`, `AxialAnomalyTorusCellL2` and
`AxialAnomalyTorusLandauBasis`):

* The cell `[0, Lₓ] × [0, L_y]`, and the reduction of a magnetic-torus function vanishing on it.
* The spinor density and the cell inner product `spinorInner`; the type `TorusL2` with its
  inner-product space structure.
* `CellL2`, the `L²` class of a continuous function on the cell (`cellLp`), and the isometric
  embedding `cellEmbed` of `TorusL2` into `L²(cell)²`.
* The first-component inclusion `torusL2Inl` and an orthonormal frame of the lowest Landau level
  (`exists_torusLLLFrame`).

Proof sketch: as in the source files (continuity and compactness for integrability; positivity
of the density for definiteness; the finite-dimensional orthonormal basis for the frame).

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

/-! ## From `AxialAnomalyTorusL2` -/

section

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate

noncomputable section

/-! ## Integrals over the fundamental cell -/

section Cell

variable {Lx Ly : ℝ}

/-- The fundamental cell `[0, Lₓ] × [0, L_y]`. -/
def torusCell (Lx Ly : ℝ) : Set (ℝ × ℝ) := Icc 0 Lx ×ˢ Icc 0 Ly

theorem isCompact_torusCell : IsCompact (torusCell Lx Ly) :=
  isCompact_Icc.prod isCompact_Icc

theorem integrableOn_cell {E : Type*} [NormedAddCommGroup E] {F : ℝ × ℝ → E}
    (hF : Continuous F) : IntegrableOn F (torusCell Lx Ly) :=
  hF.continuousOn.integrableOn_compact isCompact_torusCell

/-- A continuous nonnegative function with zero integral over the cell vanishes on the cell. -/
theorem cell_eq_zero_of_integral (hLx : 0 < Lx) (hLy : 0 < Ly) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ p, 0 ≤ f p) (h0 : ∫ p in torusCell Lx Ly, f p = 0) :
    ∀ p ∈ torusCell Lx Ly, f p = 0 := by
  set U : Set (ℝ × ℝ) := Ioo 0 Lx ×ˢ Ioo 0 Ly with hUdef
  have hsub : U ⊆ torusCell Lx Ly := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU : EqOn f 0 U := by
    intro p hp
    by_contra hne
    have hpos : 0 < f p := lt_of_le_of_ne (hnn p) (Ne.symm hne)
    have hW : IsOpen (U ∩ {q | 0 < f q}) :=
      (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const hf)
    have hmeas : 0 < (volume : Measure (ℝ × ℝ)) (Function.support f ∩ U) := by
      refine lt_of_lt_of_le (hW.measure_pos volume ⟨p, hp, hpos⟩) (measure_mono ?_)
      rintro q ⟨hqU, hq⟩
      exact ⟨ne_of_gt hq, hqU⟩
    have hint : IntegrableOn f (torusCell Lx Ly) := integrableOn_cell hf
    have hintU : 0 < ∫ q in U, f q :=
      (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn)
        (hint.mono_set hsub)).mpr hmeas
    have hle : ∫ q in U, f q ≤ ∫ q in torusCell Lx Ly, f q :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall hnn)
        (Filter.Eventually.of_forall fun q (hq : q ∈ U) => hsub hq)
    linarith
  have hcl := hU.closure hf continuous_const
  rw [hUdef, closure_prod_eq, closure_Ioo hLx.ne, closure_Ioo hLy.ne] at hcl
  exact fun p hp => hcl hp

end Cell

/-! ## Reduction to the cell by the magnetic boundary conditions -/

section Reduce

variable {K Lx Ly : ℝ}

/-- The modulus of a magnetic-torus function is doubly periodic. -/
theorem norm_shift {ψ : ℝ → ℝ → ℂ} (hper : ∀ x y, ψ x (y + Ly) = ψ x y)
    (hqp : ∀ x y, ψ (x + Lx) y = cexp (↑(K * Lx * y) * I) * ψ x y) (x y : ℝ) (n m : ℤ) :
    ‖ψ (x + n * Lx) (y + m * Ly)‖ = ‖ψ x y‖ := by
  have hy : Function.Periodic (ψ (x + n * Lx)) Ly := fun t => hper _ t
  have hx : Function.Periodic (fun t => ‖ψ t y‖) Lx := fun t => by
    simp only [hqp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hy.int_mul m y]
  exact hx.int_mul n x

/-- A magnetic-torus function vanishing on the cell vanishes everywhere. -/
theorem eq_zero_of_cell (hLx : 0 < Lx) (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hper : ∀ x y, ψ x (y + Ly) = ψ x y)
    (hqp : ∀ x y, ψ (x + Lx) y = cexp (↑(K * Lx * y) * I) * ψ x y)
    (h : ∀ p ∈ torusCell Lx Ly, ψ p.1 p.2 = 0) : ψ = 0 := by
  funext x y
  have hx := toIcoMod_add_toIcoDiv_zsmul hLx 0 x
  have hy := toIcoMod_add_toIcoDiv_zsmul hLy 0 y
  rw [zsmul_eq_mul] at hx hy
  have hmx := toIcoMod_mem_Ico' hLx x
  have hmy := toIcoMod_mem_Ico' hLy y
  have hcell : (toIcoMod hLx 0 x, toIcoMod hLy 0 y) ∈ torusCell Lx Ly :=
    ⟨Ico_subset_Icc_self hmx, Ico_subset_Icc_self hmy⟩
  have hn := norm_shift (K := K) hper hqp (toIcoMod hLx 0 x) (toIcoMod hLy 0 y)
    (toIcoDiv hLx 0 x) (toIcoDiv hLy 0 y)
  rw [hx, hy, h _ hcell, norm_zero] at hn
  exact norm_eq_zero.mp hn

end Reduce

/-! ## The inner product on smooth spinors -/

section Inner

variable {K Lx Ly : ℝ}

theorem continuous_torusSmooth (ψ : torusSmooth K Lx Ly) :
    Continuous fun p : ℝ × ℝ => (ψ : ℝ → ℝ → ℂ) p.1 p.2 :=
  ψ.2.1.continuous

/-- Pointwise density `ψ̄₊φ₊ + ψ̄₋φ₋`. -/
def spinorDensity (ψ φ : TorusSpinor K Lx Ly) (p : ℝ × ℝ) : ℂ :=
  conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.1 : ℝ → ℝ → ℂ) p.1 p.2 +
    conj ((ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.2 : ℝ → ℝ → ℂ) p.1 p.2

theorem continuous_spinorDensity (ψ φ : TorusSpinor K Lx Ly) :
    Continuous (spinorDensity ψ φ) :=
  ((Complex.continuous_conj.comp (continuous_torusSmooth ψ.1)).mul
    (continuous_torusSmooth φ.1)).add
    ((Complex.continuous_conj.comp (continuous_torusSmooth ψ.2)).mul (continuous_torusSmooth φ.2))

/-- `⟪ψ, φ⟫ = ∫_{cell} (ψ̄₊φ₊ + ψ̄₋φ₋)`. -/
def spinorInner (ψ φ : TorusSpinor K Lx Ly) : ℂ :=
  ∫ p in torusCell Lx Ly, spinorDensity ψ φ p

theorem spinorInner_self (ψ : TorusSpinor K Lx Ly) :
    spinorInner ψ ψ = ((∫ p in torusCell Lx Ly,
      (‖(ψ.1 : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 + ‖(ψ.2 : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2) : ℝ) : ℂ) := by
  rw [spinorInner, ← integral_complex_ofReal]
  congr 1
  funext p
  simp only [spinorDensity, Complex.conj_mul']
  push_cast
  ring

theorem spinorInner_re_nonneg (ψ : TorusSpinor K Lx Ly) : 0 ≤ RCLike.re (spinorInner ψ ψ) := by
  rw [spinorInner_self]
  exact integral_nonneg fun p => by positivity

theorem spinorInner_conj (ψ φ : TorusSpinor K Lx Ly) :
    conj (spinorInner φ ψ) = spinorInner ψ φ := by
  rw [spinorInner, spinorInner, ← integral_conj]
  congr 1
  funext p
  simp only [spinorDensity, map_add, map_mul, Complex.conj_conj]
  ring

theorem spinorInner_add_left (ψ χ φ : TorusSpinor K Lx Ly) :
    spinorInner (ψ + χ) φ = spinorInner ψ φ + spinorInner χ φ := by
  rw [spinorInner, spinorInner, spinorInner, ← integral_add
    (integrableOn_cell (continuous_spinorDensity ψ φ))
    (integrableOn_cell (continuous_spinorDensity χ φ))]
  congr 1
  funext p
  simp only [spinorDensity, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add]
  ring

theorem spinorInner_smul_left (ψ φ : TorusSpinor K Lx Ly) (r : ℂ) :
    spinorInner (r • ψ) φ = conj r * spinorInner ψ φ := by
  rw [spinorInner, spinorInner, ← integral_const_mul]
  congr 1
  funext p
  simp only [spinorDensity, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, map_mul]
  ring

theorem spinorInner_definite (hLx : 0 < Lx) (hLy : 0 < Ly) (ψ : TorusSpinor K Lx Ly)
    (h : spinorInner ψ ψ = 0) : ψ = 0 := by
  rw [spinorInner_self, Complex.ofReal_eq_zero] at h
  have hc : Continuous fun p : ℝ × ℝ =>
      ‖(ψ.1 : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 + ‖(ψ.2 : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 :=
    ((continuous_torusSmooth ψ.1).norm.pow 2).add ((continuous_torusSmooth ψ.2).norm.pow 2)
  have hz := cell_eq_zero_of_integral hLx hLy hc (fun p => by positivity) h
  have h1 : ∀ p ∈ torusCell Lx Ly, (ψ.1 : ℝ → ℝ → ℂ) p.1 p.2 = 0 := fun p hp => by
    have := hz p hp
    have h2 : ‖(ψ.1 : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(ψ.1 : ℝ → ℝ → ℂ) p.1 p.2‖, sq_nonneg ‖(ψ.2 : ℝ → ℝ → ℂ) p.1 p.2‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have h2 : ∀ p ∈ torusCell Lx Ly, (ψ.2 : ℝ → ℝ → ℂ) p.1 p.2 = 0 := fun p hp => by
    have := hz p hp
    have h2 : ‖(ψ.2 : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(ψ.1 : ℝ → ℝ → ℂ) p.1 p.2‖, sq_nonneg ‖(ψ.2 : ℝ → ℝ → ℂ) p.1 p.2‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact eq_zero_of_cell hLx hLy ψ.1.2.2.1 ψ.1.2.2.2 h1
  · exact eq_zero_of_cell hLx hLy ψ.2.2.2.1 ψ.2.2.2.2 h2

end Inner

/-! ## The pre-Hilbert space of smooth torus spinors -/

/-- Smooth magnetic-torus spinors with the cell `L²` inner product (a type synonym of
`TorusSpinor`). -/
def TorusL2 (K Lx Ly : ℝ) : Type := TorusSpinor K Lx Ly

instance (K Lx Ly : ℝ) : AddCommGroup (TorusL2 K Lx Ly) :=
  inferInstanceAs (AddCommGroup (TorusSpinor K Lx Ly))

instance (K Lx Ly : ℝ) : Module ℂ (TorusL2 K Lx Ly) :=
  inferInstanceAs (Module ℂ (TorusSpinor K Lx Ly))

/-- The inner-product core of `TorusL2`. -/
@[instance_reducible]
def torusL2Core (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    InnerProductSpace.Core ℂ (TorusL2 K Lx Ly) where
  inner ψ φ := spinorInner (K := K) (Lx := Lx) (Ly := Ly) ψ φ
  conj_inner_symm ψ φ := spinorInner_conj (K := K) ψ φ
  re_inner_nonneg ψ := spinorInner_re_nonneg (K := K) ψ
  add_left ψ χ φ := spinorInner_add_left (K := K) ψ χ φ
  smul_left ψ φ r := spinorInner_smul_left (K := K) ψ φ r
  definite ψ h := spinorInner_definite (K := K) (Fact.out) (Fact.out) ψ h

instance (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] : NormedAddCommGroup (TorusL2 K Lx Ly) :=
  (torusL2Core K Lx Ly).toNormedAddCommGroup

instance (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] : InnerProductSpace ℂ (TorusL2 K Lx Ly) :=
  InnerProductSpace.ofCore (torusL2Core K Lx Ly).toCore

theorem torusL2_inner_def {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (ψ φ : TorusL2 K Lx Ly) :
    inner ℂ ψ φ = spinorInner (K := K) (Lx := Lx) (Ly := Ly) ψ φ :=
  rfl

end

end Coelestis.ParticlePhysics

end

/-! ## From `AxialAnomalyTorusCellL2` -/

section

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate Filter Topology

open scoped ContDiff

noncomputable section

/-- Square-integrable two-component spinor fields on the fundamental cell. -/
abbrev CellL2 (Lx Ly : ℝ) : Type :=
  PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)))

/-! ## Restriction to the cell -/

section Embed

variable {K Lx Ly : ℝ}

theorem measurableSet_torusCell : MeasurableSet (torusCell Lx Ly) :=
  measurableSet_Icc.prod measurableSet_Icc

instance isFiniteMeasure_restrict_torusCell (Lx Ly : ℝ) :
    IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
  isFiniteMeasure_restrict.2 isCompact_torusCell.measure_lt_top.ne

/-- A continuous function is square integrable on the cell. -/
theorem memLp_cell {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) := by
  obtain ⟨C, hC⟩ := isCompact_torusCell.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_torusCell).2 (Eventually.of_forall hC))

/-- A smooth magnetic-torus function restricted to the cell, as an `L²` class. -/
def cellLp (f : torusSmooth K Lx Ly) :
    Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)) :=
  (memLp_cell (continuous_torusSmooth f)).toLp _

theorem cellLp_coeFn (f : torusSmooth K Lx Ly) :
    (cellLp f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)]
      fun p => (f : ℝ → ℝ → ℂ) p.1 p.2 :=
  MemLp.coeFn_toLp _

theorem cellLp_add (f g : torusSmooth K Lx Ly) : cellLp (f + g) = cellLp f + cellLp g := by
  rw [cellLp, cellLp, cellLp, ← MemLp.toLp_add]
  rfl

theorem cellLp_smul (c : ℂ) (f : torusSmooth K Lx Ly) : cellLp (c • f) = c • cellLp f := by
  rw [cellLp, cellLp, ← MemLp.toLp_const_smul]
  rfl

theorem inner_cellLp (f g : torusSmooth K Lx Ly) :
    inner ℂ (cellLp f) (cellLp g) =
      ∫ p in torusCell Lx Ly, conj ((f : ℝ → ℝ → ℂ) p.1 p.2) * (g : ℝ → ℝ → ℂ) p.1 p.2 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cellLp_coeFn f, cellLp_coeFn g] with p hf hg
  rw [hf, hg, RCLike.inner_apply']

/-- Restriction of a spinor to the cell, as a linear map. -/
def cellEmbedLin (K Lx Ly : ℝ) : TorusL2 K Lx Ly →ₗ[ℂ] CellL2 Lx Ly where
  toFun ψ := WithLp.toLp 2 ![cellLp ψ.1, cellLp ψ.2]
  map_add' ψ φ := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact cellLp_add ψ.1 φ.1
    · exact cellLp_add ψ.2 φ.2
  map_smul' c ψ := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact cellLp_smul c ψ.1
    · exact cellLp_smul c ψ.2

theorem cellEmbedLin_inner [Fact (0 < Lx)] [Fact (0 < Ly)] (ψ φ : TorusL2 K Lx Ly) :
    inner ℂ (cellEmbedLin K Lx Ly ψ) (cellEmbedLin K Lx Ly φ) = inner ℂ ψ φ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, torusL2_inner_def]
  change inner ℂ (cellLp ψ.1) (cellLp φ.1) + inner ℂ (cellLp ψ.2) (cellLp φ.2) = _
  rw [inner_cellLp, inner_cellLp]
  have h1 : IntegrableOn (fun p : ℝ × ℝ => conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) *
      (φ.1 : ℝ → ℝ → ℂ) p.1 p.2) (torusCell Lx Ly) :=
    integrableOn_cell ((Complex.continuous_conj.comp (continuous_torusSmooth ψ.1)).mul
      (continuous_torusSmooth φ.1))
  have h2 : IntegrableOn (fun p : ℝ × ℝ => conj ((ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) *
      (φ.2 : ℝ → ℝ → ℂ) p.1 p.2) (torusCell Lx Ly) :=
    integrableOn_cell ((Complex.continuous_conj.comp (continuous_torusSmooth ψ.2)).mul
      (continuous_torusSmooth φ.2))
  exact (integral_add h1 h2).symm

/-- Restriction of smooth magnetic-torus spinors to the cell, as an isometry. -/
def cellEmbed (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    TorusL2 K Lx Ly →ₗᵢ[ℂ] CellL2 Lx Ly :=
  (cellEmbedLin K Lx Ly).isometryOfInner cellEmbedLin_inner

end Embed

end

end Coelestis.ParticlePhysics

end

/-! ## From `AxialAnomalyTorusLandauBasis` -/

section

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory ComplexConjugate

open scoped InnerProductSpace

noncomputable section

variable {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-! ## Embedding scalar functions as spinors -/

/-- `ψ ↦ (ψ, 0)`. -/
def torusL2Inl (K Lx Ly : ℝ) : torusSmooth K Lx Ly →ₗ[ℂ] TorusL2 K Lx Ly :=
  LinearMap.inl ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in

omit [Fact (0 < Ly)] in

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in

omit [Fact (0 < Lx)] in

/-! ## The orthonormal frame of the lowest Landau level and the Landau states -/

/-- The lowest Landau level `ker a` has an orthonormal frame `θ_0, …, θ_{N−1}`. -/
theorem exists_torusLLLFrame (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    ∃ θ : Fin N → torusSmooth K Lx Ly, (∀ j, smoothLower K Lx Ly (θ j) = 0) ∧
      (∀ j j', inner ℂ (torusL2Inl K Lx Ly (θ j)) (torusL2Inl K Lx Ly (θ j')) =
        if j = j' then 1 else 0) ∧
      LinearMap.ker (smoothLower K Lx Ly) ≤ Submodule.span ℂ (Set.range θ) := by
  have hLy : 0 < Ly := Fact.out
  obtain ⟨hfin, hdim⟩ := smoothLower_ker_finrank hK hLy N hN hFlux
  let ι := (torusL2Inl K Lx Ly).comp (LinearMap.ker (smoothLower K Lx Ly)).subtype
  have hinj : Function.Injective ι := fun a b h =>
    Subtype.ext (congrArg (fun z : TorusSpinor K Lx Ly => z.1) h)
  let W := LinearMap.range ι
  have hW : Module.finrank ℂ W = N := by rw [LinearMap.finrank_range_of_inj hinj, hdim]
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hW)
  have hmem : ∀ j, ∃ φ : LinearMap.ker (smoothLower K Lx Ly), ι φ = b j := fun j => (b j).2
  choose φ hφ using hmem
  refine ⟨fun j => (φ j : torusSmooth K Lx Ly), fun j => LinearMap.mem_ker.mp (φ j).2, ?_, ?_⟩
  · intro j j'
    have h := orthonormal_iff_ite.mp b.orthonormal j j'
    rw [Submodule.coe_inner, ← hφ j, ← hφ j'] at h
    exact h
  · intro ψ hψ
    let g : W →ₗ[ℂ] torusSmooth K Lx Ly :=
      (LinearMap.fst ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)).comp W.subtype
    have h1 := Submodule.mem_map_of_mem (f := g)
      (b.toBasis.mem_span (⟨ι ⟨ψ, hψ⟩, LinearMap.mem_range_self _ _⟩ : W))
    rw [Submodule.map_span, ← Set.range_comp] at h1
    have hg : g ∘ b.toBasis = fun j => (φ j : torusSmooth K Lx Ly) := by
      funext j
      have hj : ((b.toBasis j : W) : TorusL2 K Lx Ly) = ι (φ j) := by rw [b.coe_toBasis, hφ j]
      show LinearMap.fst ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)
        ((b.toBasis j : W) : TorusL2 K Lx Ly) = _
      rw [hj]
      rfl
    rw [hg] at h1
    exact h1

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in

end

end Coelestis.ParticlePhysics

end
