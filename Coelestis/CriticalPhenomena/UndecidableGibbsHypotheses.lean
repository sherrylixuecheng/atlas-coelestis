import UndecidablePhaseDiagram.Main
import GibbsMeasure.Specification.DobrushinUniqueness
import GibbsMeasure.Model.PlusPhase

/-!
# CP-27 · The two named hypotheses of the undecidability theorem, proved

The imported undecidability theorem (vendored `UndecidablePhaseDiagram`, Douglas–Mghirbi 2026)
takes two theorems of other authors as named hypotheses (`Hypotheses.lean`):

* `UPD.H1`: **Dobrushin's uniqueness theorem**, at-most-one half (Friedli–Velenik Theorem 6.31;
  Georgii Theorem (8.7)), for a countable index set, a finite discrete spin set and a quasilocal
  specification in the sense of Friedli–Velenik Definitions 6.9, 6.11, 6.25 with Dobrushin
  constant `sup_i ∑_j c_ij < 1`.
* `UPD.H2`: **the plus state of the two-dimensional Ising model** at zero field and coupling
  `J ≥ 0` (Friedli–Velenik Theorem 3.17, Theorem 6.5, Example 6.51): a probability measure to
  which the plus-boundary expectations of every local function converge along every increasing
  exhausting sequence of finite volumes, invariant under every shift, satisfying the DLR identity
  of the Ising specification.

Both are proved here from the vendored `GibbsMeasure` library, so Theorem A and Corollary B of
the imported paper hold with no hypotheses (`upd_theorem_A`, `upd_corollary_B`).

## Proofs

* `upd_H1`. A Friedli–Velenik specification is turned into a `GibbsMeasure` specification
  (`UPDDobrushin.toSpec`: measurable, consistent, Markov and proper kernels). Friedli–Velenik
  quasilocality (continuity of `ω ↦ π_Λ(C | ω)` for cylinders) implies Georgii's (2.23): a local
  observable is mapped to a continuous one, which is quasilocal by Georgii (2.21)(3)
  (`isQuasilocal_toSpec`). Georgii's interdependence `C_ij` (8.5) is at most Friedli–Velenik's
  `c_ij` (`interdep_le_dobrushinCoeff`). Georgii's Theorem (8.7),
  `MeasureTheory.GibbsMeasure.Dobrushin.eq_of_isDobrushin`, then gives uniqueness.
* `upd_H2`. The measure is the image of the vendored plus phase
  `plusState (latticeGraph 2) 1 0 J` (monotone limit of the `+`-boundary distributions, by FKG)
  under the relabelling `ℤ × ℤ ≅ Fin 2 → ℤ`, `true ↦ +1`. The statement's bonds
  `{(x, k) : x ∈ Λ ∨ x + e_k ∈ Λ}` are put in bijection with the library's bonds meeting the
  volume (`bond_sum_eq`), so the statement's Boltzmann weight is the library's at inverse
  temperature `J`, unit coupling and zero field (`weight_T`), and the statement's finite-volume
  expectation is the library's kernel (`expect_T`, `integral_isingSpecification`). Convergence
  follows from local convergence of the plus net on cylinder events, shift invariance from
  `measurePreserving_shift_plusState`, and the DLR identity from `plusState_mem_GP`.

Catalogue: CP-27 (owed: H1 and H2 as theorems).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set MeasureTheory.GibbsMeasure
open scoped ENNReal NNReal

namespace Coelestis.CriticalPhenomena

namespace UPDIsing

/-! ### Sites and spins -/

/-- `ℤ × ℤ → (Fin 2 → ℤ)`. -/
private def toSite (p : UPD.Plane) : Fin 2 → ℤ := ![p.1, p.2]

/-- `(Fin 2 → ℤ) → ℤ × ℤ`. -/
private def ofSite (i : Fin 2 → ℤ) : UPD.Plane := (i 0, i 1)

lemma ofSite_toSite (p : UPD.Plane) : ofSite (toSite p) = p := rfl

lemma toSite_ofSite (i : Fin 2 → ℤ) : toSite (ofSite i) = i := by
  funext k; fin_cases k <;> rfl

lemma toSite_injective : Function.Injective toSite := fun p q h => by
  rw [← ofSite_toSite p, h, ofSite_toSite]

lemma toSite_sub (p q : UPD.Plane) : toSite (p - q) = toSite p - toSite q := by
  funext k; fin_cases k <;> rfl

lemma toSite_add (p q : UPD.Plane) : toSite (p + q) = toSite p + toSite q := by
  funext k; fin_cases k <;> rfl

/-- The embedding of sites. -/
private def siteEmb : UPD.Plane ↪ (Fin 2 → ℤ) := ⟨toSite, toSite_injective⟩

/-- Spin `true ↦ +1`. -/
private def toSpin : Bool → UPD.Spin
  | true => .plus
  | false => .minus

/-- Spin `+1 ↦ true`. -/
private def ofSpin : UPD.Spin → Bool
  | .plus => true
  | .minus => false

lemma toSpin_ofSpin (s : UPD.Spin) : toSpin (ofSpin s) = s := by cases s <;> rfl

lemma val_toSpin (b : Bool) : UPD.Ising.val (toSpin b) = spin b := by cases b <;> rfl

/-- Configurations of the vendored Ising model, read as configurations on `ℤ × ℤ`. -/
private def T (ω : (Fin 2 → ℤ) → Bool) : UPD.Config UPD.Spin := fun p => toSpin (ω (toSite p))

lemma measurable_T : Measurable T :=
  measurable_pi_iff.2 fun p =>
    (Measurable.of_discrete (f := toSpin)).comp (measurable_pi_apply (toSite p))

lemma T_plus : T (fun _ => true) = UPD.Ising.plusConfig := rfl

/-! ### Volumes and inner configurations -/

/-- The image of a volume. -/
private def vol (Λ : Finset UPD.Plane) : Finset (Fin 2 → ℤ) := Λ.map siteEmb

lemma mem_vol {Λ : Finset UPD.Plane} {i : Fin 2 → ℤ} : i ∈ vol Λ ↔ ofSite i ∈ Λ := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 h
    simpa [siteEmb, ofSite_toSite] using hp
  · intro h
    exact Finset.mem_map.2 ⟨ofSite i, h, by simp [siteEmb, toSite_ofSite]⟩

lemma toSite_mem_vol {Λ : Finset UPD.Plane} {p : UPD.Plane} : toSite p ∈ vol Λ ↔ p ∈ Λ := by
  rw [mem_vol, ofSite_toSite]

/-- An inner configuration of the image volume, read on `Λ`. -/
private def toInner (Λ : Finset UPD.Plane) (ζ : vol Λ → Bool) : Λ → UPD.Spin :=
  fun x => toSpin (ζ ⟨toSite x, toSite_mem_vol.2 x.2⟩)

/-- The inverse reading. -/
private def ofInner (Λ : Finset UPD.Plane) (ζ : Λ → UPD.Spin) : vol Λ → Bool :=
  fun i => ofSpin (ζ ⟨ofSite i, mem_vol.1 i.2⟩)

lemma toInner_bijective (Λ : Finset UPD.Plane) : Function.Bijective (toInner Λ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨ofInner Λ, fun ζ => ?_, fun ζ => ?_⟩
  · funext i
    obtain ⟨i, hi⟩ := i
    simp only [ofInner, toInner]
    have : (⟨toSite (ofSite i), toSite_mem_vol.2 (mem_vol.1 hi)⟩ : vol Λ) = ⟨i, hi⟩ :=
      Subtype.ext (toSite_ofSite i)
    rw [this]
    cases ζ ⟨i, hi⟩ <;> rfl
  · funext x
    simp only [ofInner, toInner]
    exact toSpin_ofSpin _

lemma T_juxt (Λ : Finset UPD.Plane) (ω : (Fin 2 → ℤ) → Bool) (ζ : vol Λ → Bool) :
    T (juxt (vol Λ : Set (Fin 2 → ℤ)) ω ζ) = UPD.fill (T ω) Λ (toInner Λ ζ) := by
  funext p
  by_cases hp : p ∈ Λ
  · have hp' : toSite p ∈ (vol Λ : Set (Fin 2 → ℤ)) := toSite_mem_vol.2 hp
    simp only [T, UPD.fill, dif_pos hp, toInner]
    rw [juxt_apply_of_mem hp']
  · have hp' : toSite p ∉ (vol Λ : Set (Fin 2 → ℤ)) := fun h => hp (toSite_mem_vol.1 h)
    simp only [T, UPD.fill, dif_neg hp]
    rw [juxt_apply_of_not_mem hp']

/-! ### Bonds -/

lemma toSite_dir_adj (x : UPD.Plane) (k : Bool) :
    (latticeGraph 2).Adj (toSite x) (toSite (x + UPD.Ising.bondDir k)) := by
  cases k <;>
    simp [latticeGraph, toSite, UPD.Ising.bondDir, UPD.e1, UPD.e2, Fin.sum_univ_two]

lemma mem_image_sub {Λ : Finset UPD.Plane} {x e : UPD.Plane} :
    x ∈ Λ.image (fun y => y - e) ↔ x + e ∈ Λ := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    simpa using hy
  · intro h
    exact Finset.mem_image.2 ⟨x + e, h, by simp⟩

lemma mem_bonds {Λ : Finset UPD.Plane} {b : UPD.Plane × Bool} :
    b ∈ UPD.Ising.bonds Λ ↔ b.1 ∈ Λ ∨ b.1 + UPD.Ising.bondDir b.2 ∈ Λ := by
  obtain ⟨x, k⟩ := b
  cases k <;>
    simp only [UPD.Ising.bonds, UPD.Ising.bondDir, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, mem_image_sub] <;> simp

/-- The bond `(x, k)` as an edge of the vendored lattice graph. -/
private def bondEdge (b : UPD.Plane × Bool) : Sym2 (Fin 2 → ℤ) :=
  s(toSite b.1, toSite (b.1 + UPD.Ising.bondDir b.2))

lemma bondDir_ne_neg (k l : Bool) : UPD.Ising.bondDir k + UPD.Ising.bondDir l ≠ 0 := by
  cases k <;> cases l <;> decide

lemma bondEdge_injOn {Λ : Finset UPD.Plane} (a : UPD.Plane × Bool) (b : UPD.Plane × Bool)
    (h : bondEdge a = bondEdge b) : a = b := by
  obtain ⟨x, k⟩ := a
  obtain ⟨y, l⟩ := b
  simp only [bondEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hxy := toSite_injective h1
    subst hxy
    have h2' := add_left_cancel (toSite_injective h2)
    have : k = l := by cases k <;> cases l <;> first | rfl | (exfalso; revert h2'; decide)
    rw [this]
  · have e1 := toSite_injective h1
    have e2 := toSite_injective h2
    exfalso
    apply bondDir_ne_neg k l
    have : x + UPD.Ising.bondDir k + UPD.Ising.bondDir l = x := by rw [e2, e1]
    have h3 := congrArg (fun z => z - x) this
    simp only [add_assoc, add_sub_cancel_left, sub_self] at h3
    exact h3

lemma exists_bond_of_adj {a c : Fin 2 → ℤ} (hac : (latticeGraph 2).Adj a c) :
    ∃ x k, (toSite x = a ∧ toSite (x + UPD.Ising.bondDir k) = c) ∨
      (toSite x = c ∧ toSite (x + UPD.Ising.bondDir k) = a) := by
  have hsum : (a 0 - c 0).natAbs + (a 1 - c 1).natAbs = 1 := by
    simpa [latticeGraph, Fin.sum_univ_two] using hac
  by_cases h0 : (a 0 - c 0).natAbs = 1
  · have h1 : a 1 = c 1 := by omega
    rcases lt_or_gt_of_ne (show a 0 ≠ c 0 by omega) with hlt | hgt
    · refine ⟨ofSite a, false, Or.inl ⟨toSite_ofSite a, ?_⟩⟩
      funext k; fin_cases k
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e1]; omega
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e1]; omega
    · refine ⟨ofSite c, false, Or.inr ⟨toSite_ofSite c, ?_⟩⟩
      funext k; fin_cases k
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e1]; omega
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e1]; omega
  · have h0' : a 0 = c 0 := by omega
    rcases lt_or_gt_of_ne (show a 1 ≠ c 1 by omega) with hlt | hgt
    · refine ⟨ofSite a, true, Or.inl ⟨toSite_ofSite a, ?_⟩⟩
      funext k; fin_cases k
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e2]; omega
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e2]; omega
    · refine ⟨ofSite c, true, Or.inr ⟨toSite_ofSite c, ?_⟩⟩
      funext k; fin_cases k
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e2]; omega
      · simp [toSite, ofSite, UPD.Ising.bondDir, UPD.e2]; omega

/-- The bond sum of the vendored statement equals the vendored library's bond sum. -/
lemma bond_sum_eq (Λ : Finset UPD.Plane) (σ : (Fin 2 → ℤ) → Bool) :
    ∑ b ∈ UPD.Ising.bonds Λ, UPD.Ising.val (T σ b.1) * UPD.Ising.val (T σ (b.1 + UPD.Ising.bondDir b.2))
      = ∑ e ∈ (latticeGraph 2).bondsOf (vol Λ), spinBond σ e := by
  classical
  refine Finset.sum_bij (fun b _ => bondEdge b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [bondEdge, SimpleGraph.mk_mem_bondsOf]
    refine ⟨toSite_dir_adj b.1 b.2, ?_⟩
    rcases mem_bonds.1 hb with h | h
    · exact Or.inl (toSite_mem_vol.2 h)
    · exact Or.inr (toSite_mem_vol.2 h)
  · intro a _ b _ h
    exact bondEdge_injOn (Λ := Λ) a b h
  · intro e he
    revert he
    refine Sym2.inductionOn e fun a c he => ?_
    · obtain ⟨hac, hmem⟩ := SimpleGraph.mk_mem_bondsOf.1 he
      obtain ⟨x, k, hxk⟩ := exists_bond_of_adj hac
      refine ⟨(x, k), ?_, ?_⟩
      · rw [mem_bonds]
        rcases hxk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hmem with h | h
          · exact Or.inl (toSite_mem_vol.1 (by rw [h1]; exact h))
          · exact Or.inr (toSite_mem_vol.1 (by rw [h2]; exact h))
        · rcases hmem with h | h
          · exact Or.inr (toSite_mem_vol.1 (by rw [h2]; exact h))
          · exact Or.inl (toSite_mem_vol.1 (by rw [h1]; exact h))
      · rcases hxk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [bondEdge, h1, h2]
        · simp only [bondEdge, h1, h2]
          exact Sym2.eq_swap
  · intro b _
    simp only [bondEdge, spinBond_mk, T, val_toSpin]

/-- The vendored statement's Boltzmann weight is the vendored library's at `J = 1, h = 0`,
inverse temperature `J`. -/
lemma weight_T (J : ℝ) (Λ : Finset UPD.Plane) (σ : (Fin 2 → ℤ) → Bool) :
    UPD.Ising.weight J Λ (T σ) =
      Real.exp (-J * (isingPotential (latticeGraph 2) 1 0).hamiltonian (vol Λ) σ) := by
  classical
  rw [UPD.Ising.weight, hamiltonian_isingPotential, bond_sum_eq]
  congr 1
  ring

/-- **Plus expectations in closed form**: the vendored statement's finite-volume expectation
is the vendored library's finite-volume Ising sum. -/
lemma expect_T (J : ℝ) (Λ : Finset UPD.Plane) (ω : (Fin 2 → ℤ) → Bool)
    (F : UPD.Config UPD.Spin → ℝ) :
    UPD.Ising.expect J Λ (T ω) F =
      ∑ ζ : vol Λ → Bool, isingDensity (latticeGraph 2) 1 0 J (vol Λ) ω ζ *
        F (T (juxt (vol Λ : Set (Fin 2 → ℤ)) ω ζ)) := by
  classical
  have hw : ∀ ζ : vol Λ → Bool, UPD.Ising.weight J Λ (UPD.fill (T ω) Λ (toInner Λ ζ)) =
      isingWeight (latticeGraph 2) 1 0 J (vol Λ) ω ζ := by
    intro ζ
    rw [← T_juxt, weight_T, isingWeight]
  rw [UPD.Ising.expect, ← (toInner_bijective Λ).sum_comp, ← (toInner_bijective Λ).sum_comp]
  simp_rw [hw, ← T_juxt, isingDensity, div_mul_eq_mul_div, ← Finset.sum_div]

/-! ### Integrals against the finite-volume kernel -/

/-- The finite-volume Ising kernel is a finite mixture of point masses. -/
lemma isingSpecification_eq_sum (J : ℝ) (Λ : Finset UPD.Plane) (ω : (Fin 2 → ℤ) → Bool) :
    (isingSpecification (latticeGraph 2) 1 0 J (vol Λ) ω : Measure ((Fin 2 → ℤ) → Bool)) =
      ∑ ζ : vol Λ → Bool, (Real.toNNReal (isingDensity (latticeGraph 2) 1 0 J (vol Λ) ω ζ)) •
        Measure.dirac (juxt (vol Λ : Set (Fin 2 → ℤ)) ω ζ) := by
  classical
  ext A hA
  rw [isingSpecification_apply_eq _ _ _ _ _ _ hA, Measure.finsetSum_apply,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, ENNReal.ofReal_mul
      (isingDensity_nonneg _ _ _ _ _ _ ζ)]
    by_cases h : juxt (vol Λ : Set (Fin 2 → ℤ)) ω ζ ∈ A
    · simp [h, ENNReal.smul_def, ENNReal.ofReal]
    · simp [h]
  · intro ζ _
    exact mul_nonneg (isingDensity_nonneg _ _ _ _ _ _ ζ)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma integral_isingSpecification (J : ℝ) (Λ : Finset UPD.Plane) (ω : (Fin 2 → ℤ) → Bool)
    (G : ((Fin 2 → ℤ) → Bool) → ℝ) :
    ∫ σ, G σ ∂(isingSpecification (latticeGraph 2) 1 0 J (vol Λ) ω) =
      ∑ ζ : vol Λ → Bool, isingDensity (latticeGraph 2) 1 0 J (vol Λ) ω ζ *
        G (juxt (vol Λ : Set (Fin 2 → ℤ)) ω ζ) := by
  classical
  rw [isingSpecification_eq_sum, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (isingDensity_nonneg _ _ _ _ _ _ ζ)]
  · intro ζ _
    exact (integrable_dirac (by simp)).smul_measure_nnreal

/-! ### Local functions -/

lemma measurable_of_dependsOn {S E : Type*} [MeasurableSpace E] [Finite E]
    [MeasurableSingletonClass E] [Countable S] {f : (S → E) → ℝ} {Δ : Finset S}
    (h : DependsOn f (Δ : Set S)) : Measurable f := by
  obtain ⟨g, rfl⟩ := (dependsOn_iff_exists_comp (β := ℝ)).1 h
  exact (measurable_of_countable g).comp
    (measurable_pi_iff.2 fun i => measurable_pi_apply (i : S))

/-- The integral of a local observable as a finite sum over cylinder events. -/
lemma integral_local_eq_sum' {S E : Type*} [MeasurableSpace E] [DecidableEq S] [Fintype E]
    [DiscreteMeasurableSpace E] (Δ : Finset S)
    (g : (↥(Δ : Set S) → E) → ℝ) (μ : Measure (S → E)) [IsProbabilityMeasure μ] :
    ∫ ω, g ((Δ : Set S).domRestrict ω) ∂μ =
      ∑ x : ↥(Δ : Set S) → E, (μ {ω | ∀ i : (Δ : Set S), ω i = x i}).toReal * g x := by
  classical
  have hC : ∀ x : ↥(Δ : Set S) → E, MeasurableSet {ω : S → E | ∀ i : (Δ : Set S), ω i = x i} := by
    intro x
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    show MeasurableSet ((fun ω : S → E => ω (i : S)) ⁻¹' {x i})
    exact measurable_pi_apply (i : S) (MeasurableSet.of_discrete (s := {x i}))
  have hpt : ∀ ω : S → E, g ((Δ : Set S).domRestrict ω) =
      ∑ x : ↥(Δ : Set S) → E, {ω' : S → E | ∀ i : (Δ : Set S), ω' i = x i}.indicator
        (fun _ => g x) ω := by
    intro ω
    rw [Finset.sum_eq_single ((Δ : Set S).domRestrict ω)]
    · rw [Set.indicator_of_mem]; intro i; rfl
    · intro x _ hx
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hx (funext fun i => (hmem i).symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun x _ => (integrable_const (g x)).indicator (hC x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (hC x), smul_eq_mul, measureReal_def]

lemma cylinder_mem_localEvents {S E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (Δ : Finset S) (x : ↥(Δ : Set S) → E) :
    {ω : S → E | ∀ i : (Δ : Set S), ω i = x i} ∈ localEvents S E := by
  refine mem_localEvents_of_cylinderEvents Δ ?_
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  show MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)]
    ((fun ω : S → E => ω (i : S)) ⁻¹' {x i})
  exact measurable_coordinate_projection_2 (𝓔 := inferInstance) i.2
    (MeasurableSet.of_discrete (s := {x i}))

end UPDIsing

open UPDIsing in
/-- **The plus state of the two-dimensional Ising model, the form `UPD.H2`**
(Friedli–Velenik Theorem 3.17, Theorem 6.5, Example 6.51; Georgii Section 6.2): the image of the
vendored `GibbsMeasure` plus phase `plusState (latticeGraph 2) 1 0 J`. -/
theorem upd_H2 : UPD.H2 := by
  classical
  intro J hJ
  set μ : Measure ((Fin 2 → ℤ) → Bool) := (plusState (latticeGraph 2) 1 0 J).toMeasure with hμdef
  have hμGP := plusState_mem_GP (latticeGraph 2) 1 0 J zero_le_one hJ
  refine ⟨μ.map T, inferInstance, ?_, ?_, ?_⟩
  · -- local convergence of plus expectations
    intro Λs hmono hexh f hf
    obtain ⟨Δ, hΔ⟩ := hf
    have hdep : DependsOn f (Δ : Set UPD.Plane) := fun ω ω' h => hΔ ω ω' h
    have hfm : Measurable f := measurable_of_dependsOn hdep
    have hdep' : DependsOn (f ∘ T) (vol Δ : Set (Fin 2 → ℤ)) := by
      intro σ σ' h
      exact hΔ (T σ) (T σ') fun p hp => by
        simp only [T]; rw [h (toSite p) (toSite_mem_vol.2 hp)]
    obtain ⟨g, hg⟩ := (dependsOn_iff_exists_comp (β := ℝ)).1 hdep'
    have hint : ∀ ν : Measure ((Fin 2 → ℤ) → Bool), IsProbabilityMeasure ν →
        ∫ σ, f (T σ) ∂ν = ∑ x : ↥(vol Δ : Set (Fin 2 → ℤ)) → Bool,
          (ν {σ | ∀ i : (vol Δ : Set (Fin 2 → ℤ)), σ i = x i}).toReal * g x := by
      intro ν hν
      have : (fun σ => f (T σ)) = fun σ => g ((vol Δ : Set (Fin 2 → ℤ)).domRestrict σ) := by
        funext σ; exact congrFun hg σ
      rw [this]
      exact integral_local_eq_sum' (vol Δ) g ν
    have hexp : ∀ n, UPD.Ising.expect J (Λs n) UPD.Ising.plusConfig f =
        ∫ σ, f (T σ) ∂(isingSpecification (latticeGraph 2) 1 0 J (vol (Λs n)) fun _ => true) := by
      intro n
      rw [← T_plus, expect_T, integral_isingSpecification]
    rw [integral_map measurable_T.aemeasurable hfm.aestronglyMeasurable]
    simp_rw [hexp]
    rw [hint μ inferInstance]
    simp_rw [hint _ inferInstance]
    refine tendsto_finsetSum _ fun x _ =>
      Tendsto.mul_const _ ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_)
    have hvol : Tendsto (fun n => vol (Λs n)) atTop atTop :=
      tendsto_atTop_finset_of_monotone (fun m n hmn => Finset.map_subset_map.2 (hmono hmn))
        (fun i => by
          obtain ⟨n, hn⟩ := hexh (ofSite i)
          exact ⟨n, mem_vol.2 hn⟩)
    exact (tendsto_measure_plusState (latticeGraph 2) 1 0 J zero_le_one hJ
      (cylinder_mem_localEvents (vol Δ) x)).comp hvol
  · -- shift invariance
    intro a
    have hshift := (measurePreserving_shift_plusState (d := 2) 1 0 J zero_le_one hJ
      (toSite a)).map_eq
    have hmeasShift : Measurable (UPD.shift (S := UPD.Spin) a) :=
      measurable_pi_iff.2 fun p => measurable_pi_apply (p - a)
    rw [Measure.map_map hmeasShift measurable_T]
    have hcomm : UPD.shift a ∘ T = T ∘ (shift Bool (toSite a)).toFun := by
      funext ω p
      simp [UPD.shift, T, shift_toFun_apply, toSite_sub]
    rw [hcomm, ← Measure.map_map measurable_T (shift Bool (toSite a)).measurable_toFun, hshift]
  · -- DLR identity
    intro Λ F hF hFb
    obtain ⟨C, hC⟩ := hFb
    have hmeasE : Measurable (fun η => UPD.Ising.expect J Λ η F) := by
      have hfill : ∀ ζ : Λ → UPD.Spin, Measurable fun η : UPD.Config UPD.Spin => UPD.fill η Λ ζ := by
        intro ζ
        refine measurable_pi_iff.2 fun ξ => ?_
        by_cases hξ : ξ ∈ Λ
        · simp only [UPD.fill, dif_pos hξ]; exact measurable_const
        · simp only [UPD.fill, dif_neg hξ]; exact measurable_pi_apply ξ
      have hweight : Measurable fun σ : UPD.Config UPD.Spin => UPD.Ising.weight J Λ σ := by
        unfold UPD.Ising.weight
        refine Measurable.exp (Measurable.const_mul ?_ J)
        refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ ?_
        · exact (Measurable.of_discrete (f := UPD.Ising.val)).comp (measurable_pi_apply _)
        · exact (Measurable.of_discrete (f := UPD.Ising.val)).comp (measurable_pi_apply _)
      unfold UPD.Ising.expect
      refine Measurable.div ?_ ?_
      · exact Finset.measurable_sum _ fun ζ _ =>
          ((hweight.comp (hfill ζ))).mul (hF.comp (hfill ζ))
      · exact Finset.measurable_sum _ fun ζ _ => hweight.comp (hfill ζ)
    rw [integral_map measurable_T.aemeasurable hF.aestronglyMeasurable,
      integral_map measurable_T.aemeasurable hmeasE.aestronglyMeasurable]
    have hbind : μ.bind (isingSpecification (latticeGraph 2) 1 0 J (vol Λ)) = μ :=
      (Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob
        (γ := isingSpecification (latticeGraph 2) 1 0 J) (μ := μ)).1 hμGP (vol Λ)
    set κ : Kernel ((Fin 2 → ℤ) → Bool) ((Fin 2 → ℤ) → Bool) :=
      (isingSpecification (latticeGraph 2) 1 0 J (vol Λ)).comap id
        (cylinderEvents_le_pi (X := fun _ : Fin 2 → ℤ ↦ Bool)
          (Δ := ((vol Λ : Set (Fin 2 → ℤ))ᶜ))) with hκdef
    have hκ : ⇑κ = ⇑(isingSpecification (latticeGraph 2) 1 0 J (vol Λ)) := by
      simp [hκdef, Kernel.coe_comap]
    have hFT : Integrable (fun σ => F (T σ)) (μ.bind ⇑κ) := by
      rw [hκ, hbind]
      exact ⟨(hF.comp measurable_T).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
        (Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hC (T σ))⟩
    calc ∫ σ, F (T σ) ∂μ = ∫ σ, F (T σ) ∂(μ.bind ⇑κ) := by rw [hκ, hbind]
      _ = ∫ ω, ∫ σ, F (T σ) ∂(κ ω) ∂μ := Measure.integral_bind hFT
      _ = ∫ ω, UPD.Ising.expect J Λ (T ω) F ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hκ]
          rw [integral_isingSpecification, expect_T]


namespace UPDDobrushin

variable {S E : Type} [MeasurableSpace E]

/-- The kernel `π_Λ` of a Friedli–Velenik specification as a Mathlib kernel from `ℱ_{Λᶜ}`. -/
private def toKernel (γ : UPD.Specification S E) (Λ : Finset S) :
    Kernel[cylinderEvents ((Λ : Set S)ᶜ)] (S → E) (S → E) :=
  @Kernel.mk (S → E) (S → E) (cylinderEvents ((Λ : Set S)ᶜ)) _ (γ.kernel Λ)
    (Measurable.of_le_map <| iSup₂_le fun A hA =>
      MeasurableSpace.comap_le_iff_le_map.2 <| by
        rw [MeasurableSpace.map_comp]
        exact γ.measurable Λ A hA)

lemma toKernel_apply (γ : UPD.Specification S E) (Λ : Finset S) (ω : S → E) :
    toKernel γ Λ ω = γ.kernel Λ ω := rfl

/-- A Friedli–Velenik specification is a `GibbsMeasure` specification. -/
private def toSpec (γ : UPD.Specification S E) : Specification S E where
  toFun Λ := toKernel γ Λ
  isConsistent' := by
    intro Λ₁ Λ₂ h
    ext η A hA
    rw [Kernel.comp_apply' _ _ _ hA]
    exact γ.consistent Λ₁ Λ₂ h η A hA
  isMarkovKernel' Λ := ⟨fun ω => γ.isProbability Λ ω⟩
  isProper' Λ := by
    refine (Kernel.isProper_iff_inter_eq_indicator_mul cylinderEvents_le_pi).2 ?_
    intro A hA B hB x
    have := γ.isProbability Λ x
    have hBx := γ.proper Λ B hB x
    change γ.kernel Λ x (A ∩ B) = B.indicator 1 x * γ.kernel Λ x A
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx] at hBx
      rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      exact measure_inter_conull ((prob_compl_eq_zero_iff (cylinderEvents_le_pi _ hB)).2 hBx)
    · rw [Set.indicator_of_notMem hx] at hBx
      rw [Set.indicator_of_notMem hx, zero_mul]
      exact measure_mono_null Set.inter_subset_right hBx

lemma toSpec_apply (γ : UPD.Specification S E) (Λ : Finset S) (ω : S → E) :
    toSpec γ Λ ω = γ.kernel Λ ω := rfl

/-- A measure compatible with `π` in the sense of Friedli–Velenik is fixed by every kernel. -/
lemma bind_toSpec_eq (γ : UPD.Specification S E) {μ : Measure (S → E)}
    (hμ : γ.IsGibbsMeasure μ) (Λ : Finset S) : μ.bind (toSpec γ Λ) = μ := by
  ext A hA
  rw [Measure.bind_apply hA ((toSpec γ Λ).measurable.mono cylinderEvents_le_pi le_rfl).aemeasurable]
  exact hμ.2 Λ A hA

/-- Truncated difference of two finite values is at most the absolute real difference. -/
lemma sub_le_ofReal_abs {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a - b ≤ ENNReal.ofReal |a.toReal - b.toReal| := by
  rw [tsub_le_iff_right]
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal (|a.toReal - b.toReal| + b.toReal) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a.toReal - b.toReal)])
    _ = ENNReal.ofReal |a.toReal - b.toReal| + b :=
        by rw [ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb]

/-- Georgii's interdependence coefficient (8.5) is at most Friedli–Velenik's `c_ij`. -/
lemma interdep_le_dobrushinCoeff (γ : UPD.Specification S E) (i j : S) :
    Dobrushin.interdep (toSpec γ) i j ≤ γ.dobrushinCoeff i j := by
  unfold Dobrushin.interdep Dobrushin.unifDist
  refine iSup_le fun ζ => iSup_le fun η => iSup_le fun hζη => iSup_le fun A => iSup_le fun _ => ?_
  have := γ.isProbability {i} ζ
  have := γ.isProbability {i} η
  simp only [toSpec_apply]
  refine (sub_le_ofReal_abs (measure_ne_top _ _) (measure_ne_top _ _)).trans ?_
  unfold UPD.Specification.dobrushinCoeff
  exact le_iSup_of_le ζ (le_iSup_of_le η (le_iSup_of_le hζη (le_iSup_of_le A le_rfl)))

/-- Friedli–Velenik quasilocality makes `ω ↦ π_Λ(C | ω)` continuous for every cylinder `C`. -/
lemma continuous_kernel_cylinder [TopologicalSpace E] [DiscreteTopology E]
    (γ : UPD.Specification S E) (hq : γ.IsQuasilocal) (Λ : Finset S) {C : Set (S → E)}
    (hC : UPD.Specification.IsCylinder C) :
    Continuous fun ω => (γ.kernel Λ ω C).toReal := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Δ, hΔ⟩ := hq Λ C hC ω ε hε
  have hmem : {ω' : S → E | ∀ i ∈ Δ, ω' i = ω i} ∈ 𝓝 ω := by
    have hset : {ω' : S → E | ∀ i ∈ Δ, ω' i = ω i} = Set.pi (Δ : Set S) (fun i => {ω i}) := by
      ext ω'; simp [Set.mem_pi]
    rw [hset]
    exact set_pi_mem_nhds Δ.finite_toSet
      (fun i _ => (isOpen_discrete {ω i}).mem_nhds (Set.mem_singleton _))
  filter_upwards [hmem] with ω' hω'
  rw [Real.dist_eq]
  exact hΔ ω' hω'

/-- Friedli–Velenik quasilocality implies Georgii's quasilocality (2.23). -/
lemma isQuasilocal_toSpec [Fintype E] [DiscreteMeasurableSpace E]
    (γ : UPD.Specification S E) (hq : γ.IsQuasilocal) : (toSpec γ).IsQuasilocal := by
  classical
  letI : UniformSpace E := ⊥
  haveI : DiscreteTopology E := ⟨rfl⟩
  rw [Specification.isQuasilocal_iff_forall_mem_localFunctions]
  intro Λ f hf
  have hfm : Measurable (⇑f) :=
    measurable_of_mem_quasilocalFunctions (localFunctions_le_quasilocalFunctions hf)
  rw [mem_quasilocalFunctions_iff_continuous (Specification.measurable_action hfm)]
  obtain ⟨Δ, hΔ⟩ := mem_localFunctions.1 hf
  have hdep : DependsOn (⇑f) (Δ : Set S) :=
    (mem_localFunctionsOn.1 hΔ).dependsOn_of_cylinderEvents
  obtain ⟨g, hg⟩ := (dependsOn_iff_exists_comp (β := ℝ)).1 hdep
  have hact : (⇑(Specification.action (toSpec γ) Λ f) : (S → E) → ℝ) = fun ω =>
      ∑ x : ↥(Δ : Set S) → E,
        (γ.kernel Λ ω {ω' | ∀ i : (Δ : Set S), ω' i = x i}).toReal * g x := by
    funext ω
    have := γ.isProbability Λ ω
    rw [Specification.action_apply, hg, toSpec_apply]
    exact UPDIsing.integral_local_eq_sum' Δ g (γ.kernel Λ ω)
  rw [hact]
  refine continuous_finsetSum _ fun x _ => (continuous_kernel_cylinder γ hq Λ ?_).mul
    continuous_const
  refine ⟨Δ, fun ω ω' h => ?_⟩
  constructor
  · intro hω i; rw [← h i i.2]; exact hω i
  · intro hω i; rw [h i i.2]; exact hω i

end UPDDobrushin

open UPDDobrushin in
/-- **Dobrushin's uniqueness theorem, the form `UPD.H1`** (Friedli–Velenik Theorem 6.31,
at-most-one half; Georgii (8.7)): for a countable index set, a finite discrete spin set and a
quasilocal specification with Dobrushin constant below one, any two compatible measures are
equal. -/
theorem upd_H1 : UPD.H1 := by
  intro S E _ _ _ _ γ hq hc μ ν hμ hν
  have := hμ.1
  have := hν.1
  have hql := isQuasilocal_toSpec γ hq
  refine Dobrushin.eq_of_isDobrushin hql
    ⟨hql, γ.dobrushinConstant, hc, fun i => ?_⟩
    (fun i => bind_toSpec_eq γ hμ {i}) (fun i => bind_toSpec_eq γ hν {i})
  calc ∑' j, Dobrushin.interdep (toSpec γ) i j ≤ ∑' j, γ.dobrushinCoeff i j :=
        ENNReal.tsum_le_tsum fun j => interdep_le_dobrushinCoeff γ i j
    _ ≤ γ.dobrushinConstant := le_iSup (fun i => ∑' j, γ.dobrushinCoeff i j) i


/-- **Theorem A of the imported paper, unconditionally** (CP-27.1 without H1 and H2). -/
theorem upd_theorem_A : UPD.TheoremA := UPD.theorem_A upd_H1 upd_H2

/-- **Corollary B of the imported paper, unconditionally** (CP-27.2 without H1 and H2). -/
theorem upd_corollary_B : UPD.CorollaryB := UPD.corollary_B upd_H1 upd_H2

end Coelestis.CriticalPhenomena
