import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import PaperLib.Combinatorics.Grid.Polyomino
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Toward Harris nonpercolation at `p = 1/2`: ergodicity and Zhang's probabilistic steps (CP-17)

Harris's theorem says that for Bernoulli bond percolation on the square lattice at density
`1/2`, the open cluster of the origin is almost surely finite. Together with PaperLib's
supercritical bound (CP-17.1) and CP-43.5 it gives the Harris–Kesten threshold `p_c = 1/2`.

**Chosen route: Zhang's argument.** Suppose `θ(1/2) > 0`. Then an infinite open cluster exists
almost surely. For a large box, the four increasing events "some vertex of the left (right, top,
bottom) side is joined to infinity outside the box" have equal probability by the symmetries of
the lattice and their union has probability close to one; the Harris–FKG square-root trick makes
each of them likely. The same holds for the four dual events at the self-dual density `1/2`. With
positive probability two primal arms leave the left and right sides and two dual arms leave the
top and bottom sides. Uniqueness of the infinite primal cluster joins the primal arms, and this
path separates the two dual arms, contradicting uniqueness of the infinite dual cluster.

**This file proves the following self-contained pieces.**

* `measureReal_eq_zero_or_one_of_coordinate_shift_invariant`: an abstract mixing 0–1 law. Let `μ`
  be a probability measure on `ι → Bool` under which the coordinates are independent. Let
  `T n : ι → ι` be maps whose coordinate pullbacks preserve `μ` and whose orbits `n ↦ T n i` are
  injective. A measurable event invariant under every pullback has probability `0` or `1`.
  Proof: approximate the event by a cylinder (Mathlib's measurable-cylinder approximation), move
  the cylinder's finite support off itself by some `T n`, and use independence of disjoint
  coordinate blocks to get `P(A) = P(A)^2` up to an arbitrarily small error.
* `bernoulliHomMeasure_real_eq_zero_or_one_of_shift_invariant`: the same for the homogeneous
  Bernoulli product, with injective `T n`.
* `squareEdgeShift`, `squareEdgeShift_injective`, `squareEdgeShift_orbit_injective` and
  `square_bondMeasure_real_eq_zero_or_one_of_shift_invariant`: ergodicity of Bernoulli bond
  percolation on `ℤ²` under horizontal lattice translations.
* `one_sub_pow_card_le_of_isUpperSet_of_measureReal_eq`: if `k` increasing events have a common
  probability `a`, then `(1 - a)^k ≤ 1 - P(union)` (the equal-probability square-root trick).
* `one_sub_sum_le_measureReal_biInter`: union bound for a finite intersection of events.
* `bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondTheta_pos`: if `θ(p, x) > 0` on a countable
  graph, an infinite open cluster exists almost surely.

**Not covered (what remains for `θ(1/2) = 0`).**

1. *Uniqueness* (Burton–Keane): for `0 < p < 1` there is almost surely at most one infinite open
   cluster of Bernoulli bond percolation on `ℤ²`. This needs the measurability and translation
   invariance of the events "exactly `k` infinite clusters" (then ergodicity from this file makes
   their number almost surely constant), a finite-energy local modification argument excluding
   `2 ≤ k < ∞`, and the trifurcation counting argument excluding `k = ∞`.
2. *Arm events and symmetry*: definitions of the four primal and four dual arm events of a box,
   their measurability and monotonicity, and their equal probabilities under the rotation and
   reflection automorphisms of `ℤ²` and the planar duality map at `p = 1/2`. (These are
   constructed in `Coelestis.CriticalPhenomena.HarrisArmBound`.)
3. *Planar separation*: an open primal path joining the left and right arms separates the top dual
   arm from the bottom dual arm in the dual lattice.

The present pieces do not use these, and `θ(1/2) = 0` is not claimed here.
-/

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid
open scoped symmDiff ENNReal

/-! ### A mixing zero–one law for coordinate shifts -/

/-- **Mixing zero–one law.** Let `μ` be a probability measure on `ι → Bool` with independent
coordinates. Let `T n : ι → ι` (`n : ℕ`) be maps whose coordinate pullbacks preserve `μ` and whose
orbits `n ↦ T n i` are injective. A measurable event invariant under every pullback has
probability `0` or `1`. -/
theorem measureReal_eq_zero_or_one_of_coordinate_shift_invariant {ι : Type*}
    (μ : Measure (ι → Bool)) [IsProbabilityMeasure μ]
    (hindep : iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ ω i) μ)
    (T : ℕ → ι → ι)
    (hmap : ∀ n, μ.map (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) = μ)
    (horbit : ∀ i, Function.Injective (fun n ↦ T n i))
    {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ n, (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' A = A) :
    μ.real A = 0 ∨ μ.real A = 1 := by
  classical
  have hΦ : ∀ n, Measurable (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) :=
    fun n ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (T n i)
  have hpres : ∀ n (X : Set (ι → Bool)), MeasurableSet X →
      μ.real ((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' X) = μ.real X := by
    intro n X hX
    rw [← map_measureReal_apply (hΦ n) hX, hmap n]
  have hbound : ∀ δ : ℝ, 0 < δ → μ.real A * (1 - μ.real A) ≤ 4 * δ := by
    intro δ hδ
    -- Approximate `A` by a measurable cylinder.
    obtain ⟨B, hBcyl, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) (isSetRing_measurableCylinders (α := fun _ : ι ↦ Bool))
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.mpr hδ)
    have hBA' : μ.real (B ∆ A) < δ := ENNReal.toReal_lt_of_lt_ofReal hBA
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders B).mp hBcyl
    -- Move the finite support `s` off itself.
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Disjoint (s : Set ι) (T n '' (s : Set ι)) := by
      have hfin : {n : ℕ | ∃ i ∈ s, T n i ∈ s}.Finite := by
        refine (Set.Finite.biUnion s.finite_toSet fun i _ ↦
          Set.Finite.biUnion s.finite_toSet fun j _ ↦
            Set.Subsingleton.finite (s := {n : ℕ | T n i = j}) fun a ha b hb ↦
              horbit i ((show T a i = j from ha).trans (show T b i = j from hb).symm)).subset ?_
        rintro m ⟨i, hi, hj⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr hi)
          (Set.mem_biUnion (Finset.mem_coe.mpr hj) rfl)
      obtain ⟨m, hm⟩ := hfin.infinite_compl.nonempty
      refine ⟨m, Set.disjoint_left.mpr ?_⟩
      rintro _ hj ⟨i, hi, rfl⟩
      exact (Set.mem_compl_iff _ _).mp hm ⟨i, hi, hj⟩
    -- The cylinder and its shift are independent.
    have hBblock : MeasurableSet[TauCeti.Probability.blockSigma
        (fun (i : ι) (ω : ι → Bool) ↦ ω i) (s : Set ι)] (cylinder s S) := by
      rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
      exact MeasurableSpace.measurableSet_comap.mpr ⟨S, hS, rfl⟩
    have hB'block : MeasurableSet[TauCeti.Probability.blockSigma
        (fun (i : ι) (ω : ι → Bool) ↦ ω i) (T n '' (s : Set ι))]
        ((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) := by
      rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
      have hh : Measurable (fun (η : ↥(T n '' (s : Set ι)) → Bool) (j : ↥s) ↦
          η ⟨T n j, Set.mem_image_of_mem (T n) (Finset.mem_coe.mpr j.2)⟩) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply _
      exact MeasurableSpace.measurableSet_comap.mpr ⟨_, hh hS, rfl⟩
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
      (μ := μ) (Z := fun (i : ι) (ω : ι → Bool) ↦ ω i) hindep
      (fun i ↦ measurable_pi_apply i) hn
    have hmul : μ (cylinder s S ∩ (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) =
        μ (cylinder s S) * μ ((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) :=
      (hind.indepSet_of_measurableSet hBblock hB'block).measure_inter_eq_mul
    have hBm := MeasurableSet.cylinder (α := fun _ : ι ↦ Bool) s (S := S) hS
    have hB'm : MeasurableSet ((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) :=
      hΦ n hBm
    have hb : μ.real ((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) =
        μ.real (cylinder s S) := hpres n _ hBm
    have hprod : μ.real (cylinder s S ∩
        (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) =
        μ.real (cylinder s S) * μ.real (cylinder s S) := by
      simp only [measureReal_def, hmul, ENNReal.toReal_mul] at hb ⊢
      rw [hb]
    -- The shifted cylinder approximates `A` equally well.
    have hB'A : μ.real (((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) ∆ A) < δ := by
      have hpre : ((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) ∆ A =
          (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' (cylinder s S ∆ A) := by
        rw [Set.preimage_symmDiff, hinv n]
      rw [hpre, hpres n _ (hBm.symmDiff hA)]
      exact hBA'
    have h1 : |μ.real A - μ.real (cylinder s S)| < δ := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
        hBm.nullMeasurableSet).trans_lt ?_
      rwa [symmDiff_comm]
    have h2 : |μ.real A - μ.real (cylinder s S ∩
        (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S)| < 2 * δ := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
        (hBm.inter hB'm).nullMeasurableSet).trans_lt ?_
      have hsub : A ∆ (cylinder s S ∩ (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) ⊆
          (cylinder s S ∆ A) ∪
            (((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) ∆ A) := by
        intro ω hω
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
        tauto
      calc μ.real (A ∆ (cylinder s S ∩
            (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S))
          ≤ μ.real ((cylinder s S ∆ A) ∪
              (((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) ∆ A)) :=
            measureReal_mono hsub
        _ ≤ μ.real (cylinder s S ∆ A) +
              μ.real (((fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' cylinder s S) ∆ A) :=
            measureReal_union_le _ _
        _ < δ + δ := add_lt_add hBA' hB'A
        _ = 2 * δ := by ring
    rw [hprod] at h2
    have ha0 : 0 ≤ μ.real A := measureReal_nonneg
    have hb0 : 0 ≤ μ.real (cylinder s S) := measureReal_nonneg
    have ha1 : μ.real A ≤ 1 := measureReal_le_one
    have hb1 : μ.real (cylinder s S) ≤ 1 := measureReal_le_one
    have h1' := abs_lt.mp h1
    have h2' := abs_lt.mp h2
    have hba : μ.real (cylinder s S) - μ.real A ≤ δ := by linarith [h1'.1]
    have H1 : (μ.real (cylinder s S) - μ.real A) * (μ.real (cylinder s S) + μ.real A) ≤
        δ * (μ.real (cylinder s S) + μ.real A) :=
      mul_le_mul_of_nonneg_right hba (by linarith)
    have H2 : δ * (μ.real (cylinder s S) + μ.real A) ≤ δ * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    nlinarith [H1, H2, h2'.2]
  have hc0 : 0 ≤ μ.real A * (1 - μ.real A) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.mpr measureReal_le_one)
  have hc : μ.real A * (1 - μ.real A) = 0 := by
    refine le_antisymm ?_ hc0
    by_contra hpos
    push_neg at hpos
    have hsmall := hbound (μ.real A * (1 - μ.real A) / 8) (div_pos hpos (by norm_num))
    linarith
  rcases mul_eq_zero.mp hc with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- **Ergodicity of homogeneous Bernoulli products under injective coordinate shifts.** If the maps
`T n` are injective and every orbit `n ↦ T n i` is injective, a measurable event invariant under
all pullbacks `ω ↦ ω ∘ T n` has probability `0` or `1`. -/
theorem bernoulliHomMeasure_real_eq_zero_or_one_of_shift_invariant {ι : Type*}
    (p : unitInterval) (T : ℕ → ι → ι) (hinj : ∀ n, Function.Injective (T n))
    (horbit : ∀ i, Function.Injective (fun n ↦ T n i))
    {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ n, (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' A = A) :
    (bernoulliHomMeasure ι p).real A = 0 ∨ (bernoulliHomMeasure ι p).real A = 1 :=
  measureReal_eq_zero_or_one_of_coordinate_shift_invariant (bernoulliHomMeasure ι p)
    (iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ p)) T
    (fun n ↦ SimpleGraph.map_precomp_bernoulliHomMeasure (hinj n) p) horbit hA hinv

/-! ### Horizontal translations of the square lattice -/

/-- Horizontal translation by `n` lattice units, acting on the bonds of the square lattice. -/
def squareEdgeShift (n : ℕ) (e : gridGraphZ2.edgeSet) : gridGraphZ2.edgeSet :=
  (gridTranslateIso ((n : ℤ), 0)).toHom.mapEdgeSet e

/-- Each horizontal translation is injective on bonds. -/
theorem squareEdgeShift_injective (n : ℕ) : Function.Injective (squareEdgeShift n) :=
  Hom.mapEdgeSet.injective (gridTranslateIso ((n : ℤ), 0)).toHom
    (gridTranslateIso ((n : ℤ), 0)).injective

/-- Distinct horizontal translations move a given bond to distinct bonds. -/
theorem squareEdgeShift_orbit_injective (e : gridGraphZ2.edgeSet) :
    Function.Injective (fun n : ℕ ↦ squareEdgeShift n e) := by
  intro n m hnm
  have hval : Sym2.map (fun v : ℤ × ℤ ↦ v + ((n : ℤ), 0)) (e : Sym2 (ℤ × ℤ)) =
      Sym2.map (fun v : ℤ × ℤ ↦ v + ((m : ℤ), 0)) (e : Sym2 (ℤ × ℤ)) :=
    congrArg Subtype.val hnm
  have key : ∀ z : Sym2 (ℤ × ℤ), Sym2.map (fun v : ℤ × ℤ ↦ v + ((n : ℤ), 0)) z =
      Sym2.map (fun v : ℤ × ℤ ↦ v + ((m : ℤ), 0)) z → n = m := by
    intro z
    refine Sym2.ind (motive := fun z : Sym2 (ℤ × ℤ) ↦
      Sym2.map (fun v : ℤ × ℤ ↦ v + ((n : ℤ), 0)) z =
        Sym2.map (fun v : ℤ × ℤ ↦ v + ((m : ℤ), 0)) z → n = m) (fun u v huv ↦ ?_) z
    have huv' : s(u + ((n : ℤ), 0), v + ((n : ℤ), 0)) =
        s(u + ((m : ℤ), 0), v + ((m : ℤ), 0)) := huv
    rcases Sym2.eq_iff.mp huv' with ⟨hu, -⟩ | ⟨hu, hv⟩
    · have hfst : (u.1 + n : ℤ) = u.1 + m := by simpa using congrArg Prod.fst hu
      omega
    · have hfst₁ : (u.1 + n : ℤ) = v.1 + m := by simpa using congrArg Prod.fst hu
      have hfst₂ : (v.1 + n : ℤ) = u.1 + m := by simpa using congrArg Prod.fst hv
      omega
  exact key _ hval

/-- **Ergodicity of square-lattice bond percolation.** A measurable event invariant under every
horizontal lattice translation has probability `0` or `1` at every density. -/
theorem square_bondMeasure_real_eq_zero_or_one_of_shift_invariant (p : unitInterval)
    {A : Set (gridGraphZ2.edgeSet → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ n : ℕ, (fun (ω : gridGraphZ2.edgeSet → Bool) (e : gridGraphZ2.edgeSet) ↦
      ω (squareEdgeShift n e)) ⁻¹' A = A) :
    (gridGraphZ2.bondMeasure p).real A = 0 ∨ (gridGraphZ2.bondMeasure p).real A = 1 :=
  bernoulliHomMeasure_real_eq_zero_or_one_of_shift_invariant p squareEdgeShift
    squareEdgeShift_injective squareEdgeShift_orbit_injective hA hinv

/-! ### Probabilistic steps of Zhang's argument -/

/-- **Equal-probability square-root trick.** If increasing events `A j` (`j ∈ s`) all have the
same probability `a`, then `(1 - a)^|s| ≤ 1 - P(⋃ j ∈ s, A j)`. -/
theorem one_sub_pow_card_le_of_isUpperSet_of_measureReal_eq {ι α : Type*} [Countable ι]
    (p : ι → unitInterval) (s : Finset α) {A : α → Set (ι → Bool)}
    (hA : ∀ j ∈ s, IsUpperSet (A j)) (hmA : ∀ j ∈ s, MeasurableSet (A j)) {a : ℝ}
    (heq : ∀ j ∈ s, (bernoulliProdMeasure p).real (A j) = a) :
    (1 - a) ^ s.card ≤ 1 - (bernoulliProdMeasure p).real (⋃ j ∈ s, A j) := by
  calc (1 - a) ^ s.card = ∏ _j ∈ s, (1 - a) := (Finset.prod_const _).symm
    _ = ∏ j ∈ s, (1 - (bernoulliProdMeasure p).real (A j)) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [heq j hj]
    _ ≤ 1 - (bernoulliProdMeasure p).real (⋃ j ∈ s, A j) :=
        prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet p s hA hmA

/-- **Union bound for intersections.** For finitely many measurable events,
`P(⋂ j ∈ s, E j) ≥ 1 - ∑ j ∈ s, (1 - P(E j))`. -/
theorem one_sub_sum_le_measureReal_biInter {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset α) {E : α → Set Ω}
    (hE : ∀ j ∈ s, MeasurableSet (E j)) :
    1 - ∑ j ∈ s, (1 - μ.real (E j)) ≤ μ.real (⋂ j ∈ s, E j) := by
  have hcompl : (⋂ j ∈ s, E j)ᶜ = ⋃ j ∈ s, (E j)ᶜ := by
    simp only [Set.compl_iInter]
  have hmeas : MeasurableSet (⋂ j ∈ s, E j) := Finset.measurableSet_biInter s hE
  have hunion := measureReal_biUnion_finset_le (μ := μ) s (fun j ↦ (E j)ᶜ)
  rw [← hcompl, probReal_compl_eq_one_sub hmeas] at hunion
  have hsum : ∑ j ∈ s, μ.real (E j)ᶜ = ∑ j ∈ s, (1 - μ.real (E j)) :=
    Finset.sum_congr rfl fun j hj ↦ probReal_compl_eq_one_sub (hE j hj)
  linarith

/-- **Positive percolation probability gives an infinite cluster almost surely.** On a countable
graph, if the open cluster of some vertex is infinite with positive probability, then some open
cluster is infinite with probability one. -/
theorem bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondTheta_pos {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (x : V) (hθ : 0 < G.bondTheta p x) :
    (G.bondMeasure p).real G.bondGlobalInfEvent = 1 := by
  rcases G.bondMeasure_real_bondGlobalInfEvent_eq_zero_or_one p with h0 | h1
  · exfalso
    have hle : G.bondTheta p x ≤ (G.bondMeasure p).real G.bondGlobalInfEvent := by
      rw [bondTheta_def]
      exact measureReal_mono fun ω hω ↦
        (G.mem_bondGlobalInfEvent ω).mpr ⟨x, (G.mem_bondInfClusterEvent x ω).mp hω⟩
    linarith
  · exact h1

end Coelestis.CriticalPhenomena
