import Mathlib.Probability.BorelCantelli
import PaperLib.Probability.Percolation.KestenSupercritical
import PaperLib.Probability.Percolation.PlanarPeierls
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Finite enclosure criterion for Harris–Kesten (CP-17)

For Bernoulli bond percolation, mutually independent measurable events with probabilities
bounded below by a common positive constant occur infinitely often almost surely. If each
event forces the open cluster of a fixed vertex to be finite, the percolation probability
at that vertex vanishes. For the square lattice at density one half, this yields the
critical threshold when combined with PaperLib's supercritical upper bound.

The construction of the required events at density one half is a separate geometric step.
-/

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

open SimpleGraph MeasureTheory ProbabilityTheory Filter Combinatorics.Grid
open scoped ENNReal

/-- Independent enclosures of uniformly positive probability force local nonpercolation. -/
theorem bondTheta_eq_zero_of_independent_enclosures {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (x : V) (A : ℕ → Set (G.edgeSet → Bool))
    (hmeas : ∀ n, MeasurableSet (A n)) (hind : iIndepSet A (G.bondMeasure p))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hprob : ∀ n, ε ≤ G.bondMeasure p (A n))
    (henclose : ∀ n ω, ω ∈ A n → (G.bondCluster ω x).Finite) :
    G.bondTheta p x = 0 := by
  have hsum : (∑' n, G.bondMeasure p (A n)) = ∞ := by
    apply top_unique
    calc
      ∞ = (∑' _ : ℕ, ε) := (ENNReal.tsum_const_eq_top_of_ne_zero hε).symm
      _ ≤ _ := tsum_le_tsum hprob
  have hfull := measure_limsup_eq_one hmeas hind hsum
  have hmeasLim : MeasurableSet (limsup A atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hmeas _
  have hnull : G.bondMeasure p (limsup A atTop)ᶜ = 0 := by
    rw [measure_compl hmeasLim (by simp [hfull]), hfull, measure_univ, tsub_self]
  rw [bondTheta_def, measureReal_def, measure_mono_null _ hnull, ENNReal.toReal_zero]
  intro ω hω hLim
  obtain ⟨n, hn⟩ := (mem_limsup_iff_frequently_mem.mp hLim).exists
  exact (henclose n ω hn).not_infinite ((G.mem_bondInfClusterEvent x ω).mp hω)

/-- Events supported on pairwise disjoint blocks of Bernoulli bonds are mutually independent. -/
theorem iIndepSet_bondMeasure_of_disjoint_blocks {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (B : ℕ → Set G.edgeSet) (A : ℕ → Set (G.edgeSet → Bool))
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hsupport : ∀ n, @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (B n))
      (A n)) : iIndepSet A (G.bondMeasure p) := by
  classical
  let Z : G.edgeSet → (G.edgeSet → Bool) → Bool := fun e ω ↦ ω e
  have hZ : ∀ e, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  have hmeas : ∀ n, MeasurableSet (A n) := fun n ↦
    (TauCeti.Probability.blockSigma_le (Z := Z) (B n) (fun e _ ↦ hZ e)) _ (hsupport n)
  refine (iIndepSet_iff_meas_biInter hmeas).mpr fun t ↦ ?_
  induction t using Finset.induction_on with
  | empty => simp
  | @insert n t hnt ih =>
    let T := ⋃ k ∈ t, B k
    have hBT : Disjoint (B n) T := by
      refine Set.disjoint_left.mpr fun e hen heT ↦ ?_
      obtain ⟨k, hk, hek⟩ := Set.mem_iUnion₂.mp heT
      exact Set.disjoint_left.mp (hdisjoint (show n ≠ k from fun h ↦ hnt (h.symm ▸ hk))) hen hek
    have hleft := hsupport n
    have hright : @MeasurableSet _ (TauCeti.Probability.blockSigma Z T) (⋂ k ∈ t, A k) :=
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
        (TauCeti.Probability.blockSigma_mono
          (Z := Z) (Set.subset_iUnion₂ (s := fun k _ ↦ B k) k hk)) _ (hsupport k)
    have hi := TauCeti.Probability.indep_blockSigma_of_disjoint
      (Z := Z) (iIndepFun_eval_bernoulliProdMeasure (fun _ : G.edgeSet ↦ p)) hZ hBT
    have hprod : (G.bondMeasure p) (A n ∩ (⋂ k ∈ t, A k)) =
        (G.bondMeasure p) (A n) * (G.bondMeasure p) (⋂ k ∈ t, A k) :=
      (hi.indepSet_of_measurableSet hleft hright).measure_inter_eq_mul
    rw [Finset.set_biInter_insert, Finset.prod_insert hnt, hprod, ih]

/-- Closing the edge boundary of a finite set confines the open cluster of any vertex in it. -/
theorem square_bondCluster_finite_of_closed_boundary {ω : gridGraphZ2.edgeSet → Bool}
    {S : Set (ℤ × ℤ)} (hfin : S.Finite) {x : ℤ × ℤ} (hx : x ∈ S)
    (hclosed : ∀ e ∈ primalEdgeBoundary S, ω e = false) :
    (gridGraphZ2.bondCluster ω x).Finite := by
  have hwalk : ∀ {u v : ℤ × ℤ}, (gridGraphZ2.bondOpenGraph ω).Walk u v → u ∈ S → v ∈ S := by
    intro u v walk
    induction walk with
    | nil => exact id
    | @cons u w v hadj _ ih =>
      intro hu
      obtain ⟨hadjGrid, hopen⟩ := (gridGraphZ2.bondOpenGraph_adj ω u w).mp hadj
      apply ih
      by_contra hw
      have hmem : (⟨s(u, w), gridGraphZ2.mem_edgeSet.mpr hadjGrid⟩ : gridGraphZ2.edgeSet) ∈
          primalEdgeBoundary S :=
        mem_primalEdgeBoundary.mpr ⟨u, w, rfl, hu, hw⟩
      exact Bool.false_ne_true ((hclosed _ hmem).symm.trans hopen)
  refine hfin.subset fun y hy ↦ ?_
  obtain ⟨walk⟩ := (gridGraphZ2.mem_bondCluster ω x y).mp hy
  exact hwalk walk hx

/-- Disjointly supported events closing finite boundaries at density one half imply
nonpercolation at the origin of the square lattice. The finite set may depend on the configuration. -/
theorem harris_square_bondTheta_half_eq_zero_of_closed_boundaries
    (B : ℕ → Set gridGraphZ2.edgeSet) (A : ℕ → Set (gridGraphZ2.edgeSet → Bool))
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hsupport : ∀ n, @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (B n))
      (A n))
    {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hprob : ∀ n, ε ≤ gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩ (A n))
    (hclosed : ∀ n ω, ω ∈ A n → ∃ S : Set (ℤ × ℤ),
      S.Finite ∧ (0, 0) ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false) :
    (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ 0 = 0 := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hmeas : ∀ n, MeasurableSet (A n) := fun n ↦
    (TauCeti.Probability.blockSigma_le (B n) (fun e _ ↦ measurable_pi_apply e)) _ (hsupport n)
  have hzero := bondTheta_eq_zero_of_independent_enclosures gridGraphZ2 half (0, 0)
    A hmeas (iIndepSet_bondMeasure_of_disjoint_blocks gridGraphZ2 half B A hdisjoint hsupport)
    hε hprob (by
      intro n ω hω
      obtain ⟨S, hfin, hx, hboundary⟩ := hclosed n ω hω
      exact square_bondCluster_finite_of_closed_boundary hfin hx hboundary)
  have hiso : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> rfl
  rw [← hiso]
  exact (gridGraphZ2IsoIntLatticeTwo.bondTheta_eq half (0, 0)).trans hzero

/-- Critical nonpercolation at the origin suffices for threshold equality at every vertex. -/
theorem harrisKesten_square_bondCritProb_eq_half_of_origin_nonpercolation
    (hzero : (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ 0 = 0)
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  refine le_antisymm (bondCritProb_intLatticeGraph_two_le_half x) ?_
  rw [bondCritProb_def]
  apply le_csSup ((intLatticeGraph 2).bddAbove_image_bondTheta_eq_zero x)
  refine ⟨⟨1 / 2, by norm_num⟩, ?_, rfl⟩
  exact (bondTheta_intLatticeGraph_eq _ x).trans hzero

end Coelestis.CriticalPhenomena
