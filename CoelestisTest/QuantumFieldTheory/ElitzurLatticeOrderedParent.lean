import CoelestisStatements.QuantumFieldTheory.ElitzurLatticeOrderedParent

/-! A nonperiodic exhaustion of the noncompact countable real field.
The active interval omits the right endpoint, the boundary log weight
depends on that endpoint, and the arbitrary exterior value grows with
the volume. Each fixed marginal nevertheless has uniformly compact support.
The two weak selections along h = 1/(j+1) preserve the site sign action. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Classical Topology ENNReal

namespace Coelestis.QuantumFieldTheory

example :
    ∃ ω : ProbabilityMeasure (ℕ → ℝ), ∀ x : ℕ,
      MeasurePreserving (fun p : ℕ → ℝ => fun c => if x = c then -p c else p c)
        (ω : Measure (ℕ → ℝ)) (ω : Measure (ℕ → ℝ)) := by
  let X : ℕ → Type := fun _ => ℝ
  let foot : ℕ → Finset ℕ := fun c => {c}
  let Λ := fun n => Finset.range (n + 1)
  let core := Finset.range
  let outside : ℕ → ℕ → ℝ := fun n _ => n
  let negEquiv : ℝ ≃ᵐ ℝ :=
    { toFun := fun r => -r
      invFun := fun r => -r
      left_inv := neg_neg
      right_inv := neg_neg
      measurable_toFun := measurable_id.neg
      measurable_invFun := measurable_id.neg }
  let rot : ℕ → ℝ → (c : ℕ) → X c ≃ᵐ X c :=
    fun x _ c => if x = c then negEquiv else MeasurableEquiv.refl _
  let z (n : ℕ) : ExhaustionField X foot (Λ n) := fun _ => 0
  let ref (n : ℕ) := Measure.dirac (z n)
  let bulk (n : ℕ) : ExhaustionField X foot (Λ n) → ℝ := fun _ => 0
  let source (t : ℝ) (n : ℕ) : ExhaustionField X foot (Λ n) → ℝ := fun _ => t
  let edge (n : ℕ) : {c : {c : ℕ // foot c ⊆ Λ n} // Disjoint (foot c.1) (core n)} :=
    ⟨⟨n, by simp [foot, Λ]⟩, by simp [foot, core]⟩
  let boundary (n : ℕ) : ExhaustionBoundary X foot (Λ n) (core n) → ℝ := fun q => q (edge n)
  let W (t : ℝ) (n : ℕ) := exhaustionLogWeight (bulk n) (source t n) (boundary n)
  let _ : ∀ n, IsProbabilityMeasure (ref n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (Measure.dirac (z n)))
  have hSub (n : ℕ) : core n ⊆ Λ n := Finset.range_mono (Nat.le_succ n)
  have hExhaust (x : ℕ) : ∀ᶠ n in atTop, x ∈ core n :=
    (eventually_ge_atTop (x + 1)).mono fun n hn => Finset.mem_range.mpr hn
  have hLocal (x : ℕ) (b : ℝ) (c : ℕ) (hx : x ∉ foot c) (y : X c) :
      rot x b c y = y := by
    have hx' : x ≠ c := by simpa [foot] using hx
    simp [rot, hx']
  have hCont (x : ℕ) (b : ℝ) (c : ℕ) : Continuous (rot x b c) := by
    by_cases hc : x = c
    · simp only [rot, ite_eq_left hc]
      change Continuous (fun r : ℝ => -r)
      exact continuous_id.neg
    · simp only [rot, ite_eq_right hc]
      exact continuous_id
  have hAction (x c : ℕ) : Measurable (fun p : ℝ × X c => rot x p.1 c p.2) := by
    by_cases hc : x = c
    · simp only [rot, ite_eq_left hc]
      change Measurable (fun p : ℝ × ℝ => -p.2)
      exact measurable_snd.neg
    · simp only [rot, ite_eq_right hc]
      exact measurable_snd
  have hL (t : ℝ) (n : ℕ) : Measurable (W t n) := by
    have hEval : Measurable (fun p : ExhaustionField X foot (Λ n) => p (edge n).1) :=
      measurable_pi_apply (edge n).1
    change Measurable (fun p : ExhaustionField X foot (Λ n) => 0 + t + p (edge n).1)
    simpa only [zero_add, Function.comp_def] using (measurable_const_add t).comp hEval
  have hW (t : ℝ) (n : ℕ) : Integrable (fun p => Real.exp (W t n p)) (ref n) :=
    integrable_dirac (by simp)
  have hRef (n x : ℕ) (b : ℝ) (hx : x ∈ core n) :
      MeasurePreserving (exhaustionInteriorGauge foot (Λ n) (core n) rot x b) (ref n) (ref n) := by
    let T := exhaustionInteriorGauge foot (Λ n) (core n) rot x b
    refine ⟨T.measurable, ?_⟩
    change (Measure.dirac (z n)).map T = _
    rw [Measure.map_dirac' T.measurable (z n)]
    congr 1
    funext c
    simp only [T, exhaustionInteriorGauge, ite_eq_left hx]
    change rot x b c.1 (z n c) = z n c
    by_cases hc : x = c.1 <;> simp [rot, hc, negEquiv, z]
  have hTilt (t : ℝ) (n : ℕ) : (ref n).tilted (W t n) = ref n := by
    rw [tilted_congr (ae_eq_dirac (W t n))]
    exact tilted_const (ref n) (W t n (z n))
  have hTight (c : ℕ) : IsTightMeasureSet (range fun tn : ℝ × ℕ =>
      ((ref tn.2).tilted (W tn.1 tn.2)).map (fun p => exhaustionFill foot (Λ tn.2) (outside tn.2) p c)) := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    refine ⟨Icc 0 (c : ℝ), isCompact_Icc, ?_⟩
    rintro _ ⟨⟨t, n⟩, rfl⟩
    have hM : Measurable (fun p : ExhaustionField X foot (Λ n) => exhaustionFill foot (Λ n) (outside n) p c) := by
      by_cases hc : foot c ⊆ Λ n
      · simpa [exhaustionFill, hc] using (measurable_pi_apply (⟨c, hc⟩ : {c // foot c ⊆ Λ n}))
      · simp [exhaustionFill, hc]
    change (((ref n).tilted (W t n)).map (fun p => exhaustionFill foot (Λ n) (outside n) p c))
      (Icc 0 (c : ℝ))ᶜ ≤ ε
    rw [hTilt, show ref n = Measure.dirac (z n) from rfl, Measure.map_dirac' hM (z n)]
    have hIn : exhaustionFill foot (Λ n) (outside n) (z n) c ∈ Icc 0 (c : ℝ) := by
      by_cases hc : foot c ⊆ Λ n
      · simp [exhaustionFill, hc, z]
      · have hn : n ≤ c := by
          simp only [foot, Finset.singleton_subset_iff, Λ, Finset.mem_range, not_lt] at hc
          omega
        simp [exhaustionFill, hc, outside, Nat.cast_le.mpr hn]
    have hNot : exhaustionFill foot (Λ n) (outside n) (z n) c ∉ (Icc 0 (c : ℝ))ᶜ := by
      intro hx
      change ¬ exhaustionFill foot (Λ n) (outside n) (z n) c ∈ Icc 0 (c : ℝ) at hx
      exact hx hIn
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem hNot]
    exact hε.le
  obtain ⟨laws, _, hExists, hOrdered⟩ :=
    elitzur_lattice_exhaustion_ordered_limit (Measure.dirac (0 : ℝ)) foot Λ core hSub hExhaust
      outside rot hLocal hCont hAction ref bulk source boundary hL hW hRef
      (fun _ _ _ _ _ => rfl) (fun _ _ ε hε => by simp [source, hε.not_ge]) hTight
  let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  choose fixed hFixed using fun j => hExists (h j)
  obtain ⟨⟨ω, ψ, hψ, hWeak⟩, hEvery⟩ :=
    hOrdered h tendsto_one_div_add_atTop_nhds_zero_nat fixed hFixed
  refine ⟨ω, fun x => ?_⟩
  have hEq : (fun p : ℕ → ℝ => fun c => rot x 0 c (p c)) =
      (fun p : ℕ → ℝ => fun c => if x = c then -p c else p c) := by
    funext p c
    by_cases hc : x = c <;> simp [rot, hc, negEquiv]
  rw [← hEq]
  exact (hEvery ω ψ hψ hWeak x).1 0

end Coelestis.QuantumFieldTheory
