import Coelestis.QuantumFieldTheory.GoldstoneSoftSpectralWeight

/-!
# QF-11 · Zero-energy atom in a supplied weak spectral limit

The finite-volume field weights are squared order-parameter overlaps at
strictly positive excitation energies. Under a persistent connected pairing,
bounded charge and field weights and a vanishing first charge moment,
every fixed low-energy window carries asymptotic field weight at least
`b^2 / K`, as supplied by the soft spectral weight result. A finite positive
limiting measure agreeing with the finite spectra on a countable family of
continuous cutoffs therefore has an atom of at least that weight at zero.
The cutoffs are one on a shrinking neighborhood and zero outside a larger
shrinking neighborhood. Their integrals tend to the atomic mass by dominated
convergence.

Existence and dynamical identification of the limiting spectral measure
are inputs. This energy atom does not identify a relativistic one-particle
pole. The physical context is Goldstone, Salam and Weinberg, Phys. Rev.
127, 965 (1962), DOI 10.1103/PhysRev.127.965.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A continuous probe that is one up to radius `1/(k+1)` and zero from
radius `2/(k+1)` onwards on the nonnegative energy axis. -/
noncomputable def goldstoneSoftCutoff (k : ℕ) (x : ℝ≥0) : ℝ :=
  max 0 (min 1 (2 - ((k : ℝ) + 1) * x))

theorem goldstone_cutoff_tendsto_atom (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun k => ∫ x, goldstoneSoftCutoff k x ∂μ) atTop (𝓝 (μ.real {0})) := by
  let target := ({0} : Set ℝ≥0).indicator (fun _ => (1 : ℝ))
  have htarget : (∫ x, target x ∂μ) = μ.real {0} :=
    integral_indicator_one (measurableSet_singleton 0)
  rw [← htarget]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · apply Eventually.of_forall
    intro k
    have hcont : Continuous (goldstoneSoftCutoff k) := by
      unfold goldstoneSoftCutoff
      exact continuous_const.max
        (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    exact hcont.aestronglyMeasurable
  · exact Eventually.of_forall fun k => ae_of_all μ fun x => by
      change ‖max 0 (min 1 (2 - ((k : ℝ) + 1) * (x : ℝ)))‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)
  · exact integrable_const _
  · apply ae_of_all μ
    intro x
    by_cases hx : x = 0
    · subst x
      norm_num [target, goldstoneSoftCutoff]
    · have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.property (by
        exact fun he => hx (Subtype.ext he.symm))
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (x : ℝ))
      have hlarge : ∀ᶠ k : ℕ in atTop, target x = goldstoneSoftCutoff k x := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
        have hdiv : 2 / (x : ℝ) < (k : ℝ) + 1 := by linarith
        have hmul := (div_lt_iff₀ hxpos).mp hdiv
        have hnonpos : 2 - ((k : ℝ) + 1) * x ≤ 0 := by linarith
        simp [target, hx, goldstoneSoftCutoff,
          max_eq_left ((min_le_right _ _).trans hnonpos)]
      exact tendsto_const_nhds.congr' hlarge

theorem goldstone_atom_of_weak_field_spectrum {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ≥0) (q a : ∀ n, ι n → ℂ) {b K M : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hE : ∀ n i, 0 < E n i)
    (hpair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hcharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hfield : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hmoment : Tendsto (fun n => ∑ i, (E n i : ℝ) * ‖q n i‖ ^ 2) atTop (𝓝 0))
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hweak : ∀ k : ℕ, Tendsto (fun n => ∑ i, goldstoneSoftCutoff k (E n i) * ‖a n i‖ ^ 2)
      atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂μ))) :
    b ^ 2 / K ≤ μ.real {0} := by
  classical
  by_contra! hatom
  let c := (μ.real {0} + b ^ 2 / K) / 2
  have hc : c < b ^ 2 / K := by dsimp [c]; linarith
  have hcμ : c ≤ μ.real {0} := by
    apply ge_of_tendsto (goldstone_cutoff_tendsto_atom μ)
    apply Eventually.of_forall
    intro k
    let R := (k : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hcut : 0 < 1 / R := div_pos zero_lt_one hR
    have hsoft := goldstone_eventually_soft_field_weight (fun n i => (E n i : ℝ)) q a
      hb hK (fun n i => by exact_mod_cast hE n i) hpair hcharge hfield hmoment hcut hc
    apply ge_of_tendsto (hweak k)
    filter_upwards [hsoft] with n hn
    refine hn.trans ?_
    let soft := Finset.univ.filter (fun i : ι n => (E n i : ℝ) < 1 / R)
    change (∑ i ∈ soft, ‖a n i‖ ^ 2) ≤ _
    calc
      _ = ∑ i ∈ soft, goldstoneSoftCutoff k (E n i) * ‖a n i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : (E n i : ℝ) < 1 / R := (Finset.mem_filter.mp hi).2
        have hmul : R * (E n i : ℝ) < 1 := by
          rw [mul_comm]
          exact (lt_div_iff₀ hR).mp hi'
        have hnear : 1 ≤ 2 - R * (E n i : ℝ) := by linarith
        change ‖a n i‖ ^ 2 = max 0 (min 1 (2 - R * (E n i : ℝ))) * ‖a n i‖ ^ 2
        rw [min_eq_left hnear, max_eq_right zero_le_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => mul_nonneg (le_max_left _ _) (sq_nonneg _)
  dsimp [c] at hcμ
  linarith

end Coelestis.QuantumFieldTheory
