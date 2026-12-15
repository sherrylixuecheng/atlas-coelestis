-- YangMillsTarget snapshot of `lattice/StrongCoupling.lean` (working repository); text identical to the source except this line and the import lines.
import StrongSpec2
import YangMillsTarget.Controls.Support.ConstantLimit

/-! # Strong coupling for Wilson lattice gauge theory: statements and first lemmas

Setting: the periodic four-dimensional lattice of side `l` of `YangMillsTarget/WilsonLattice.lean`, gauge group a closed
subgroup of `U(n+1)`, Wilson action `Σ_p (1 - Re tr U_p / (n+1))`, law `exp (-β · action)` against the product
of a probability measure `haar` on the group, normalized. Everything is at FIXED lattice spacing and FIXED
coupling `β`; no continuum limit is taken or implied. (Osterwalder–Seiler 1978; Seiler, LNP 159.)

## Statements (section 6; `def … : Prop`, not proved here)

* `StrongCouplingAreaLaw`, `UniformAreaLaw`: `|⟨tr hol (R × S rectangle)⟩| ≤ K (cβ)^(R S)` for `0 ≤ β ≤ β₀`,
  `2R ≤ l`, `2S ≤ l`, under `CentreActs`.
* `StrongCouplingClustering`: `|⟨AB⟩ - ⟨A⟩⟨B⟩| ≤ K |SA| ‖A‖ ‖B‖ (cβ)^d`.

## Proved here (no `sorry`, no axioms beyond the three standard ones)

* `wilsonLaw_zero`, `integral_wilsonLaw`: the law at `β = 0`; expectations as weighted integrals.
* `integral_wilsonLaw_translate`, `integral_wilsonLaw_eq_zero_of_phase`: invariance and the selection rule.
* `holonomy_twist`, `plaquette_twist`, `wilsonEnergy_twist`: centre twists; `loop_expectation_eq_zero`
  (centre selection rule at every `β`), `polyakov_expectation_eq_zero`.
* `integral_entry_eq_zero` (`∫ U dHaar = 0`), `link_expectation_eq_zero_of_beta_zero`,
  `rectangle_expectation_eq_zero_of_beta_zero`.
* `weight_eq_sum`, `partition_eq_polymer`, `expectation_eq_polymer`: the high-temperature expansion with
  activities `0 ≤ ρ ≤ exp (2β) - 1`; `polymer_partial_sum_le` (ratios of partition functions are at most 1);
  `polymer_term_eq_zero` (selection rule for the terms of the expansion of a Wilson loop).
* `loop_expectation_norm_le`: `|⟨tr hol⟩| ≤ n + 1` uniformly in `l`, `β`, the loop.
* `integral_mul_of_dependsOn_disjoint`: independence under the product measure.
* `uniformAreaLaw_at_beta_zero`, `clustering_at_beta_zero`: the two statements hold at `β = 0`.

## Attack on the statements

1. `β = 0`. For `R S ≥ 1` the bound of (a) is `K · 0 = 0`, so (a) asserts that the expectation vanishes
   exactly. It does (`rectangle_expectation_eq_zero_of_beta_zero`), but only because of `CentreActs`: for the
   trivial group the trace is `n + 1` and (a) is false. More precisely at `β = 0` the weaker hypothesis "the
   defining representation has no invariant vector" would do; for `β > 0` it would not (point 4).
   For `R S = 0` the loop is a backtracking path, the trace is `n + 1`, and the bound is `K (cβ)^0 = K`:
   so `K ≥ n + 1` is forced in `AreaLawFor`, and `K ≥ 1` in `UniformAreaLaw`. Not vacuous, not contradictory.
   (b) at `β = 0`, `d ≥ 1`: the bound is `0` and the covariance vanishes (`clustering_at_beta_zero`);
   `d = 0`: the bound is `K |SA| a b`, true for `K ≥ 2` when `SA ≠ ∅`, and `0 = 0` when `SA = ∅` (`A` constant).
2. Loops wrapping the torus. `rectangle i j R S` with `R ≡ 0 mod l` is two Polyakov lines; with `R = 2l` and
   centre `Z₂` each line is centre-neutral and the expectation at `β = 0` is not zero (for `SU(2)` it is
   `tr (E[P²] V E[P'⁻²] V⁻¹) = (-1/2)² · 2 = 1/2`), so a statement for all `R, S` would be FALSE. Hence `2R ≤ l`, `2S ≤ l`. (What the proof needs is `R ≤ l` and `2S ≤ l` or the
   reverse: the minimal spanning surface on the torus has area `min(R, l-R) · min(S, l-S)` when `R, S ≤ l`.)
   `l = 1` forces `R = S = 0`. At `l = 1` a plaquette is a commutator `U_i U_j U_i⁻¹ U_j⁻¹`, whose trace
   does not have zero Haar expectation: without the size condition (a) fails at `β = 0` already for `R = S = 1`.
3. Degenerate loops. `i = j` gives a backtracking path with trace `n + 1`: excluded by `i ≠ j`.
4. Groups with trivial centre (`SO(3)`, `G₂`, adjoint images): for `β > 0` the fundamental loop is screened:
   a tube of plaquettes along the perimeter contributes of order `β^(c · perimeter)`, a perimeter law, so (a)
   is FALSE for them for large loops. Hence `CentreActs`. For the same reason (a) is about the loop in the
   defining representation only; for other characters the condition is that the centre element acts by
   `ω ≠ 1` in that representation (N-ality).
5. Normalization. The trace is not normalized: `UniformAreaLaw` carries the factor `n + 1`. The action is
   normalized (`Re tr / (n+1)`), so `|β (1 ± Re tr/(n+1))| ≤ 2β` for every group: this is why `β₀` and `c` can
   be universal. With the unnormalized action `β Re tr` they would depend on `n`.
6. Junk integrals. The Bochner integral of a non-integrable function is `0`. In (a) the integrand is
   continuous and bounded, in (b) `A`, `B` are measurable and bounded, and the law is a probability measure
   (`wilsonLaw_prob`), so no integral is junk. The hypothesis `IsProbabilityMeasure haar` matters: for an
   infinite measure the partition function is a junk `0` and `wilsonLaw` is the zero measure.
7. The single-link measure. (b) holds for ANY probability measure on the group (it is a high-temperature
   statement about a product measure perturbed by a bounded local interaction; neither invariance nor gauge
   invariance of `A`, `B` is used). (a) needs invariance under translation by the central element; left
   invariance is assumed, and with probability it determines `haar` (the Haar measure of the compact group).
8. The distance in (b). A plaquette has diameter 1 in the maximum norm and 2 in the `ℓ¹` norm; a chain of `m`
   plaquettes joins sets at max-distance at most `m`. So the exponent `d` is right for `siteDist`, and would
   be WRONG (too strong by a factor up to 2) for the `ℓ¹` distance. The distance is taken between all end
   sites of the links, not between base points (an off-by-one in `d` is not absorbed by `K` as `β → 0`).
9. Negative `β`. The statements are for `0 ≤ β`; the proofs work for `|β| ≤ β₀` with `(c|β|)` (take
   `ρ = exp (β (t - 1)) - 1`-type activities of one sign), but this is not claimed.
10. What the statements do NOT say: nothing about the infinite-volume limit (existence, uniqueness), about
    analyticity in `β`, about a lower bound (a positive string tension needs an upper bound only; it is what is
    stated), about the transfer matrix, or about any continuum limit. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical

/-! ## 0. Basic objects -/

/-- A link of the periodic lattice: a site and a direction. -/
abbrev Link (l : ℕ+) := Site l × Axis

/-- The product of the single-link measure over all links (the Wilson law at `β = 0`). -/
abbrev prior (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image) : Measure (Configuration g l) :=
  Measure.pi fun _ => haar

/-- The unnormalized Boltzmann weight. -/
def weight {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l) : ℝ :=
  Real.exp (-β * wilsonEnergy U)

/-- The partition function. -/
def partition (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ V, weight β V ∂prior g l haar

instance secondCountable_image (g : GaugeGroup) : SecondCountableTopology g.image := by
  haveI : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  haveI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

theorem weight_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) :
    Measurable (weight β : Configuration g l → ℝ) :=
  Real.measurable_exp.comp ((wilsonEnergy_measurable g l).const_mul _)

theorem weight_pos {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l) : 0 < weight β U :=
  Real.exp_pos _

theorem weight_integrable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : Integrable (weight β) (prior g l haar) := by
  refine Integrable.of_bound (weight_measurable g l β).aestronglyMeasurable
    (Real.exp (|β| * (2 * Fintype.card (Site l × Directions)))) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos β U)]
  apply Real.exp_le_exp.mpr
  calc -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
    _ = |β| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (wilsonEnergy_bound g l U) (abs_nonneg _)

theorem partition_pos (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : 0 < partition g l β haar :=
  integral_exp_pos (weight_integrable g l β haar)

/-- Expectations in the Wilson law are weighted integrals against the product measure. -/
theorem integral_wilsonLaw (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℂ) :
    ∫ U, F U ∂wilsonLaw g l β haar =
      ((partition g l β haar : ℝ) : ℂ)⁻¹ * ∫ U, (weight β U : ℂ) * F U ∂prior g l haar := by
  have hZ := partition_pos g l β haar
  change ∫ U, F U ∂((prior g l haar).withDensity
    fun U => ENNReal.ofReal (weight β U / partition g l β haar)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (((weight_measurable g l β).div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos β U).le hZ.le), Complex.real_smul]
  push_cast
  field_simp

/-- At `β = 0` the Wilson law is the product measure. -/
theorem wilsonLaw_zero (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : wilsonLaw g l 0 haar = prior g l haar := by
  change (prior g l haar).withDensity
    (fun U => ENNReal.ofReal (Real.exp (-0 * wilsonEnergy U) /
      ∫ V, Real.exp (-0 * wilsonEnergy V) ∂prior g l haar)) = _
  simp

instance measurableMul_image (g : GaugeGroup) : MeasurableMul g.image :=
  ContinuousMul.measurableMul

/-- A left translation of all links that preserves the energy preserves all expectations. -/
theorem integral_wilsonLaw_translate (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (V : Configuration g l)
    (hV : ∀ U : Configuration g l, weight β (V * U) = weight β U)
    (F : Configuration g l → ℂ) :
    ∫ U, F (V * U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  rw [integral_wilsonLaw, integral_wilsonLaw]
  congr 1
  rw [← integral_mul_left_eq_self (fun U => (weight β U : ℂ) * F U) V]
  simp only [hV]

/-- Selection rule: an observable that picks up a phase `ω ≠ 1` under a weight-preserving left
translation has zero expectation. -/
theorem integral_wilsonLaw_eq_zero_of_phase (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (V : Configuration g l) (hV : ∀ U : Configuration g l, weight β (V * U) = weight β U)
    (F : Configuration g l → ℂ) (ω : ℂ) (hω : ω ≠ 1) (hF : ∀ U, F (V * U) = ω * F U) :
    ∫ U, F U ∂wilsonLaw g l β haar = 0 := by
  have h := integral_wilsonLaw_translate g l β haar V hV F
  simp only [hF] at h
  rw [integral_const_mul] at h
  have h2 : (ω - 1) * ∫ U, F U ∂wilsonLaw g l β haar = 0 := by rw [sub_mul, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hω
  · exact h3

/-! ## 1. Scalar (central) group elements, twists and crossing numbers -/

/-- The group element `z` is the scalar matrix `ω • 1`. -/
def IsScalar {g : GaugeGroup} (z : g.image) (ω : ℂ) : Prop :=
  (z.1.1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) = ω • 1

namespace IsScalar
variable {g : GaugeGroup} {z w : g.image} {ω η : ℂ}

theorem commute (h : IsScalar z ω) (a : g.image) : z * a = a * z := by
  apply Subtype.ext; apply Subtype.ext
  change z.1.1 * a.1.1 = a.1.1 * z.1.1
  rw [h]; simp

theorem ne_zero (h : IsScalar z ω) : ω ≠ 0 := by
  rintro rfl
  have h1 : z.1.1 * star z.1.1 = 1 := Matrix.mem_unitaryGroup_iff.mp z.1.2
  rw [h] at h1
  simp at h1

theorem one : IsScalar (1 : g.image) 1 := by
  change ((1 : g.image).1.1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) = (1 : ℂ) • 1
  rw [one_smul]; rfl

theorem mul (h : IsScalar z ω) (h' : IsScalar w η) : IsScalar (z * w) (ω * η) := by
  change z.1.1 * w.1.1 = (ω * η) • 1
  rw [h, h']; simp [smul_smul, mul_comm]

theorem inv (h : IsScalar z ω) : IsScalar z⁻¹ ω⁻¹ := by
  have h1 : z.1.1 * (z⁻¹).1.1 = (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := by
    have := congrArg (fun u : g.image => u.1.1) (mul_inv_cancel z)
    exact this
  rw [h, Matrix.smul_mul, Matrix.one_mul] at h1
  change (z⁻¹).1.1 = ω⁻¹ • 1
  rw [← h1, inv_smul_smul₀ h.ne_zero]

theorem pow (h : IsScalar z ω) (m : ℕ) : IsScalar (z ^ m) (ω ^ m) := by
  induction m with
  | zero => simpa using (one : IsScalar (1 : g.image) 1)
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem zpow (h : IsScalar z ω) (k : ℤ) : IsScalar (z ^ k) (ω ^ k) := by
  cases k with
  | ofNat m => simpa using h.pow m
  | negSucc m => rw [zpow_negSucc, zpow_negSucc]; exact (h.pow (m + 1)).inv

theorem trace_mul (h : IsScalar z ω) (a : g.image) :
    (z * a).1.1.trace = ω * a.1.1.trace := by
  change (z.1.1 * a.1.1).trace = _
  rw [h, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

end IsScalar

/-- The configuration with `z` on the links of `D` and `1` elsewhere. -/
def twist {g : GaugeGroup} {l : ℕ+} (D : Link l → Prop) (z : g.image) : Configuration g l :=
  fun e => if D e then z else 1

/-- The signed number of traversals of links of `D` by the lattice path `γ` starting at `x`. -/
def crossing {l : ℕ+} (D : Link l → Prop) : Site l → List (Axis × Bool) → ℤ
  | _, [] => 0
  | x, (i, true) :: rest => (if D (x, i) then 1 else 0) + crossing D (x + Pi.single i 1) rest
  | x, (i, false) :: rest =>
      -(if D (x - Pi.single i 1, i) then 1 else 0) + crossing D (x - Pi.single i 1) rest

/-- The end site of the lattice path `γ` starting at `x`. -/
def endpoint {l : ℕ+} : Site l → List (Axis × Bool) → Site l
  | x, [] => x
  | x, (i, true) :: rest => endpoint (x + Pi.single i 1) rest
  | x, (i, false) :: rest => endpoint (x - Pi.single i 1) rest

theorem central_cancel {G : Type*} [Group G] (s : G) (hs : ∀ a, s * a = a * s) (P R : G) :
    s * P * s⁻¹ * R = P * R := by
  rw [hs P, mul_assoc P, mul_inv_cancel, mul_one]

theorem central_zpow {G : Type*} [Group G] (s : G) (hs : ∀ a, s * a = a * s) (k : ℤ) (a : G) :
    s ^ k * a = a * s ^ k :=
  ((show Commute s a from hs a).zpow_left k).eq

/-- A central twist multiplies every holonomy by `z` to the crossing number of the path. -/
theorem holonomy_twist {g : GaugeGroup} {l : ℕ+} (D : Link l → Prop) (z : g.image)
    (hz : ∀ a, z * a = a * z) (U : Configuration g l) : ∀ (γ : List (Axis × Bool)) (x : Site l),
    holonomy (twist D z * U) x γ = z ^ crossing D x γ * holonomy U x γ := by
  intro γ
  induction γ with
  | nil => intro x; simp [holonomy, crossing]
  | cons s rest ih =>
    intro x
    obtain ⟨i, b⟩ := s
    cases b with
    | true =>
      change (twist D z (x, i) * U (x, i)) * holonomy (twist D z * U) (x + Pi.single i 1) rest =
        z ^ ((if D (x, i) then 1 else 0) + crossing D (x + Pi.single i 1) rest) *
          (U (x, i) * holonomy U (x + Pi.single i 1) rest)
      rw [ih]
      by_cases hD : D (x, i)
      · simp only [twist, hD, if_true]
        rw [zpow_add, zpow_one, mul_assoc z, ← mul_assoc (U (x, i)),
          ← central_zpow z hz, mul_assoc, mul_assoc]
      · simp only [twist, hD, if_false, one_mul, zero_add]
        rw [← mul_assoc (U (x, i)), ← central_zpow z hz, mul_assoc]
    | false =>
      change (twist D z (x - Pi.single i 1, i) * U (x - Pi.single i 1, i))⁻¹ *
          holonomy (twist D z * U) (x - Pi.single i 1) rest =
        z ^ (-(if D (x - Pi.single i 1, i) then 1 else 0) + crossing D (x - Pi.single i 1) rest) *
          ((U (x - Pi.single i 1, i))⁻¹ * holonomy U (x - Pi.single i 1) rest)
      rw [ih]
      by_cases hD : D (x - Pi.single i 1, i)
      · simp only [twist, hD, if_true]
        rw [zpow_add, zpow_neg, zpow_one, hz, mul_inv_rev, mul_assoc z⁻¹,
          ← mul_assoc (U (x - Pi.single i 1, i))⁻¹, ← central_zpow z hz, mul_assoc, mul_assoc]
      · simp only [twist, hD, if_false, one_mul, neg_zero, zero_add]
        rw [← mul_assoc (U (x - Pi.single i 1, i))⁻¹, ← central_zpow z hz, mul_assoc]

/-- The trace of a holonomy picks up the phase `ω ^ crossing` under a scalar twist. -/
theorem trace_holonomy_twist {g : GaugeGroup} {l : ℕ+} (D : Link l → Prop) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) (U : Configuration g l) (γ : List (Axis × Bool)) (x : Site l) :
    (holonomy (twist D z * U) x γ).1.1.trace =
      ω ^ crossing D x γ * (holonomy U x γ).1.1.trace := by
  rw [holonomy_twist D z hz.commute U γ x]
  exact (hz.zpow _).trace_mul _

/-- A central twist leaves a plaquette unchanged when it meets the two pairs of parallel links
of the plaquette equally. -/
theorem plaquette_twist {g : GaugeGroup} {l : ℕ+} (D : Link l → Prop) (z : g.image)
    (hz : ∀ a, z * a = a * z) (U : Configuration g l) (x : Site l) (i j : Axis)
    (h1 : D (x, i) ↔ D (x + Pi.single j 1, i)) (h2 : D (x + Pi.single i 1, j) ↔ D (x, j)) :
    plaquette (twist D z * U) x i j = plaquette U x i j := by
  have key : ∀ (s t a b c d : g.image), (∀ a, s * a = a * s) → (∀ a, t * a = a * t) →
      (s * a) * ((t * b) * ((s * c)⁻¹ * (t * d)⁻¹)) = a * (b * (c⁻¹ * d⁻¹)) := by
    intro s t a b c d hs ht
    have e1 : (s * a) * ((t * b) * ((s * c)⁻¹ * (t * d)⁻¹)) =
        s * (a * t * b * c⁻¹) * s⁻¹ * (d⁻¹ * t⁻¹) := by group
    have e2 : a * t * b * c⁻¹ * (d⁻¹ * t⁻¹) = a * (t * (b * c⁻¹ * d⁻¹) * t⁻¹ * 1) := by group
    rw [e1, central_cancel s hs, e2, central_cancel t ht]
    group
  have hc : ∀ e : Link l, ∀ a, twist D z e * a = a * twist D z e := by
    intro e a
    unfold twist
    split_ifs
    · exact hz a
    · simp
  have e1 : twist D z (x + Pi.single j 1, i) = twist D z (x, i) := by
    unfold twist; simp only [h1]
  have e2 : twist D z (x + Pi.single i 1, j) = twist D z (x, j) := by
    unfold twist; simp only [h2]
  unfold plaquette
  simp only [Pi.mul_apply]
  rw [e1, e2]
  exact key _ _ _ _ _ _ (hc _) (hc _)

/-- `D` meets parallel links of every plaquette equally (a closed centre twist). -/
def Closed {l : ℕ+} (D : Link l → Prop) : Prop :=
  ∀ (x : Site l) (i j : Axis), i ≠ j → (D (x, i) ↔ D (x + Pi.single j 1, i))

theorem wilsonEnergy_twist {g : GaugeGroup} {l : ℕ+} (D : Link l → Prop) (hD : Closed D)
    (z : g.image) (hz : ∀ a, z * a = a * z) (U : Configuration g l) :
    wilsonEnergy (twist D z * U) = wilsonEnergy U := by
  unfold wilsonEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  have hne : p.2.val.1 ≠ p.2.val.2 := ne_of_lt p.2.property
  rw [plaquette_twist D z hz U p.1 p.2.val.1 p.2.val.2 (hD _ _ _ hne) (hD _ _ _ hne.symm).symm]

/-- **Centre selection rule.** If the group contains a scalar matrix `ω • 1`, `D` is a closed set of
links, and the loop `γ` from `x` crosses `D` a number of times `k` with `ω ^ k ≠ 1`, then the
expectation of the trace of its holonomy vanishes at every `β` and every side `l`. -/
theorem loop_expectation_eq_zero (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (D : Link l → Prop) (hD : Closed D)
    {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (x : Site l) (γ : List (Axis × Bool))
    (hω : ω ^ crossing D x γ ≠ 1) :
    ∫ U, (holonomy U x γ).1.1.trace ∂wilsonLaw g l β haar = 0 :=
  integral_wilsonLaw_eq_zero_of_phase g l β haar (twist D z)
    (fun U => by unfold weight; rw [wilsonEnergy_twist D hD z hz.commute]) _ _ hω
    (fun U => trace_holonomy_twist D hz U γ x)

/-- At `β = 0` the selection rule needs no closedness: any set of links will do. -/
theorem loop_expectation_eq_zero_of_beta_zero (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (D : Link l → Prop)
    {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (x : Site l) (γ : List (Axis × Bool))
    (hω : ω ^ crossing D x γ ≠ 1) :
    ∫ U, (holonomy U x γ).1.1.trace ∂wilsonLaw g l 0 haar = 0 :=
  integral_wilsonLaw_eq_zero_of_phase g l 0 haar (twist D z)
    (fun U => by simp [weight]) _ _ hω (fun U => trace_holonomy_twist D hz U γ x)

/-! ## 2. Crossing numbers of straight segments and rectangles -/

theorem crossing_append {l : ℕ+} (D : Link l → Prop) : ∀ (γ₁ γ₂ : List (Axis × Bool)) (x : Site l),
    crossing D x (γ₁ ++ γ₂) = crossing D x γ₁ + crossing D (endpoint x γ₁) γ₂ := by
  intro γ₁ γ₂
  induction γ₁ with
  | nil => intro x; simp [crossing, endpoint]
  | cons s rest ih =>
    intro x
    obtain ⟨i, b⟩ := s
    cases b <;> simp [crossing, endpoint, ih, add_assoc]

theorem endpoint_append {l : ℕ+} : ∀ (γ₁ γ₂ : List (Axis × Bool)) (x : Site l),
    endpoint x (γ₁ ++ γ₂) = endpoint (endpoint x γ₁) γ₂ := by
  intro γ₁ γ₂
  induction γ₁ with
  | nil => intro x; simp [endpoint]
  | cons s rest ih =>
    intro x
    obtain ⟨i, b⟩ := s
    cases b <;> simp [endpoint, ih]

theorem endpoint_replicate_true {l : ℕ+} (i : Axis) : ∀ (R : ℕ) (x : Site l),
    endpoint x (List.replicate R (i, true)) = x + R • Pi.single i 1 := by
  intro R
  induction R with
  | zero => intro x; simp [endpoint]
  | succ R ih => intro x; rw [List.replicate_succ]; simp only [endpoint]; rw [ih, succ_nsmul]; abel

theorem endpoint_replicate_false {l : ℕ+} (i : Axis) : ∀ (R : ℕ) (x : Site l),
    endpoint x (List.replicate R (i, false)) = x - R • Pi.single i 1 := by
  intro R
  induction R with
  | zero => intro x; simp [endpoint]
  | succ R ih => intro x; rw [List.replicate_succ]; simp only [endpoint]; rw [ih, succ_nsmul]; abel

theorem crossing_replicate_true {l : ℕ+} (D : Link l → Prop) (i : Axis) : ∀ (R : ℕ) (x : Site l),
    (∀ k < R, ¬ D (x + k • Pi.single i 1, i)) → crossing D x (List.replicate R (i, true)) = 0 := by
  intro R
  induction R with
  | zero => intro x _; simp [crossing]
  | succ R ih =>
    intro x h
    rw [List.replicate_succ]
    simp only [crossing]
    have h0 : ¬ D (x, i) := by simpa using h 0 (Nat.succ_pos R)
    rw [if_neg h0, zero_add]
    refine ih _ fun k hk => ?_
    have := h (k + 1) (Nat.succ_lt_succ hk)
    rwa [succ_nsmul, add_comm (k • _), ← add_assoc] at this

theorem crossing_replicate_false {l : ℕ+} (D : Link l → Prop) (i : Axis) : ∀ (R : ℕ) (x : Site l),
    (∀ k < R, ¬ D (x - (k + 1) • Pi.single i 1, i)) →
      crossing D x (List.replicate R (i, false)) = 0 := by
  intro R
  induction R with
  | zero => intro x _; simp [crossing]
  | succ R ih =>
    intro x h
    rw [List.replicate_succ]
    simp only [crossing]
    have h0 : ¬ D (x - Pi.single i 1, i) := by simpa using h 0 (Nat.succ_pos R)
    rw [if_neg h0, neg_zero, zero_add]
    refine ih _ fun k hk => ?_
    have := h (k + 1) (Nat.succ_lt_succ hk)
    rwa [succ_nsmul (Pi.single i 1) (k + 1), ← sub_sub, sub_right_comm] at this

theorem nsmul_single_apply {l : ℕ+} (k : ℕ) (i a : Axis) :
    (k • (Pi.single i 1 : Site l)) a = if a = i then (k : ZMod l.val) else 0 := by
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem natCast_ne_zero_of_lt {l : ℕ+} {k : ℕ} (h0 : 0 < k) (hk : k < l.val) :
    (k : ZMod l.val) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (not_le.mpr hk)

/-- The links in direction `i` on the hyperplane `{y | y i = t}`. -/
def hyperplane {l : ℕ+} (i : Axis) (t : ZMod l.val) : Link l → Prop :=
  fun e => e.2 = i ∧ e.1 i = t

theorem hyperplane_closed {l : ℕ+} (i : Axis) (t : ZMod l.val) : Closed (hyperplane (l := l) i t) := by
  intro x a b hab
  unfold hyperplane
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hb : i ≠ b := fun h => hab (h1.trans h)
    simpa [hb] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hb : i ≠ b := fun h => hab (h1.trans h)
    simpa [hb] using h2

/-- A straight line of `R ≤ l` forward steps crosses the hyperplane through its starting point
exactly once. -/
theorem crossing_line {l : ℕ+} (D : Link l → Prop) (i : Axis) (x : Site l) (R : ℕ) (hR1 : 1 ≤ R)
    (hRl : R ≤ l.val) (hx : D (x, i)) (hD : ∀ y : Site l, D (y, i) → y i = x i) :
    crossing D x (List.replicate R (i, true)) = 1 := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hR1)
  rw [List.replicate_succ]
  simp only [crossing]
  rw [if_pos hx, crossing_replicate_true D i R _ ?_, add_zero]
  intro k hk hmem
  have h := hD _ hmem
  simp only [Pi.add_apply, Pi.single_eq_same, nsmul_single_apply, if_true] at h
  have h2 : ((k + 1 : ℕ) : ZMod l.val) = 0 := by
    push_cast
    have : x i + 1 + (k : ZMod l.val) - x i = 0 := by rw [h]; ring
    rw [← this]; ring
  exact natCast_ne_zero_of_lt (Nat.succ_pos k) (by omega) h2

/-- **Polyakov loops vanish at every coupling** (centre symmetry): under `CentreActs`, the loop
that winds once around the periodic lattice has zero expectation, for every `β` and every `l`. -/
theorem polyakov_expectation_eq_zero (g : GaugeGroup) (hg : g.CentreActs) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (i : Axis) (x : Site l) :
    ∫ U, (holonomy U x (List.replicate l.val (i, true))).1.1.trace ∂wilsonLaw g l β haar = 0 := by
  obtain ⟨ω, hω, z, hz⟩ := hg
  refine loop_expectation_eq_zero g l β haar (hyperplane i (x i)) (hyperplane_closed i (x i))
    (z := z) (ω := ω) hz x _ ?_
  rw [crossing_line _ i x l.val l.pos le_rfl ⟨rfl, rfl⟩ (fun y hy => hy.2), zpow_one]
  exact hω

/-- The crossing number of the `R × S` rectangle with the set of links in direction `i` on the
codimension-two plane `{y | y i = x i ∧ y j = x j}` is one, when the rectangle does not wrap. -/
theorem crossing_rectangle {l : ℕ+} (i j : Axis) (hij : i ≠ j) (x : Site l) (R S : ℕ)
    (hR1 : 1 ≤ R) (hRl : R ≤ l.val) (hS1 : 1 ≤ S) (hSl : S < l.val) :
    crossing (fun e : Link l => e.2 = i ∧ e.1 i = x i ∧ e.1 j = x j) x (rectangle i j R S) = 1 := by
  unfold rectangle
  rw [crossing_append, crossing_append, crossing_append, endpoint_append, endpoint_append,
    endpoint_replicate_true, endpoint_replicate_true, endpoint_replicate_false,
    crossing_line _ i x R hR1 hRl ⟨rfl, rfl, rfl⟩ (fun y hy => hy.2.1),
    crossing_replicate_true _ j S _ (fun k _ h => hij h.1.symm),
    crossing_replicate_false _ i R _ ?_,
    crossing_replicate_false _ j S _ (fun k _ h => hij h.1.symm)]
  · simp
  · intro k _ h
    have h2 := h.2.2
    simp only [Pi.add_apply, Pi.sub_apply, nsmul_single_apply, if_neg hij.symm, if_true,
      add_zero, sub_zero] at h2
    exact natCast_ne_zero_of_lt hS1 hSl (by
      have : x j + (S : ZMod l.val) - x j = 0 := by rw [h2]; ring
      rw [← this]; ring)

/-- **Zeroth order of the area law.** At `β = 0`, under `CentreActs`, the expectation of the trace
of the holonomy of a non-wrapping, non-degenerate rectangle vanishes. -/
theorem rectangle_expectation_eq_zero_of_beta_zero (g : GaugeGroup) (hg : g.CentreActs) (l : ℕ+)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (i j : Axis) (hij : i ≠ j) (x : Site l) (R S : ℕ)
    (hR1 : 1 ≤ R) (hRl : R ≤ l.val) (hS1 : 1 ≤ S) (hSl : S < l.val) :
    ∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l 0 haar = 0 := by
  obtain ⟨ω, hω, z, hz⟩ := hg
  refine loop_expectation_eq_zero_of_beta_zero g l haar
    (fun e : Link l => e.2 = i ∧ e.1 i = x i ∧ e.1 j = x j) (z := z) (ω := ω) hz x _ ?_
  rw [crossing_rectangle i j hij x R S hR1 hRl hS1 hSl, zpow_one]
  exact hω

/-! ## 3. Single links, and a bound uniform in the volume -/

/-- Under `CentreActs` the Haar integral of every matrix entry of the defining representation
vanishes: `∫ U dHaar = 0`. -/
theorem integral_entry_eq_zero (g : GaugeGroup) (hg : g.CentreActs) (haar : Measure g.image)
    [haar.IsMulLeftInvariant] (a b : Fin (g.n + 1)) : ∫ u : g.image, u.1.1 a b ∂haar = 0 := by
  obtain ⟨ω, hω, z, hz⟩ := hg
  have h := integral_mul_left_eq_self (μ := haar) (fun u : g.image => u.1.1 a b) z
  have h1 : ∀ u : g.image, (z * u).1.1 a b = ω * u.1.1 a b := by
    intro u
    change (z.1.1 * u.1.1) a b = _
    rw [show z.1.1 = ω • (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) from hz]
    simp
  simp only [h1] at h
  rw [integral_const_mul] at h
  have h2 : (ω - 1) * ∫ u : g.image, u.1.1 a b ∂haar = 0 := by rw [sub_mul, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hω
  · exact h3

/-- At `β = 0`, under `CentreActs`, every matrix entry of every link variable has zero expectation. -/
theorem link_expectation_eq_zero_of_beta_zero (g : GaugeGroup) (hg : g.CentreActs) (l : ℕ+)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (e : Link l) (a b : Fin (g.n + 1)) :
    ∫ U : Configuration g l, (U e).1.1 a b ∂wilsonLaw g l 0 haar = 0 := by
  obtain ⟨ω, hω, z, hz⟩ := hg
  refine integral_wilsonLaw_eq_zero_of_phase g l 0 haar (twist (fun f => f = e) z)
    (fun U => by simp [weight]) _ ω hω fun U => ?_
  change ((twist (fun f => f = e) z e * U e).1.1) a b = _
  simp only [twist, if_true]
  change (z.1.1 * (U e).1.1) a b = _
  rw [show z.1.1 = ω • (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) from hz]
  simp

theorem trace_norm_le (g : GaugeGroup) (u : g.image) : ‖u.1.1.trace‖ ≤ ((g.n + 1 : ℕ) : ℝ) := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => entry_norm_bound_of_unitary u.val.2 i i)).trans ?_
  simp

/-- A bound uniform in the volume, the coupling and the loop: `|⟨tr hol⟩| ≤ n + 1`. -/
theorem loop_expectation_norm_le (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (γ : List (Axis × Bool)) :
    ‖∫ U, (holonomy U x γ).1.1.trace ∂wilsonLaw g l β haar‖ ≤ ((g.n + 1 : ℕ) : ℝ) := by
  haveI := wilsonLaw_prob g l β haar
  have h := norm_integral_le_of_norm_le_const (μ := wilsonLaw g l β haar)
    (f := fun U : Configuration g l => (holonomy U x γ).1.1.trace)
    (Eventually.of_forall fun U => trace_norm_le g _)
  simpa using h

/-! ## 4. The high-temperature expansion

`exp (-β (1 - t)) = exp (-2β) (1 + ρ)` with `ρ = exp (β (1 + t)) - 1`, where `t = Re tr U_p / (n+1) ∈ [-1, 1]`.
For `β ≥ 0` the activity `ρ` satisfies `0 ≤ ρ ≤ exp (2β) - 1`: all polymer weights are nonnegative. -/

/-- An unoriented plaquette: a site and an ordered pair of directions. -/
abbrev Plaq (l : ℕ+) := Site l × Directions

/-- The normalized real trace of a plaquette. -/
def plaqTrace {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (p : Plaq l) : ℝ :=
  ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

/-- The activity of a plaquette. -/
def activity {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l) (p : Plaq l) : ℝ :=
  Real.exp (β * (1 + plaqTrace U p)) - 1

theorem plaqTrace_abs_le {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (p : Plaq l) :
    |plaqTrace U p| ≤ 1 := by
  have hpos : (0:ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  unfold plaqTrace
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (trace_bound g _)

theorem activity_nonneg {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) (U : Configuration g l)
    (p : Plaq l) : 0 ≤ activity β U p := by
  have h := abs_le.mp (plaqTrace_abs_le U p)
  unfold activity
  have : (0:ℝ) ≤ β * (1 + plaqTrace U p) := mul_nonneg hβ (by linarith [h.1])
  linarith [Real.one_le_exp this]

theorem activity_le {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) (U : Configuration g l)
    (p : Plaq l) : activity β U p ≤ Real.exp (2 * β) - 1 := by
  have h := abs_le.mp (plaqTrace_abs_le U p)
  unfold activity
  have : β * (1 + plaqTrace U p) ≤ 2 * β := by nlinarith [h.2]
  linarith [Real.exp_le_exp.mpr this]

/-- The Boltzmann weight as a product over plaquettes. -/
theorem weight_eq_prod {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l) :
    weight β U = Real.exp (-(2 * β) * Fintype.card (Plaq l)) * ∏ p : Plaq l, (1 + activity β U p) := by
  have h : ∑ p : Plaq l, β * (1 + plaqTrace U p) =
      (Fintype.card (Plaq l) : ℝ) * (2 * β) - β * ∑ p : Plaq l, (1 - plaqTrace U p) := by
    calc ∑ p : Plaq l, β * (1 + plaqTrace U p)
        = ∑ p : Plaq l, (2 * β - β * (1 - plaqTrace U p)) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
  have hE : wilsonEnergy U = ∑ p : Plaq l, (1 - plaqTrace U p) := rfl
  unfold weight
  simp only [activity, add_sub_cancel]
  rw [← Real.exp_sum, ← Real.exp_add, h, hE]
  congr 1
  ring

/-- **The high-temperature (polymer) expansion of the Boltzmann weight**: a sum over all sets of
plaquettes of the product of their activities. -/
theorem weight_eq_sum {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l) :
    weight β U = Real.exp (-(2 * β) * Fintype.card (Plaq l)) *
      ∑ Q : Finset (Plaq l), ∏ p ∈ Q, activity β U p := by
  rw [weight_eq_prod, Finset.prod_one_add, Finset.powerset_univ]

theorem activity_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (p : Plaq l) :
    Measurable fun U : Configuration g l => activity β U p := by
  have hc : Continuous fun U : Configuration g l => activity β U p := by
    unfold activity plaqTrace plaquette
    fun_prop
  exact hc.measurable

theorem activity_prod_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (Q : Finset (Plaq l)) :
    Measurable fun U : Configuration g l => ∏ p ∈ Q, activity β U p :=
  Finset.measurable_prod _ fun p _ => activity_measurable g l β p

theorem activity_prod_nonneg {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) (U : Configuration g l)
    (Q : Finset (Plaq l)) : 0 ≤ ∏ p ∈ Q, activity β U p :=
  Finset.prod_nonneg fun p _ => activity_nonneg hβ U p

theorem activity_prod_le {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) (U : Configuration g l)
    (Q : Finset (Plaq l)) : ∏ p ∈ Q, activity β U p ≤ (Real.exp (2 * β) - 1) ^ Q.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun p _ => activity_nonneg hβ U p) (fun p _ => activity_le hβ U p)

theorem activity_prod_integrable (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q : Finset (Plaq l)) :
    Integrable (fun U : Configuration g l => ∏ p ∈ Q, activity β U p) (prior g l haar) := by
  refine Integrable.of_bound (activity_prod_measurable g l β Q).aestronglyMeasurable
    ((Real.exp (2 * β) - 1) ^ Q.card) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (activity_prod_nonneg hβ U Q)]
  exact activity_prod_le hβ U Q

/-- The weight of a set of plaquettes (a polymer configuration) in the expansion of the partition
function. -/
def polymerWeight (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) (Q : Finset (Plaq l)) : ℝ :=
  ∫ U, ∏ p ∈ Q, activity β U p ∂prior g l haar

theorem polymerWeight_nonneg (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    (Q : Finset (Plaq l)) : 0 ≤ polymerWeight g l β haar Q :=
  integral_nonneg fun U => activity_prod_nonneg hβ U Q

theorem polymerWeight_le (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q : Finset (Plaq l)) :
    polymerWeight g l β haar Q ≤ (Real.exp (2 * β) - 1) ^ Q.card := by
  have h := integral_mono (activity_prod_integrable g l hβ haar Q) (integrable_const _)
    (fun U => activity_prod_le hβ U Q)
  simpa [polymerWeight] using h

/-- **Polymer representation of the partition function.** -/
theorem partition_eq_polymer (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] :
    partition g l β haar = Real.exp (-(2 * β) * Fintype.card (Plaq l)) *
      ∑ Q : Finset (Plaq l), polymerWeight g l β haar Q := by
  unfold partition polymerWeight
  simp only [weight_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ fun Q _ => activity_prod_integrable g l hβ haar Q]

/-- The total polymer sum is positive. -/
theorem polymer_sum_pos (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : 0 < ∑ Q : Finset (Plaq l), polymerWeight g l β haar Q := by
  have h := partition_pos g l β haar
  rw [partition_eq_polymer g l hβ haar] at h
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h

/-- **Ratios of partition functions are at most one** (for `β ≥ 0`): the polymer weights of any
family of plaquette sets sum to at most the full polymer sum. This replaces the cluster expansion
in the upper bounds: no convergence criterion is needed for nonnegative activities. -/
theorem polymer_partial_sum_le (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    (𝒜 : Finset (Finset (Plaq l))) :
    ∑ Q ∈ 𝒜, polymerWeight g l β haar Q ≤ ∑ Q : Finset (Plaq l), polymerWeight g l β haar Q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun Q _ _ => polymerWeight_nonneg g l hβ haar Q

/-- **Polymer representation of expectations**: for an integrable observable `F`,
`⟨F⟩ = (Σ_Q ∫ F ρ^Q) / (Σ_Q ∫ ρ^Q)`, both sums over all sets of plaquettes. -/
theorem expectation_eq_polymer (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℂ) (hF : Integrable F (prior g l haar)) :
    ∫ U, F U ∂wilsonLaw g l β haar =
      (∑ Q : Finset (Plaq l), ∫ U, ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * F U ∂prior g l haar) /
        ((∑ Q : Finset (Plaq l), polymerWeight g l β haar Q : ℝ) : ℂ) := by
  have hint : ∀ Q : Finset (Plaq l),
      Integrable (fun U => ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * F U) (prior g l haar) := by
    intro Q
    refine hF.bdd_mul (c := (Real.exp (2 * β) - 1) ^ Q.card)
      (Complex.measurable_ofReal.comp (activity_prod_measurable g l β Q)).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (activity_prod_nonneg hβ U Q)]
    exact activity_prod_le hβ U Q
  have hc : ((Real.exp (-(2 * β) * Fintype.card (Plaq l)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [integral_wilsonLaw, partition_eq_polymer g l hβ haar]
  have hw : ∀ U : Configuration g l, (weight β U : ℂ) * F U =
      ((Real.exp (-(2 * β) * Fintype.card (Plaq l)) : ℝ) : ℂ) *
        ∑ Q : Finset (Plaq l), ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * F U := by
    intro U
    rw [weight_eq_sum, ← Finset.sum_mul]
    push_cast
    ring
  simp only [hw]
  rw [integral_const_mul, integral_finsetSum _ fun Q _ => hint Q, Complex.ofReal_mul, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left₀ hc, div_eq_inv_mul]

/-- `D` meets the two pairs of parallel links of every plaquette of `Q` equally. -/
def ClosedOn {l : ℕ+} (D : Link l → Prop) (Q : Finset (Plaq l)) : Prop :=
  ∀ p ∈ Q, (D (p.1, p.2.val.1) ↔ D (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) ∧
    (D (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ↔ D (p.1, p.2.val.2))

/-- **Selection rule for the terms of the expansion of a Wilson loop** (the topological input of the
area law). The term of the plaquette set `Q` vanishes as soon as some set of links `D` is closed on `Q`
and is crossed by the loop a number of times `k` with `ω ^ k ≠ 1`. So a nonzero term needs `Q` to obstruct
every such `D`. -/
theorem polymer_term_eq_zero (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (D : Link l → Prop) (Q : Finset (Plaq l))
    (hQ : ClosedOn D Q) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (x : Site l)
    (γ : List (Axis × Bool)) (hω : ω ^ crossing D x γ ≠ 1) :
    ∫ U, ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * (holonomy U x γ).1.1.trace ∂prior g l haar = 0 := by
  have hact : ∀ U : Configuration g l,
      ∏ p ∈ Q, activity β (twist D z * U) p = ∏ p ∈ Q, activity β U p := fun U =>
    Finset.prod_congr rfl fun p hp => by
      unfold activity plaqTrace
      rw [plaquette_twist D z hz.commute U _ _ _ (hQ p hp).1 (hQ p hp).2]
  have h := integral_wilsonLaw_eq_zero_of_phase g l 0 haar (twist D z) (fun U => by simp [weight])
    (fun U => ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * (holonomy U x γ).1.1.trace) _ hω
    (fun U => by rw [hact, trace_holonomy_twist D hz]; ring)
  rwa [wilsonLaw_zero] at h

/-! ## 5. Independence at `β = 0` -/

/-- Under the product measure, observables depending on disjoint sets of links are uncorrelated. -/
theorem integral_mul_of_dependsOn_disjoint (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (A B : Configuration g l → ℂ) (SA SB : Set (Link l))
    (hA : DependsOn A SA) (hB : DependsOn B SB) (hd : Disjoint SA SB) :
    ∫ U, A U * B U ∂prior g l haar = (∫ U, A U ∂prior g l haar) * ∫ U, B U ∂prior g l haar := by
  let p : Link l → Prop := fun e => e ∈ SA
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link l => g.image) p
  have mp : MeasurePreserving e (prior g l haar)
      ((Measure.pi fun _ : Subtype p => haar).prod (Measure.pi fun _ : {x // ¬ p x} => haar)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link l => haar) p
  let A' : (Subtype p → g.image) → ℂ := fun u => A fun i => if h : p i then u ⟨i, h⟩ else 1
  let B' : ({x // ¬ p x} → g.image) → ℂ := fun v => B fun i => if h : p i then 1 else v ⟨i, h⟩
  have eA : ∀ U, A U = A' (e U).1 := by
    intro U
    refine hA fun i hi => ?_
    have hp : p i := hi
    simp only [dif_pos hp]
    rfl
  have eB : ∀ U, B U = B' (e U).2 := by
    intro U
    refine hB fun i hi => ?_
    have hp : ¬ p i := fun h => (Set.disjoint_left.mp hd) h hi
    simp only [dif_neg hp]
    rfl
  have h1 : ∫ U, A U * B U ∂prior g l haar =
      (∫ u, A' u ∂Measure.pi fun _ : Subtype p => haar) *
        ∫ v, B' v ∂Measure.pi fun _ : {x // ¬ p x} => haar := by
    rw [← integral_prod_mul, ← mp.integral_comp' (f := e) (fun z => A' z.1 * B' z.2)]
    exact integral_congr_ae (Eventually.of_forall fun U => by simp only [eA U, eB U])
  have h2 : ∫ U, A U ∂prior g l haar = ∫ u, A' u ∂Measure.pi fun _ : Subtype p => haar := by
    have := integral_prod_mul (μ := Measure.pi fun _ : Subtype p => haar)
      (ν := Measure.pi fun _ : {x // ¬ p x} => haar) A' (fun _ => (1 : ℂ))
    rw [← mp.integral_comp' (f := e) (fun z => A' z.1 * (fun _ => (1:ℂ)) z.2)] at this
    simp only [mul_one, integral_const, probReal_univ, one_smul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun U => eA U)
  have h3 : ∫ U, B U ∂prior g l haar = ∫ v, B' v ∂Measure.pi fun _ : {x // ¬ p x} => haar := by
    have := integral_prod_mul (μ := Measure.pi fun _ : Subtype p => haar)
      (ν := Measure.pi fun _ : {x // ¬ p x} => haar) (fun _ => (1 : ℂ)) B'
    rw [← mp.integral_comp' (f := e) (fun z => (fun _ => (1:ℂ)) z.1 * B' z.2)] at this
    simp only [one_mul, integral_const, probReal_univ, one_smul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun U => eB U)
  rw [h1, h2, h3]

/-- **Zeroth order of clustering.** At `β = 0` observables on disjoint sets of links are uncorrelated. -/
theorem covariance_eq_zero_of_beta_zero (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (A B : Configuration g l → ℂ) (SA SB : Set (Link l))
    (hA : DependsOn A SA) (hB : DependsOn B SB) (hd : Disjoint SA SB) :
    ∫ U, A U * B U ∂wilsonLaw g l 0 haar -
      (∫ U, A U ∂wilsonLaw g l 0 haar) * ∫ U, B U ∂wilsonLaw g l 0 haar = 0 := by
  rw [wilsonLaw_zero, integral_mul_of_dependsOn_disjoint g l haar A B SA SB hA hB hd, sub_self]

/-! ## 6. The statements

Everything is at a FIXED lattice spacing and a FIXED small coupling `β`; there is no continuum limit here.
Bounds are uniform in the side `l` of the periodic lattice. -/

/-- The two end sites of a link. -/
def linkSites {l : ℕ+} (e : Link l) : Finset (Site l) := {e.1, e.1 + Pi.single e.2 1}

/-- The distance on the periodic lattice in the maximum norm: `max_a |x a - y a|`, each difference
taken as the representative of least absolute value. -/
def siteDist {l : ℕ+} (x y : Site l) : ℕ :=
  Finset.univ.sup fun a : Axis => (x a - y a).valMinAbs.natAbs

/-- **(a) Strong-coupling area law for one gauge group.** There are `β₀ > 0`, `c` and `K` such that for
`0 ≤ β ≤ β₀`, every side `l`, every base point, every pair of distinct axes and every `R × S` rectangle with
`2R ≤ l` and `2S ≤ l`, the expectation of the trace of the holonomy is at most `K (cβ)^(R S)` in modulus. -/
def AreaLawFor (g : GaugeGroup) : Prop :=
  ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧
    ∀ (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
      (l : ℕ+) (β : ℝ), 0 ≤ β → β ≤ β₀ →
      ∀ (i j : Axis), i ≠ j → ∀ (x : Site l) (R S : ℕ), 2 * R ≤ l.val → 2 * S ≤ l.val →
        ‖∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l β haar‖ ≤
          K * (c * β) ^ (R * S)

/-- **(a) The strong-coupling area law**: for every gauge group whose centre acts nontrivially in the
defining representation. -/
def StrongCouplingAreaLaw : Prop := ∀ g : GaugeGroup, g.CentreActs → AreaLawFor g

/-- **(a′) The uniform form**: `β₀`, `c`, `K` do not depend on the group; the trace is bounded by its
value `n + 1` at the identity times `K (cβ)^(R S)`. -/
def UniformAreaLaw : Prop :=
  ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧
    ∀ (g : GaugeGroup), g.CentreActs →
    ∀ (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
      (l : ℕ+) (β : ℝ), 0 ≤ β → β ≤ β₀ →
      ∀ (i j : Axis), i ≠ j → ∀ (x : Site l) (R S : ℕ), 2 * R ≤ l.val → 2 * S ≤ l.val →
        ‖∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l β haar‖ ≤
          K * ((g.n + 1 : ℕ) : ℝ) * (c * β) ^ (R * S)

theorem UniformAreaLaw.areaLaw (h : UniformAreaLaw) : StrongCouplingAreaLaw := by
  obtain ⟨β₀, c, K, hβ₀, hc, hK, h⟩ := h
  intro g hg
  refine ⟨β₀, c, K * ((g.n + 1 : ℕ) : ℝ), hβ₀, hc, by positivity, ?_⟩
  intro haar _ _ l β h0 h1 i j hij x R S hR hS
  exact h g hg haar l β h0 h1 i j hij x R S hR hS

/-- **(b) Exponential clustering at strong coupling.** There are universal `β₀ > 0`, `c`, `K` such that
for every gauge group, every probability measure on it as single-link measure, every side `l` and
`0 ≤ β ≤ β₀`: if `A` and `B` are bounded measurable observables depending only on the links of the finite
sets `SA` and `SB`, and every end site of a link of `SA` is at distance at least `d` from every end site of
a link of `SB`, then `|⟨A B⟩ - ⟨A⟩⟨B⟩| ≤ K |SA| ‖A‖ ‖B‖ (cβ)^d`. -/
def StrongCouplingClustering : Prop :=
  ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (l : ℕ+) (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      ∀ (SA SB : Finset (Link l)) (A B : Configuration g l → ℂ), Measurable A → Measurable B →
        DependsOn A (SA : Set (Link l)) → DependsOn B (SB : Set (Link l)) →
        ∀ a b : ℝ, (∀ U, ‖A U‖ ≤ a) → (∀ U, ‖B U‖ ≤ b) →
        ∀ d : ℕ, (∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, d ≤ siteDist x y) →
          ‖∫ U, A U * B U ∂wilsonLaw g l β haar -
              (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖ ≤
            K * SA.card * a * b * (c * β) ^ d

/-! ## 7. The statements at `β = 0` (they are neither vacuous nor false there) -/

/-- The instance `β = 0` of the uniform area law, with `K = 1` and any `c`: for `R S ≥ 1` the bound is
`0` and the expectation does vanish; for `R S = 0` the loop is trivial and the bound is `n + 1`. -/
theorem uniformAreaLaw_at_beta_zero (c : ℝ) (g : GaugeGroup) (hg : g.CentreActs)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (l : ℕ+)
    (i j : Axis) (hij : i ≠ j) (x : Site l) (R S : ℕ) (hR : 2 * R ≤ l.val) (hS : 2 * S ≤ l.val) :
    ‖∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l 0 haar‖ ≤
      1 * ((g.n + 1 : ℕ) : ℝ) * (c * 0) ^ (R * S) := by
  by_cases h : R * S = 0
  · rw [h, pow_zero, mul_one, one_mul]
    exact loop_expectation_norm_le g l 0 haar x _
  · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr fun h0 => h (by rw [h0, zero_mul])
    have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 => h (by rw [h0, mul_zero])
    rw [rectangle_expectation_eq_zero_of_beta_zero g hg l haar i j hij x R S hR1 (by omega) hS1
      (by omega), norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (pow_nonneg le_rfl _)

theorem siteDist_self {l : ℕ+} (x : Site l) : siteDist x x = 0 := by
  unfold siteDist
  simp

/-- The instance `β = 0` of clustering: for `d ≥ 1` the covariance vanishes. -/
theorem clustering_at_beta_zero (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (SA SB : Finset (Link l)) (A B : Configuration g l → ℂ)
    (hA : DependsOn A (SA : Set (Link l))) (hB : DependsOn B (SB : Set (Link l)))
    (d : ℕ) (hd1 : 1 ≤ d)
    (hd : ∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, d ≤ siteDist x y) :
    ∫ U, A U * B U ∂wilsonLaw g l 0 haar -
      (∫ U, A U ∂wilsonLaw g l 0 haar) * ∫ U, B U ∂wilsonLaw g l 0 haar = 0 := by
  refine covariance_eq_zero_of_beta_zero g l haar A B _ _ hA hB ?_
  rw [Set.disjoint_left]
  intro e heA heB
  have h := hd e heA e heB e.1 (by simp [linkSites]) e.1 (by simp [linkSites])
  rw [siteDist_self] at h
  omega

end YangMills.Strong
