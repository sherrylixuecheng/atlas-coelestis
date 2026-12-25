import Mathlib

/-!
# CP-22 · Ginibre's duplicate-spin inequality for plane rotators

On a compact abelian spin group with surjective doubling (in particular a
finite product of circles), use continuous cosine and sine coordinates of
characters. The sum and difference formulas are the only character identities
needed. The map (u,v) ↦ (u+v,u−v) preserves product Haar probability,
even though it need not be injective. The two-spin covariance numerator
becomes an integral of a rank-one kernel against an exponential kernel.
Euler approximation and dominated convergence give its positivity.
This is a finite-volume inequality, not the power-law lower bound.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Coelestis.CriticalPhenomena.Ginibre

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

private def pos (p : G × G → ℝ) : Prop :=
  ∀ g : G → ℝ, Continuous g → 0 ≤ ∫ z, p z * (g z.1 * g z.2) ∂μ.prod μ

private theorem unit_pos : pos μ (fun _ => 1) := by
  intro g _
  simp only [one_mul, integral_prod_mul]
  exact mul_self_nonneg _

set_option maxHeartbeats 600000 in
private theorem power_pos {ι : Type*} [Fintype ι] (c : ι → G → ℝ)
    (hc : ∀ i, Continuous (c i)) (J : ι → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (n m : ℕ) :
    pos μ (fun z => (1 + (∑ i, J i * (c i z.1 * c i z.2)) / (n : ℝ)) ^ m) := by
  let p : G × G → ℝ := fun z => 1 + (∑ i, J i * (c i z.1 * c i z.2)) / (n : ℝ)
  have hp : Continuous p := by unfold p; fun_prop
  change pos μ (fun z => p z ^ m)
  induction m with
  | zero => simpa only [pow_zero] using unit_pos μ
  | succ m ih =>
    intro g hg
    let f : G × G → ℝ := fun z => p z ^ m * (g z.1 * g z.2)
    let r := fun i (z : G × G) => (J i / (n : ℝ)) *
      (p z ^ m * ((c i z.1 * g z.1) * (c i z.2 * g z.2)))
    have hf : Integrable f (μ.prod μ) := by
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      unfold f
      fun_prop
    have hr (i) : Integrable (r i) (μ.prod μ) := by
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      unfold r
      fun_prop
    have hh (z : G × G) : p z ^ (m+1) * (g z.1 * g z.2) = f z + ∑ i, r i z := by
      rw [pow_succ]
      conv_lhs => arg 1; arg 2; unfold p
      rw [Finset.sum_div, mul_add, mul_one, add_mul, Finset.mul_sum, Finset.sum_mul]
      apply congrArg (fun t => f z + t)
      apply Finset.sum_congr rfl
      intro i _
      unfold r
      ring
    simp_rw [hh]
    rw [integral_add hf (integrable_finsetSum _ fun i _ => hr i),
      integral_finsetSum _ fun i _ => hr i]
    refine add_nonneg (ih g hg) (Finset.sum_nonneg fun i _ => ?_)
    unfold r
    rw [integral_const_mul]
    have hCoefficient : 0 ≤ J i / (n : ℝ) := div_nonneg (hJ i) (Nat.cast_nonneg n)
    have hTest : Continuous (fun x => c i x * g x) := (hc i).mul hg
    exact mul_nonneg hCoefficient (ih (fun x => c i x * g x) hTest)

private theorem exp_pos {ι : Type*} [Fintype ι] (c : ι → G → ℝ)
    (hc : ∀ i, Continuous (c i)) (J : ι → ℝ) (hJ : ∀ i, 0 ≤ J i) :
    pos μ (fun z => Real.exp (∑ i, J i * (c i z.1 * c i z.2))) := by
  intro g hg
  let p : G × G → ℝ := fun z => ∑ i, J i * (c i z.1 * c i z.2)
  have hp : Continuous p := by unfold p; fun_prop
  let F := fun (n : ℕ) (z : G × G) => (1 + p z / (n : ℝ)) ^ n * (g z.1 * g z.2)
  have hb : Integrable (fun z => Real.exp |p z| * |g z.1 * g z.2|) (μ.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop
  have hbound (n : ℕ) (z : G × G) : ‖F n z‖ ≤ Real.exp |p z| * |g z.1 * g z.2| := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    cases n with
    | zero => simpa using Real.one_le_exp (abs_nonneg (p z))
    | succ n =>
      have ha : |1 + p z / (↑(n+1 : ℕ) : ℝ)| ≤ Real.exp (|p z| / ↑(n+1 : ℕ)) := by
        refine (abs_add_le _ _).trans ?_
        have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
        rw [abs_one, abs_div, abs_of_nonneg hn, add_comm]
        exact Real.add_one_le_exp _
      refine (pow_le_pow_left₀ (abs_nonneg _) ha (n+1)).trans_eq ?_
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity)]
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ.prod μ) atTop
      (𝓝 (∫ z, Real.exp (p z) * (g z.1 * g z.2) ∂μ.prod μ)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
      hb (fun n => ae_of_all _ (hbound n)) (ae_of_all _ fun z =>
        (Real.tendsto_one_add_div_pow_exp (p z)).mul_const _)
  exact ge_of_tendsto ht (Eventually.of_forall fun n => power_pos μ c hc J hJ n n g hg)

/-- Positive exponential kernel tested on a continuous real function. -/
theorem xy_exp_kernel {ι : Type*} [Fintype ι] (c : ι → G → ℝ)
    (hc : ∀ i, Continuous (c i)) (J : ι → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (g : G → ℝ) (hg : Continuous g) :
    0 ≤ ∫ z : G × G, Real.exp (∑ i, J i * (c i z.1 * c i z.2)) *
      (g z.1 * g z.2) ∂μ.prod μ := by
  exact exp_pos μ c hc J hJ g hg

/-- The sum/difference map preserves product Haar probability. -/
theorem xy_sum_diff [μ.IsAddHaarMeasure] (half : ∀ x : G, ∃ u, u + u = x)
    (F : G × G → ℝ) (hF : Continuous F) :
    (∫ z : G × G, F (z.1 + z.2, z.1 - z.2) ∂μ.prod μ) =
      ∫ z, F z ∂μ.prod μ := by
  let D : G × G →+ G × G :=
    { toFun := fun z => (z.1 + z.2, z.1 - z.2)
      map_zero' := by simp
      map_add' := by intro x y; ext <;> simp <;> abel }
  have hd : Continuous D := by
    change Continuous (fun z : G × G => (z.1 + z.2, z.1 - z.2))
    fun_prop
  have hsurj : Function.Surjective D := by
    rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := half (x+y)
    refine ⟨(u,x-u), Prod.ext ?_ ?_⟩
    · change u + (x-u) = x
      abel
    · change u - (x-u) = y
      rw [show u - (x-u) = u + u - x by abel, hu]
      abel
  have hpres : MeasurePreserving D (μ.prod μ) (μ.prod μ) :=
    AddMonoidHom.measurePreserving hd hsurj rfl
  change (∫ z, F (D z) ∂μ.prod μ) = _
  rw [← integral_map hd.aemeasurable hF.aestronglyMeasurable, hpres.map_eq]

/-- Nonnegative two-replica covariance numerator for any two cosine
observables. J may vanish on either of the tested bonds. -/
theorem xy_duplicate_covariance [μ.IsAddHaarMeasure]
    (half : ∀ x : G, ∃ u, u + u = x) {ι : Type*} [Fintype ι]
    (c s : ι → G → ℝ) (hc : ∀ i, Continuous (c i)) (hs : ∀ i, Continuous (s i))
    (hplus : ∀ i u v, c i (u+v) = c i u * c i v - s i u * s i v)
    (hminus : ∀ i u v, c i (u-v) = c i u * c i v + s i u * s i v)
    (J : ι → ℝ) (hJ : ∀ i, 0 ≤ J i) (a b : ι) :
    0 ≤ ∫ z : G × G, (c a z.1 - c a z.2) * (c b z.1 - c b z.2) *
      Real.exp (∑ i, J i * (c i z.1 + c i z.2)) ∂μ.prod μ := by
  let F := fun z : G × G => (c a z.1 - c a z.2) * (c b z.1 - c b z.2) *
    Real.exp (∑ i, J i * (c i z.1 + c i z.2))
  have hF : Continuous F := by unfold F; fun_prop
  change 0 ≤ ∫ z, F z ∂μ.prod μ
  rw [← xy_sum_diff μ half F hF]
  let g := fun x => 2 * s a x * s b x
  have he (z : G × G) : F (z.1 + z.2, z.1 - z.2) =
      Real.exp (∑ i, (2 * J i) * (c i z.1 * c i z.2)) * (g z.1 * g z.2) := by
    change (c a (z.1+z.2) - c a (z.1-z.2)) * (c b (z.1+z.2) - c b (z.1-z.2)) *
      Real.exp (∑ i, J i * (c i (z.1+z.2) + c i (z.1-z.2))) = _
    have hsum (i) : J i * (c i (z.1+z.2) + c i (z.1-z.2)) =
        (2 * J i) * (c i z.1 * c i z.2) := by rw [hplus, hminus]; ring
    simp_rw [hsum]
    rw [hplus, hminus, hplus, hminus]
    unfold g
    ring
  simp_rw [he]
  exact exp_pos μ c hc (fun i => 2 * J i) (fun i => mul_nonneg (by norm_num) (hJ i))
    g (by unfold g; fun_prop)


/-- The Borel measurable space used for the angular coordinates. -/
@[instance_reducible]
noncomputable def angleMeasurableSpace : MeasurableSpace Real.Angle := borel Real.Angle

attribute [local instance] angleMeasurableSpace
local instance instBorelSpaceAngleGinibre : BorelSpace Real.Angle := ⟨rfl⟩

/-- Specialization to angular differences on any finite graph. -/
theorem xy_torus_covariance {n : ℕ}
    (ν : Measure (Fin n → Real.Angle)) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    (J : Fin n × Fin n → ℝ) (hJ : ∀ i, 0 ≤ J i) (a b : Fin n × Fin n) :
    let c := fun (i : Fin n × Fin n) (x : Fin n → Real.Angle) =>
      Real.Angle.cos (x i.1 - x i.2)
    0 ≤ ∫ z : (Fin n → Real.Angle) × (Fin n → Real.Angle),
      (c a z.1 - c a z.2) * (c b z.1 - c b z.2) *
      Real.exp (∑ i, J i * (c i z.1 + c i z.2)) ∂ν.prod ν := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let _ : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let _ : SecondCountableTopology Real.Angle :=
    inferInstanceAs (SecondCountableTopology (AddCircle (2 * Real.pi)))
  have half (t : Real.Angle) : ∃ u, u + u = t := by
    refine Real.Angle.induction_on t fun r => ?_
    refine ⟨↑(r/2 : ℝ), ?_⟩
    rw [← Real.Angle.coe_add, add_halves]
  have halves (x : Fin n → Real.Angle) : ∃ u, u + u = x := by
    choose u hu using fun i => half (x i)
    exact ⟨u, funext hu⟩
  let d := fun (i : Fin n × Fin n) (x : Fin n → Real.Angle) => x i.1 - x i.2
  refine xy_duplicate_covariance ν halves (fun i x => Real.Angle.cos (d i x))
    (fun i x => Real.Angle.sin (d i x)) (fun i => Real.Angle.continuous_cos.comp
      ((continuous_apply i.1).sub (continuous_apply i.2)))
    (fun i => Real.Angle.continuous_sin.comp
      ((continuous_apply i.1).sub (continuous_apply i.2))) ?_ ?_ J hJ a b
  · intro i u v
    rw [show d i (u + v) = d i u + d i v by simp only [d, Pi.add_apply]; abel,
      Real.Angle.cos_add]
  · intro i u v
    rw [show d i (u - v) = d i u + -(d i v) by simp only [d, Pi.sub_apply]; abel,
      Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg, mul_neg, sub_neg_eq_add]

end Coelestis.CriticalPhenomena.Ginibre
