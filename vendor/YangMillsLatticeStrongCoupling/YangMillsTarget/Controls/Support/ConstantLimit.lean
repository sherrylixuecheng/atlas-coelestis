-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/Support/ConstantLimit.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.WilsonLattice
import YangMillsTarget.Continuation

/-! # Constant insertions: the continuum limit is the product of the constants

Support lemmas for the gauge-blind controls (`YangMillsTarget.Controls.OrderOfLimits`), stated for the lattice
objects of `YangMillsTarget.WilsonLattice`. For a Wilson family whose insertions are constants `c v`:

* `wilsonLaw_prob`: the Wilson law is a probability measure;
* `constant_converges`: `Converges` holds with the limit `∏ i, c (v i)` (a Riemann sum of the test function);
* `constant_limit`: any limit in the sense of `Converges` that is continuous on separated configurations
  equals `∏ i, c (v i)` there.

Also the small test-function facts the order-of-limits controls use: `all_sep` (one-point configurations are
separated), `timePair_separated` (the two time-axis points are separated) and the bump test `bumpTest`. -/
set_option autoImplicit false
noncomputable section
namespace YangMills.Controls
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators Pointwise

theorem wilsonEnergy_measurable (g : GaugeGroup) (l : ℕ+) :
    Measurable (wilsonEnergy : Configuration g l → ℝ) := by
  have hc : Continuous (wilsonEnergy : Configuration g l → ℝ) := by
    unfold wilsonEnergy plaquette
    fun_prop
  haveI : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  haveI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  exact hc.measurable

theorem trace_bound (g : GaugeGroup) (u : g.image) :
    |(u.val.val.trace).re| ≤ ((g.n+1 : ℕ) : ℝ) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => entry_norm_bound_of_unitary u.val.2 i i)).trans ?_
  simp

theorem wilsonEnergy_bound (g : GaugeGroup) (l : ℕ+) (U : Configuration g l) :
    |wilsonEnergy U| ≤ 2 * Fintype.card (Site l × Directions) := by
  unfold wilsonEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ p : Site l × Directions,
      |1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)| ≤ 2 := by
    intro p
    have hpos : (0:ℝ) < ((g.n+1 : ℕ) : ℝ) := by positivity
    have h1 := trace_bound g (plaquette U p.1 p.2.val.1 p.2.val.2)
    have h2 : |((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos]; exact (div_le_one hpos).mpr h1
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
  refine (Finset.sum_le_sum (fun p _ => h p)).trans ?_
  simp [mul_comm]

/-- (a) the Wilson law is a probability measure. -/
theorem wilsonLaw_prob (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : IsProbabilityMeasure (wilsonLaw g l β haar) := by
  constructor
  set prior : Measure (Configuration g l) := Measure.pi fun _ => haar with hprior
  set density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) with hdens
  have hmeas : Measurable density :=
    Real.measurable_exp.comp ((wilsonEnergy_measurable g l).const_mul _)
  have hint : Integrable density prior := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (|β| * (2 * Fintype.card (Site l × Directions)))) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
      _ = |β| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (wilsonEnergy_bound g l U) (abs_nonneg _)
  have hZ : 0 < ∫ V, density V ∂prior := integral_exp_pos hint
  change (prior.withDensity fun U => ENNReal.ofReal (density U / ∫ V, density V ∂prior)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]


/-! ## Constant insertions -/

theorem finiteMoment_const {g : GaugeGroup} (C : WilsonFamily g) (c : C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c v) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) :
    C.finiteMoment N p v x = ∏ i, c (v i) := by
  haveI := C.probability
  haveI := wilsonLaw_prob g (C.period p * C.denominator N) (C.beta N p) C.haar
  unfold WilsonFamily.finiteMoment
  simp only [hins]
  simp

/-! ## Flattening `Points n` to `Fin n × Fin 4 → ℝ` -/

/-- Coordinates of a configuration of `n` points, as a linear isometry. -/
def flatE (n : ℕ) : Points n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 4) where
  toFun x := WithLp.toLp 2 fun j => x j.1 j.2
  invFun y := WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => y (i, a)
  map_add' x y := rfl
  map_smul' r x := rfl
  left_inv x := rfl
  right_inv y := rfl
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun j : Fin n × Fin 4 => x j.1 j.2 : EuclideanSpace ℝ (Fin n × Fin 4))‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The configuration with the given coordinates. -/
def unflat (n : ℕ) : (Fin n × Fin 4 → ℝ) ≃ᵐ Points n :=
  (MeasurableEquiv.toLp 2 (Fin n × Fin 4 → ℝ)).trans (flatE n).symm.toHomeomorph.toMeasurableEquiv

theorem unflat_apply (n : ℕ) (y : Fin n × Fin 4 → ℝ) :
    unflat n y = WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => y (i, a) := rfl

theorem unflat_preserving (n : ℕ) : MeasurePreserving (unflat n) volume volume :=
  (flatE n).symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n × Fin 4))

theorem unflat_continuous (n : ℕ) : Continuous (unflat n) :=
  (flatE n).symm.continuous.comp (PiLp.continuous_toLp 2 _)

/-! ## The Riemann sum -/

/-- The half-open cube `(-P/2, P/2]^(4n)`. -/
def cube (n : ℕ) (P : ℕ+) : Set (Fin n × Fin 4 → ℝ) :=
  Set.pi univ fun _ => Ioc (-((P.val : ℝ) / 2)) ((P.val : ℝ) / 2)

/-- The lattice point of a tuple of sites. -/
def pt (n : ℕ) (P D : ℕ+) (x : Fin n → Fin 4 → ZMod (P * D).val) : Fin n × Fin 4 → ℝ :=
  fun j => ((D.val : ℝ))⁻¹ * ((x j.1 j.2).valMinAbs : ℝ)

theorem pmul_cast (P D : ℕ+) : (((P * D).val : ℕ) : ℤ) = (P.val : ℤ) * (D.val : ℤ) := by
  rw [PNat.mul_coe]; push_cast; rfl

theorem mem_lat (n : ℕ) (D : ℕ+) (x : Fin n × Fin 4 → ℝ) :
    x ∈ ((D.val : ℝ))⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n × Fin 4))) :
      Set (Fin n × Fin 4 → ℝ)) ↔ ∀ j, ∃ k : ℤ, (k : ℝ) = D.val * x j := by
  rw [← Submodule.coe_pointwise_smul, SetLike.mem_coe, BoxIntegral.unitPartition.mem_smul_span_iff]
  simp [Set.mem_range]

theorem pt_bijective (n : ℕ) (P D : ℕ+) :
    Function.Bijective (fun x : Fin n → Fin 4 → ZMod (P * D).val =>
      (⟨pt n P D x, by
        have hD : (0:ℝ) < D.val := by exact_mod_cast D.pos
        refine ⟨fun j _ => ?_, (mem_lat n D _).mpr fun j => ⟨(x j.1 j.2).valMinAbs, ?_⟩⟩
        · have hk := ZMod.valMinAbs_mem_Ioc (x j.1 j.2)
          have h1 : -((P.val : ℝ) * D.val) < ((x j.1 j.2).valMinAbs : ℝ) * 2 := by
            have := hk.1; rw [pmul_cast] at this; exact_mod_cast this
          have h2 : ((x j.1 j.2).valMinAbs : ℝ) * 2 ≤ (P.val : ℝ) * D.val := by
            have := hk.2; rw [pmul_cast] at this; exact_mod_cast this
          change -((P.val : ℝ) / 2) < (D.val : ℝ)⁻¹ * _ ∧ (D.val : ℝ)⁻¹ * _ ≤ (P.val : ℝ) / 2
          rw [inv_mul_eq_div, lt_div_iff₀ hD, div_le_iff₀ hD]
          constructor <;> linarith
        · change _ = (D.val : ℝ) * ((D.val : ℝ)⁻¹ * _)
          rw [mul_inv_cancel_left₀ hD.ne']⟩ :
        ↥(cube n P ∩ ((D.val : ℝ))⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n × Fin 4))) :
          Set (Fin n × Fin 4 → ℝ))))) := by
  have hD : (0:ℝ) < D.val := by exact_mod_cast D.pos
  constructor
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    funext i a
    have h1 := congrFun h (i, a)
    simp only [pt] at h1
    have h2 := mul_left_cancel₀ (inv_ne_zero hD.ne') h1
    exact ZMod.valMinAbs_inj.mp (by exact_mod_cast h2)
  · rintro ⟨y, hy1, hy2⟩
    rw [mem_lat] at hy2
    choose k hk using hy2
    refine ⟨fun i a => ((k (i, a) : ℤ) : ZMod (P * D).val), Subtype.ext ?_⟩
    funext j
    have hj := hy1 j (mem_univ j)
    have hv : (((k j : ℤ) : ZMod (P * D).val)).valMinAbs = k j := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_⟩
      have h1 : -((P.val : ℝ) * D.val) < (k j : ℝ) * 2 := by
        rw [hk j]; have := mul_lt_mul_of_pos_left hj.1 hD; linarith
      have h2 : (k j : ℝ) * 2 ≤ (P.val : ℝ) * D.val := by
        rw [hk j]; have := mul_le_mul_of_nonneg_left hj.2 hD.le; linarith
      rw [pmul_cast]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    change (D.val : ℝ)⁻¹ * (((((k (j.1, j.2) : ℤ) : ZMod (P * D).val)).valMinAbs : ℤ) : ℝ) = y j
    rw [show ((j.1, j.2) : Fin n × Fin 4) = j from rfl, hv, hk j, inv_mul_cancel_left₀ hD.ne']

theorem lattice_sum (n : ℕ) (P D : ℕ+) (F : (Fin n × Fin 4 → ℝ) → ℝ) :
    ∑' z : ↥(cube n P ∩ ((D.val : ℝ))⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n × Fin 4))) :
      Set (Fin n × Fin 4 → ℝ))), F z = ∑ x : Fin n → Fin 4 → ZMod (P * D).val, F (pt n P D x) := by
  rw [← (Equiv.ofBijective _ (pt_bijective n P D)).tsum_eq, tsum_fintype]
  rfl

theorem riemann (n : ℕ) (P : ℕ+) (D : ℕ → ℕ+) (hD : Tendsto (fun N => (D N).val) atTop atTop)
    (G : (Fin n × Fin 4 → ℝ) → ℂ) (hG : Continuous G) (hsupp : ∀ y, y ∉ cube n P → G y = 0) :
    Tendsto (fun N => ((((D N).val : ℝ)⁻¹ : ℝ) : ℂ) ^ (4 * n) *
      ∑ x : Fin n → Fin 4 → ZMod (P * D N).val, G (pt n P (D N) x)) atTop (𝓝 (∫ y, G y)) := by
  have hs1 : Bornology.IsBounded (cube n P) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioc _ _
  have hs2 : MeasurableSet (cube n P) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hs3 : volume (frontier (cube n P)) = 0 :=
    (convex_pi fun _ _ => convex_Ioc _ _).addHaar_frontier volume
  have hcs : HasCompactSupport G :=
    HasCompactSupport.intro
      (K := Set.pi univ fun _ : Fin n × Fin 4 => Icc (-((P.val : ℝ) / 2)) ((P.val : ℝ) / 2))
      (isCompact_univ_pi fun _ => isCompact_Icc)
      (fun y hy => hsupp y fun h => hy (Set.pi_mono (fun _ _ => Ioc_subset_Icc_self) h))
  have hint : Integrable G := hG.integrable_of_hasCompactSupport hcs
  have real : ∀ F : (Fin n × Fin 4 → ℝ) → ℝ, Continuous F → (∀ y, y ∉ cube n P → F y = 0) →
      Tendsto (fun N => (((D N).val : ℝ)⁻¹) ^ (4 * n) *
        ∑ x : Fin n → Fin 4 → ZMod (P * D N).val, F (pt n P (D N) x)) atTop (𝓝 (∫ y, F y)) := by
    intro F hF hF0
    have h := (tendsto_tsum_div_pow_atTop_integral (cube n P) F hF hs1 hs2 hs3).comp hD
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF0] at h
    refine h.congr fun N => ?_
    simp only [Function.comp]
    rw [lattice_sum n P (D N) F, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, inv_pow,
      mul_comm n 4, div_eq_inv_mul]
  have hre := real (fun y => (G y).re) (Complex.continuous_re.comp hG)
    (fun y hy => by simp [hsupp y hy])
  have him := real (fun y => (G y).im) (Complex.continuous_im.comp hG)
    (fun y hy => by simp [hsupp y hy])
  have hlim : ∫ y, G y = ((∫ y, (G y).re : ℝ) : ℂ) + ((∫ y, (G y).im : ℝ) : ℂ) * Complex.I :=
    (integral_re_add_im hint).symm
  rw [hlim]
  have h := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  refine h.congr fun N => ?_
  simp only [Function.comp]
  push_cast
  rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Complex.re_add_im _

/-! ## Convergence -/

theorem eventually_suitable {g : GaugeGroup} (C : WilsonFamily g) (order : ℕ → ℕ)
    (ho : StrictMono order) {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ k : ℕ in atTop, C.suitable (order k) t := by
  obtain ⟨R, hR⟩ := t.hasCompactSupport.isBounded.exists_norm_le
  have hmono : StrictMono (fun k => (C.period (order k)).val) := C.periodStrict.comp ho
  have htend : Tendsto (fun k => ((C.period (order k)).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  filter_upwards [htend.eventually_gt_atTop (2 * R)] with k hk
  intro x hx i a
  have h1 : |x i a| ≤ R :=
    ((PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)).trans (hR x hx)
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem riemann_test {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n)
    (p : ℕ) (hp : C.suitable p t) :
    Tendsto (fun N => (C.mesh N : ℂ) ^ (4 * n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i))) atTop (𝓝 (∫ x, t x)) := by
  have hD : Tendsto (fun N => (C.denominator N).val) atTop atTop := C.denominatorStrict.tendsto_atTop
  have h := riemann n (C.period p) C.denominator hD (fun y => t (unflat n y))
    (t.continuous.comp (unflat_continuous n)) (fun y hy => by
      by_contra h0
      have hmem := hp (subset_tsupport _ h0)
      exact hy fun j _ => ⟨(hmem j.1 j.2).1, (hmem j.1 j.2).2.le⟩)
  rw [(unflat_preserving n).integral_comp' (f := unflat n) (fun x => t x)] at h
  exact h

/-- (b) forward: constant insertions converge to the product of the constants. -/
theorem constant_converges {g : GaugeGroup} (C : WilsonFamily g) (c : C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c v) (order : ℕ → ℕ) (ho : StrictMono order) :
    C.Converges order (fun {n} v _ => ∏ i : Fin n, c (v i)) := by
  intro n v t
  refine ⟨eventually_suitable C order ho t, fun _ => (∏ i, c (v i)) * ∫ x, t x, ?_, ?_⟩
  · intro p hp
    refine ((riemann_test C t p hp).const_mul (∏ i, c (v i))).congr fun N => ?_
    unfold WilsonFamily.smear
    simp only [finiteMoment_const C c hins]
    rw [← Finset.sum_mul]
    ring
  · have e : ∫ x, t x * (∏ i, c (v i)) = (∏ i, c (v i)) * ∫ x, t x := by
      rw [integral_mul_const, mul_comm]
    rw [e]
    exact tendsto_const_nhds

/-- (c) reverse: any limit of constant insertions that is continuous on separated configurations
is that product. -/
theorem constant_limit {g : GaugeGroup} (C : WilsonFamily g) (c : C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c v) (order : ℕ → ℕ) (ho : StrictMono order)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) (hconv : C.Converges order u)
    (hcont : ∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n)) :
    ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n →
      u v x = ∏ i, c (v i) := by
  intro n v x hx
  set K : ℂ := ∏ i, c (v i) with hK
  have key : ∀ t : WilsonFamily.SeparatedTest n, ∫ y, t y * u v y = ∫ y, t y * K := by
    intro t
    obtain ⟨hs1, row1, h1, l1⟩ := hconv n v t
    obtain ⟨-, row2, h2, l2⟩ := constant_converges C c hins order ho n v t
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [hs1] with k hk
    exact tendsto_nhds_unique (h2 _ hk) (h1 _ hk)
  have hU : IsOpen (WilsonFamily.separated n : Set (Points n)) := (WilsonFamily.separated n).isOpen
  have hf : ContinuousOn (fun y => u v y - K) (WilsonFamily.separated n) :=
    (hcont n v).sub continuousOn_const
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hf.locallyIntegrableOn hU.measurableSet) (by
      intro φ hφ hφc hφs
      let t : WilsonFamily.SeparatedTest n :=
        ⟨fun y => (φ y : ℂ), Complex.ofRealCLM.contDiff.comp hφ, hφc.comp_left Complex.ofReal_zero,
          (closure_mono (Function.support_comp_subset Complex.ofReal_zero φ)).trans hφs⟩
      have e : ∫ y, (φ y : ℂ) * u v y = ∫ y, (φ y : ℂ) * K := key t
      have i1 : Integrable (fun y => (φ y : ℂ) * u v y) := by
        have hc1 : Continuous (fun y => (φ y : ℂ) * u v y) := by
          refine continuous_of_tsupport fun y hy => ?_
          have hy' : y ∈ (WilsonFamily.separated n : Set (Points n)) :=
            hφs ((tsupport_mul_subset_left (f := fun y => (φ y : ℂ)) (g := u v)).trans
              (closure_mono (Function.support_comp_subset Complex.ofReal_zero φ)) hy)
          exact ((Complex.continuous_ofReal.comp hφ.continuous).continuousOn.mul (hcont n v)).continuousAt
            (hU.mem_nhds hy')
        exact hc1.integrable_of_hasCompactSupport
          (HasCompactSupport.mul_right (hφc.comp_left Complex.ofReal_zero))
      have i2 : Integrable (fun y => (φ y : ℂ) * K) :=
        (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).mul_const K
      calc ∫ y, φ y • (u v y - K) = ∫ y, ((φ y : ℂ) * u v y - (φ y : ℂ) * K) := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp [Complex.real_smul, mul_sub]
        _ = (∫ y, (φ y : ℂ) * u v y) - ∫ y, (φ y : ℂ) * K := integral_sub i1 i2
        _ = 0 := by rw [e, sub_self])
  have h2 : (fun y => u v y - K) =ᵐ[volume.restrict (WilsonFamily.separated n : Set (Points n))]
      fun _ => (0 : ℂ) := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    exact hae
  have h3 := Measure.eqOn_open_of_ae_eq h2 hU hf continuousOn_const hx
  exact sub_eq_zero.mp h3

/-! ## Separated configurations and bump tests -/

theorem all_sep (x : Points 1) : x ∈ WilsonFamily.separated 1 := fun i j _ => Subsingleton.elim i j

theorem timePair_separated (r : ℝ) (hr : 0 < r) :
    timeAxisPair r ∈ WilsonFamily.separated 2 := by
  change Function.Injective (timeAxisPair r).ofLp
  intro i j hij
  have h := congrArg (fun y : Spacetime => y (Fin.last 3)) hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [timeAxisPair, Fin.append, Fin.addCases] at h
       rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last, Fin.snoc_last] at h; linarith)

/-- A nonnegative bump at `x` supported in the closed ball of radius `ρ`. -/
def bumpTest (x : Points 1) (ρ : ℝ) (hρ : 0 < ρ) : WilsonFamily.SeparatedTest 1 :=
  let φ : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  ⟨fun y => (φ y : ℂ), Complex.ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left Complex.ofReal_zero, fun y _ => all_sep y⟩

theorem bumpTest_tsupport (x : Points 1) (ρ : ℝ) (hρ : 0 < ρ) :
    tsupport (bumpTest x ρ hρ) ⊆ Metric.closedBall x ρ := by
  let φ : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  exact (closure_mono (Function.support_comp_subset Complex.ofReal_zero φ)).trans φ.tsupport_eq.le

theorem bumpTest_real (x : Points 1) (ρ : ℝ) (hρ : 0 < ρ) (y : Points 1) :
    ∃ r : ℝ, 0 ≤ r ∧ bumpTest x ρ hρ y = (r : ℂ) :=
  let φ : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  ⟨φ y, φ.nonneg, rfl⟩

theorem bumpTest_center (x : Points 1) (ρ : ℝ) (hρ : 0 < ρ) : bumpTest x ρ hρ x = 1 := by
  let φ : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  change ((φ x : ℝ) : ℂ) = 1
  rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity : (0:ℝ) ≤ ρ / 2))]
  simp

end YangMills.Controls
