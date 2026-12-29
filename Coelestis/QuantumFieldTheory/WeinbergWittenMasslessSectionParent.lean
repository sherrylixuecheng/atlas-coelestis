import Coelestis.QuantumFieldTheory.WeinbergWittenMasslessJacobianParent
import Coelestis.QuantumFieldTheory.WignerOrbitLpInduction
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# QF-22 · A Borel spin section of the nonzero future cone

A Cayley–Klein rotation with a separate south-pole branch sends the
positive axis to the normalized target direction. Combined with a
longitudinal boost it gives a Borel section of the spin orbit.
The concrete invariant measure then supplies the ambient spectral
action used in the Wigner packet construction.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups MeasureTheory Set
open Filter
open scoped ENNReal InnerProductSpace Topology
open scoped ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {k : V3 // k ≠ 0}

local instance spinMeasurableSpace : MeasurableSpace Spin :=
  inferInstanceAs (MeasurableSpace {M : Matrix (Fin 2) (Fin 2) ℂ // M.det = 1})

private noncomputable def direction (x : X) (i : Fin 3) : ℝ :=
  x.val (![1, 2, 0] i) / ‖x.val‖

private theorem direction_measurable (i : Fin 3) : Measurable (fun x => direction x i) := by
  unfold direction
  fun_prop

private theorem direction_unit (x : X) :
    direction x 0 ^ 2 + direction x 1 ^ 2 + direction x 2 ^ 2 = 1 := by
  have hNorm := EuclideanSpace.real_norm_sq_eq x.val
  rw [Fin.sum_univ_three] at hNorm
  simp [direction]
  field_simp [norm_ne_zero_iff.mpr x.property]
  linarith

private noncomputable def sectionRadius (x : X) : ℝ := √((1 + direction x 2) / 2)

private noncomputable def sectionA (x : X) : ℂ :=
  if direction x 2 = -1 then 0 else ⟨sectionRadius x, 0⟩

private noncomputable def sectionB (x : X) : ℂ :=
  if direction x 2 = -1 then 1
  else ⟨direction x 0 / (2 * sectionRadius x), direction x 1 / (2 * sectionRadius x)⟩

private theorem sectionRadius_measurable : Measurable sectionRadius := by
  unfold sectionRadius
  exact Real.continuous_sqrt.measurable.comp
    ((measurable_const.add (direction_measurable 2)).div_const 2)

private theorem sectionA_measurable : Measurable sectionA := by
  unfold sectionA
  exact Measurable.ite ((direction_measurable 2) (measurableSet_singleton (-1)))
    measurable_const (Complex.continuous_ofReal.measurable.comp sectionRadius_measurable)

private theorem sectionB_measurable : Measurable sectionB := by
  unfold sectionB
  exact Measurable.ite ((direction_measurable 2) (measurableSet_singleton (-1))) measurable_const
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (((direction_measurable 0).div (measurable_const.mul sectionRadius_measurable)).prodMk
        ((direction_measurable 1).div (measurable_const.mul sectionRadius_measurable))))

private theorem sectionRadius_pos (x : X) (hSouth : direction x 2 ≠ -1) :
    0 < (1 + direction x 2) / 2 := by
  have hUnit := direction_unit x
  have hLower : -1 ≤ direction x 2 := by nlinarith
  have hStrict := hLower.lt_of_ne (Ne.symm hSouth)
  linarith

private theorem section_unit (x : X) : normSq (sectionA x) + normSq (sectionB x) = 1 := by
  by_cases hSouth : direction x 2 = -1
  · simp [sectionA, sectionB, hSouth]
  have hUnit := direction_unit x
  have hSq : sectionRadius x ^ 2 = (1 + direction x 2) / 2 :=
    Real.sq_sqrt (sectionRadius_pos x hSouth).le
  have hRadius : 0 < sectionRadius x := Real.sqrt_pos.mpr (sectionRadius_pos x hSouth)
  simp [sectionA, sectionB, hSouth, normSq_mk]
  field_simp [hRadius.ne']
  nlinarith

private noncomputable def sectionRotation (x : X) : Spin :=
  Lorentz.SL2C.cayleyKlein (sectionA x) (sectionB x) (section_unit x)

private theorem section_rotation_column (x : X) (i : Fin 3) :
    (Lorentz.SL2C.toLorentzGroup (sectionRotation x)).1 (Sum.inr i) (Sum.inr 2) =
      direction x i := by
  change (Lorentz.SL2C.cayleyKleinRotation _ _ (section_unit x)).1.1 _ _ = _
  rw [Lorentz.SL2C.cayleyKleinRotation_inr_inr]
  have hUnit := direction_unit x
  by_cases hSouth : direction x 2 = -1
  · have hx : direction x 0 = 0 := by nlinarith
    have hy : direction x 1 = 0 := by nlinarith
    fin_cases i <;> simp [sectionA, sectionB, hx, hy, hSouth]
  have hSq : sectionRadius x ^ 2 = (1 + direction x 2) / 2 :=
    Real.sq_sqrt (sectionRadius_pos x hSouth).le
  have hRadius : 0 < sectionRadius x := Real.sqrt_pos.mpr (sectionRadius_pos x hSouth)
  fin_cases i <;> simp [sectionA, sectionB, hSouth, normSq_mk]
  · field_simp [hRadius.ne']
  · field_simp [hRadius.ne']
  · field_simp [hRadius.ne']; nlinarith

private theorem section_rotation_measurable : Measurable sectionRotation := by
  have hConj : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_)
  fin_cases i <;> fin_cases j
  · exact sectionA_measurable
  · exact (hConj.comp sectionB_measurable).neg
  · exact sectionB_measurable
  · exact hConj.comp sectionA_measurable

private theorem section_boost_measurable :
    Measurable (fun x : X => weinbergWittenSpinLongitudinal ‖x.val‖) := by
  have hParam : Measurable (fun x : X => (((√‖x.val‖)⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sqrt.measurable.comp measurable_subtypeVal.norm).inv)
  have hMat (x : X) : (weinbergWittenSpinLongitudinal ‖x.val‖).val =
      !![(((√‖x.val‖)⁻¹ : ℝ) : ℂ), 0; 0, ((((√‖x.val‖)⁻¹ : ℝ) : ℂ))⁻¹] := by
    simp only [weinbergWittenSpinLongitudinal, dite_eq_left (norm_pos_iff.mpr x.property)]
    rfl
  have hVal : Measurable (fun x : X => (weinbergWittenSpinLongitudinal ‖x.val‖).val) := by
    simp_rw [hMat]
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hParam
    · exact measurable_const
    · exact measurable_const
    · exact hParam.inv
  exact hVal.subtype_mk

open private spinLorentz_apply timeColumn_rotation timeRow_rotation from
  Coelestis.QuantumFieldTheory.WeinbergWittenSpinCoverParent
open private shell_chart_leftInverse from
  Coelestis.QuantumFieldTheory.WeinbergWittenMasslessOrbitParent

local instance spinBorelSpace : BorelSpace Spin :=
  inferInstanceAs (BorelSpace {M : Matrix (Fin 2) (Fin 2) ℂ // M.det = 1})

local instance spinSecondCountable : SecondCountableTopology Spin :=
  TopologicalSpace.secondCountableTopology_induced Spin (Fin 2 → Fin 2 → ℂ) (fun g => g.val)

private theorem section_rotation_shell (x : X) :
    weinbergWittenSpinLorentz (sectionRotation x) *ᵥ weinbergWittenAxialMomentum ‖x.val‖ =
      weinbergWittenMasslessShell x.val := by
  let L := Lorentz.SL2C.cayleyKleinRotation (sectionA x) (sectionB x) (section_unit x)
  have hCol (i : Fin 1 ⊕ Fin 3) :
      (Lorentz.SL2C.toLorentzGroup (sectionRotation x)).1 i (Sum.inl 0) =
        if i = Sum.inl 0 then 1 else 0 := timeColumn_rotation L i
  have hRow (i : Fin 1 ⊕ Fin 3) :
      (Lorentz.SL2C.toLorentzGroup (sectionRotation x)).1 (Sum.inl 0) i =
        if i = Sum.inl 0 then 1 else 0 := timeRow_rotation L i
  have hSpaceCol (i : Fin 3) :
      Lorentz.SL2C.toMatrix (sectionRotation x) (Sum.inr i) (Sum.inl 0) = 0 := by
    simpa using hCol (Sum.inr i)
  have hDirection (i : Fin 3) :
      Lorentz.SL2C.toMatrix (sectionRotation x) (Sum.inr i) (Sum.inr 2) = direction x i :=
    section_rotation_column x i
  have hE := norm_ne_zero_iff.mpr x.property
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, weinbergWittenAxialMomentum,
      weinbergWittenMasslessShell, spinLorentz_apply, weinbergWittenSpinIndices,
      hSpaceCol, hDirection, hRow, direction, hE]

private theorem massless_action_zero (g : Spin) : weinbergWittenMasslessSpatialAction g 0 = 0 := by
  have hShell : weinbergWittenMasslessShell (0 : V3) = 0 := by
    ext j
    fin_cases j <;> simp [weinbergWittenMasslessShell]
  have hChart : weinbergWittenSpatialChart (0 : Fin 4 → ℂ) = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [weinbergWittenSpatialChart]
  rw [weinbergWittenMasslessSpatialAction, hShell, mulVec_zero, hChart]

open private masslessShell_continuous spatialChart_continuous masslessShell_rest from
  Coelestis.QuantumFieldTheory.WeinbergWittenSpectralGeneratorsParent

private theorem exists_axial_reference :
    ∃ o : X, weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 := by
  let k : V3 := WithLp.toLp 2 ![1, 0, 0]
  have hNorm : ‖k‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [k]
  have hNonzero : k ≠ 0 := norm_ne_zero_iff.mp (by rw [hNorm]; norm_num)
  refine ⟨⟨k, hNonzero⟩, ?_⟩
  ext j
  fin_cases j <;> simp [weinbergWittenMasslessShell, weinbergWittenAxialMomentum, hNorm, k]

/-- There is a Borel spin lift from the unit positive axial momentum
to every nonzero future null momentum. -/
theorem weinberg_witten_massless_borel_section :
    ∃ s : X → Spin, @Measurable X Spin _ (borel Spin) s ∧
      ∀ x : X, weinbergWittenSpinLorentz (s x) *ᵥ weinbergWittenAxialMomentum 1 =
        weinbergWittenMasslessShell x.val := by
  let s : X → Spin := fun x => sectionRotation x * weinbergWittenSpinLongitudinal ‖x.val‖
  have hMeas : Measurable s := by
    exact section_rotation_measurable.mul section_boost_measurable
  refine ⟨s, ?_, fun x => ?_⟩
  · rw [← BorelSpace.measurable_eq (α := Spin)]
    exact hMeas
  · change weinbergWittenSpinLorentz (sectionRotation x * weinbergWittenSpinLongitudinal ‖x.val‖)
        *ᵥ weinbergWittenAxialMomentum 1 = _
    rw [map_mul, ← mulVec_mulVec,
      (weinberg_witten_spin_longitudinal_transports_axis ‖x.val‖ 0
        (norm_pos_iff.mpr x.property)).1]
    exact section_rotation_shell x

/-- The concrete shell supplies a section and equivariant action with
the invariant ambient spectral measure and a measurable Wigner cocycle. -/
theorem weinberg_witten_massless_wigner_data :
    ∃ action : MulAction Spin X,
    letI := action
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x),
      weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
      @Measurable X Spin _ (borel Spin) s ∧
      (∀ (g : Spin) (x : X), weinbergWittenMasslessShell (g • x).val =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val) ∧
      (∀ g : Spin, MeasurePreserving (weinbergWittenNonzeroOrbitAct g)
        weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure) ∧
      ∀ g : Spin, @Measurable X (MulAction.stabilizer Spin o) _
        (borel (MulAction.stabilizer Spin o)) (wignerOrbitCocycle o s hs g) := by
  obtain ⟨action, hAction, hShell, _⟩ := weinberg_witten_massless_spin_orbit
  let := action
  obtain ⟨o, ho⟩ := exists_axial_reference
  obtain ⟨s, hMeasBorel, hSection⟩ := weinberg_witten_massless_borel_section
  have hs (x : X) : s x • o = x := by
    apply Subtype.ext
    apply shell_chart_leftInverse.injective
    rw [hShell, ho, hSection]
  have hPreserve (g : Spin) : MeasurePreserving (weinbergWittenNonzeroOrbitAct g)
      weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure := by
    have hExtend : weinbergWittenNonzeroOrbitAct g = weinbergWittenMasslessSpatialAction g := by
      ext1 x
      by_cases hx : x = 0
      · simp [weinbergWittenNonzeroOrbitAct, hx, massless_action_zero]
      · simpa [weinbergWittenNonzeroOrbitAct, hx] using hAction g (⟨x, hx⟩ : X)
    rw [hExtend]
    exact weinberg_witten_massless_measure_preserved g
  refine ⟨action, o, s, hs, ho, hMeasBorel, hShell, hPreserve, fun g => ?_⟩
  have hMeas : Measurable s := by
    rw [BorelSpace.measurable_eq (α := Spin)]
    exact hMeasBorel
  have hActionVal : Measurable (fun x : X => (g • x).val) := by
    simp_rw [hAction g]
    exact (weinberg_witten_massless_measure_preserved g).measurable.comp measurable_subtypeVal
  have hActionMeas : Measurable (fun x : X => g • x) := hActionVal.subtype_mk
  rw [← BorelSpace.measurable_eq (α := MulAction.stabilizer Spin o)]
  exact (((hMeas.comp hActionMeas).inv.mul_const g).mul hMeas).subtype_mk

private noncomputable def circleComplexRotation : Circle →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun a :=
    { DistribMulAction.toLinearEquiv ℂ ℂ a with
      norm_map' z := by change ‖(a : ℂ) * z‖ = ‖z‖; rw [norm_mul, Circle.norm_coe, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun z => by change (1 : ℂ) * z = z; exact one_mul z
  map_mul' a b := LinearIsometryEquiv.ext fun z => by
    change (↑(a * b) : ℂ) * z = (a : ℂ) * ((b : ℂ) * z)
    rw [Circle.coe_mul, mul_assoc]

/-- Continuous little-group characters induce a complex linear isometric
representation on massless spectral packets. On ambient packets restricted
to the nonzero orbit, its action agrees with the physical spectral pullback. -/
theorem weinberg_witten_massless_wigner_lp :
    ∃ action : MulAction Spin X,
    letI := action
    let μ := weinbergWittenMasslessMeasure
    let ν := μ.comap (Subtype.val : X → V3)
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x)
      (hInclusion : MeasurePreserving (Subtype.val : X → V3) ν μ),
      weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
      ∀ (η : MulAction.stabilizer Spin o →* Circle), Continuous η →
        ∃ W : Spin →* (Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν),
          ∀ (g : Spin) (f : Lp ℂ 2 μ),
            ⇑(W g (Lp.compMeasurePreserving Subtype.val hInclusion f)) =ᵐ[ν]
              fun x : X => weinbergWittenSpectralPullback o s hs η g (⇑f) x.val := by
  obtain ⟨action, o, s, hs, hBase, _, _, hPreserve, hCocycle⟩ :=
    weinberg_witten_massless_wigner_data
  let := action
  let μ := weinbergWittenMasslessMeasure
  let ν := μ.comap (Subtype.val : X → V3)
  let i : X → V3 := Subtype.val
  have hOpen : MeasurableSet ({0}ᶜ : Set V3) := (measurableSet_singleton 0).compl
  have hNull : μ ({0} : Set V3) = 0 := weinberg_witten_massless_measure_regular.2.2.2
  have hRestrict : μ.restrict ({0}ᶜ : Set V3) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hNull
  have hi : MeasurePreserving i ν μ := by
    rw [← hRestrict]
    exact measurePreserving_subtypeVal hOpen
  have hiEmbed : MeasurableEmbedding i := MeasurableEmbedding.subtypeVal hOpen
  have hShift (g : Spin) : MeasurePreserving (fun x : X => g • x) ν ν := by
    let a := weinbergWittenNonzeroOrbitAct (V := V3) g
    have hComm : i ∘ (fun x : X => g • x) = a ∘ i := by
      funext x
      simp [i, a, weinbergWittenNonzeroOrbitAct, x.property]
    have hMeasVal : Measurable (fun x : X => (g • x).val) := by
      change Measurable (i ∘ (fun x : X => g • x))
      rw [hComm]
      exact (hPreserve g).measurable.comp hi.measurable
    have hMeas : Measurable (fun x : X => g • x) := hMeasVal.subtype_mk
    refine ⟨hMeas, hiEmbed.map_injective ?_⟩
    rw [Measure.map_map hi.measurable hMeas, hComm,
      ← Measure.map_map (hPreserve g).measurable hi.measurable, hi.map_eq, (hPreserve g).map_eq]
  refine ⟨action, o, s, hs, hi, hBase, fun η hη => ?_⟩
  let ρ := circleComplexRotation.comp η
  have hFiber (g : Spin) : Measurable (fun z : X × ℂ =>
      ρ (wignerOrbitCocycle o s hs g (g⁻¹ • z.1)) z.2) := by
    have hC : Measurable (wignerOrbitCocycle o s hs g) := by
      rw [BorelSpace.measurable_eq (α := MulAction.stabilizer Spin o)]
      exact hCocycle g
    exact ((continuous_subtypeVal.comp hη).measurable.comp
      (hC.comp ((hShift g⁻¹).measurable.comp measurable_fst))).mul measurable_snd
  obtain ⟨W, hW⟩ := wigner_induced_lp_representation ν o s hs ρ hShift hFiber
  refine ⟨W, fun g f => ?_⟩
  have hRest := Lp.coeFn_compMeasurePreserving f hi
  have hShiftRest := (hShift g⁻¹).quasiMeasurePreserving.ae_eq_comp hRest
  filter_upwards [hW g (Lp.compMeasurePreserving i hi f), hShiftRest] with x hx hfx
  rw [hx]
  change (η (wignerOrbitCocycle o s hs g (g⁻¹ • x)) : ℂ) *
    (Lp.compMeasurePreserving i hi f) (g⁻¹ • x) =
    weinbergWittenSpectralPullback o s hs η g f x.val
  change (Lp.compMeasurePreserving i hi f) (g⁻¹ • x) = f (g⁻¹ • x).val at hfx
  rw [hfx]
  simp [weinbergWittenSpectralPullback, weinbergWittenNonzeroOrbitAct,
    weinbergWittenOrbitMultiplier, x.property, (g⁻¹ • x).property]

set_option maxHeartbeats 1200000 in
/-- On the actual massless spectral chart, the covariant packet rank theorem
requires only the physical character, operator, kernel and punctured limit
inputs. The action, Borel section and invariant chart measure are supplied. -/
theorem weinberg_witten_massless_punctured_rank_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ} (m : ℤ) :
    ∃ action : MulAction Spin X,
    letI := action
    let μ := weinbergWittenMasslessMeasure
    let mom := weinbergWittenMasslessShell
    let coord := weinbergWittenSpatialChart
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x),
      mom o.val = weinbergWittenAxialMomentum 1 ∧
      @Measurable X Spin _ (borel Spin) s ∧
      (∀ (g : Spin) (x : X), mom (g • x).val = weinbergWittenSpinLorentz g *ᵥ mom x.val) ∧
      ∀
        (η : MulAction.stabilizer Spin o →* Circle)
        (hReference : ∀ (θ : ℝ) (k : MulAction.stabilizer Spin o), (k : Spin) = weinbergWittenSpinRotation θ →
          (η k : ℂ) = axialRotationPhase m (θ / 2))
        (A : V3 × V3 → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
        (hRegular : ∀ g w (z : V3 × V3), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
          ContinuousAt (weinbergWittenSmearedCovarianceDefect weinbergWittenSpinLorentz weinbergWittenNonzeroOrbitAct
            (weinbergWittenOrbitMultiplier o s hs η) A g w) z)
        (U : Spin →* (H →ₗ[ℂ] H))
        (hU : ∀ g u v, ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ)
        (packet : (V3 → ℂ) → H)
        (hPacket : ∀ (g : Spin) (φ : V3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          packet (weinbergWittenSpectralPullback o s hs η g (fun x => φ x)) =
            U g (packet (fun x => φ x)))
        (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
        (hOp : ∀ (g : Spin) (w : Fin r → P) (φ : V3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          O w (U g (packet (fun x => φ x))) =
            U g (O (fun j => weinbergWittenSpinLorentz (g⁻¹) *ᵥ w j) (packet (fun x => φ x))))
        (hRead : ∀ (g : Spin) (w : Fin r → P) (φ ψ : V3 → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
          HasCompactSupport φ → HasCompactSupport ψ → tsupport φ ×ˢ tsupport ψ ⊆
            {z : V3 × V3 | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0} →
          let f := weinbergWittenSpectralPullback o s hs η g (fun x => φ x)
          let h := weinbergWittenSpectralPullback o s hs η g (fun x => ψ x)
          Integrable (weinbergWittenSpectralPairing A w f h) (μ.prod μ) ∧
            (∫ z, weinbergWittenSpectralPairing A w f h z ∂μ.prod μ) =
              ⟪packet h, O w (packet f)⟫_ℂ)
        (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
        (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
          Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
            (𝓝[{z : V3 × V3 | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
            (𝓝 q)),
        |m| ≤ (r : ℤ) := by
  obtain ⟨action, o, s, hs, hBase, hSection, hOrbit, hPreserve, _⟩ :=
    weinberg_witten_massless_wigner_data
  let := action
  obtain ⟨hLocal, hFinite, hOpen, _⟩ := weinberg_witten_massless_measure_regular
  letI : IsLocallyFiniteMeasure weinbergWittenMasslessMeasure := hLocal
  letI : SFinite weinbergWittenMasslessMeasure := hFinite
  letI : weinbergWittenMasslessMeasure.IsOpenPosMeasure := hOpen
  refine ⟨action, o, s, hs, hBase, hSection, hOrbit, ?_⟩
  intro η hReference A hRegular U hU packet hPacket O hOp hRead a q hq hPunctured
  have hOrigin : weinbergWittenMasslessShell (0 : V3) = 0 := by
    ext j
    fin_cases j <;> simp [weinbergWittenMasslessShell]
  exact weinberg_witten_punctured_rank_bound_of_spin_packets
    weinbergWittenMasslessMeasure m weinbergWittenMasslessShell weinbergWittenSpatialChart
    masslessShell_continuous shell_chart_leftInverse spatialChart_continuous.continuousAt
    masslessShell_rest hOrigin hOrbit o hBase s hs η hReference A hRegular hPreserve
    U hU packet hPacket O hOp hRead a q hq hPunctured

end Coelestis.QuantumFieldTheory
