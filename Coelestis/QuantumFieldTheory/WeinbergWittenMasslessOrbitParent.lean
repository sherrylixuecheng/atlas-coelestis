import Coelestis.QuantumFieldTheory.WeinbergWittenSpinPacketsParent
import Coelestis.QuantumFieldTheory.MassiveLittleGroup

/-!
# QF-22 · The concrete nonzero future massless orbit

The Physlib spin projection preserves the future branch of the null
cone. In spatial coordinates the time component is the Euclidean
momentum norm. Pulling the action back through this chart gives an
actual action on the nonzero spatial momenta. Restricted Lorentz
orbit classification and surjectivity of the spin projection make
this action transitive and supply a section.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {k : V3 // k ≠ 0}

/-- Spatial chart of the transformed future massless momentum.
At the coordinate origin the formula returns zero. -/
noncomputable def weinbergWittenMasslessSpatialAction (g : Spin) (k : V3) : V3 :=
  weinbergWittenSpatialChart (weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k)

open private atlasRealVector atlasSquare_eq_product atlasRealVector_spin spin_preserves_atlasSquare from
  Coelestis.QuantumFieldTheory.WeinbergWittenSpinPacketsParent
open private spinLorentz_apply from Coelestis.QuantumFieldTheory.WeinbergWittenSpinCoverParent
open private restricted_timeComponent_pos_iff from Coelestis.QuantumFieldTheory.MassiveLittleGroup

private theorem massless_shell_square (k : V3) :
    weinbergWittenMinkowskiSquare (weinbergWittenMasslessShell k) = 0 := by
  simp [weinbergWittenMinkowskiSquare, weinbergWittenMasslessShell,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

private theorem massless_shell_realVector_time (k : V3) :
    (atlasRealVector (weinbergWittenMasslessShell k)).timeComponent = ‖k‖ := by
  change (weinbergWittenMasslessShell k (weinbergWittenSpinIndices.symm (Sum.inl 0))).re = ‖k‖
  simp [weinbergWittenMasslessShell, weinbergWittenSpinIndices]

private theorem massless_shell_realVector_ne_zero {k : V3} (hk : k ≠ 0) :
    atlasRealVector (weinbergWittenMasslessShell k) ≠ 0 := by
  intro h
  have he := congrArg Lorentz.Vector.timeComponent h
  rw [massless_shell_realVector_time] at he
  exact hk (norm_eq_zero.mp (by simpa using he))

private theorem chart_eq_of_realVector_eq {p q : P} (h : atlasRealVector p = atlasRealVector q) :
    weinbergWittenSpatialChart p = weinbergWittenSpatialChart q := by
  apply WithLp.ofLp_injective 2
  funext j
  have hj := congrArg (fun v : Lorentz.Vector 3 => v (weinbergWittenSpinIndices j.succ)) h
  simpa [atlasRealVector, weinbergWittenSpatialChart] using hj

/-- The spin projection sends a nonzero future massless momentum
to a positive-energy momentum represented by the same shell chart. -/
theorem weinberg_witten_spin_preserves_future_massless_shell
    (g : SL(2, ℂ)) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) :
    0 < ((weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k) 0).re ∧
      weinbergWittenMasslessSpatialAction g k ≠ 0 ∧
      weinbergWittenMasslessShell (weinbergWittenMasslessSpatialAction g k) =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k := by
  let p := weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k
  let k' := weinbergWittenSpatialChart p
  let u := atlasRealVector (weinbergWittenMasslessShell k)
  have hNull : weinbergWittenMinkowskiSquare p = 0 := by
    change weinbergWittenMinkowskiSquare
      (weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k) = 0
    rw [spin_preserves_atlasSquare, massless_shell_square]
  have hUNull : Lorentz.Vector.minkowskiProduct u u = 0 :=
    (atlasSquare_eq_product (weinbergWittenMasslessShell k)).symm.trans (massless_shell_square k)
  have hUTime : 0 < u.timeComponent := by
    rw [massless_shell_realVector_time]
    exact norm_pos_iff.mpr hk
  have hTime : 0 < (p 0).re := by
    have hFuture := (restricted_timeComponent_pos_iff
      (Lorentz.SL2C.toRestrictedLorentzGroup g) u (massless_shell_realVector_ne_zero hk)
      hUNull.ge).mp hUTime
    change 0 < (atlasRealVector p).timeComponent
    rw [atlasRealVector_spin]
    exact hFuture
  have hNorm : ‖k'‖ = (p 0).re := by
    apply (sq_eq_sq₀ (norm_nonneg _) hTime.le).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [k', weinbergWittenSpatialChart]
    unfold weinbergWittenMinkowskiSquare at hNull
    linarith
  have hImag (i : Fin 4) : (p i).im = 0 := by
    change ((weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k) i).im = 0
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum, spinLorentz_apply,
      Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    fin_cases j <;> simp [weinbergWittenMasslessShell]
  have hk' : k' ≠ 0 := norm_pos_iff.mp (by rw [hNorm]; exact hTime)
  refine ⟨hTime, hk', ?_⟩
  change weinbergWittenMasslessShell k' = p
  ext i
  apply Complex.ext
  · fin_cases i
    · exact hNorm
    all_goals simp [weinbergWittenMasslessShell, k', weinbergWittenSpatialChart]
  · fin_cases i <;> simp [weinbergWittenMasslessShell, hImag]

private theorem shell_chart_leftInverse :
    Function.LeftInverse weinbergWittenSpatialChart weinbergWittenMasslessShell := by
  intro k
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [weinbergWittenSpatialChart, weinbergWittenMasslessShell]

/-- The actual spin-group action on the nonzero spatial chart. -/
@[instance_reducible] private noncomputable def masslessSpinAction :
    MulAction (SL(2, ℂ)) {k : EuclideanSpace ℝ (Fin 3) // k ≠ 0} where
  smul g k := ⟨weinbergWittenMasslessSpatialAction g k.val,
    (weinberg_witten_spin_preserves_future_massless_shell g k.val k.property).2.1⟩
  one_smul k := by
    apply Subtype.ext
    change weinbergWittenMasslessSpatialAction 1 k.val = k.val
    rw [weinbergWittenMasslessSpatialAction, map_one, one_mulVec]
    exact shell_chart_leftInverse k.val
  mul_smul g h k := by
    apply Subtype.ext
    change weinbergWittenSpatialChart
      (weinbergWittenSpinLorentz (g * h) *ᵥ weinbergWittenMasslessShell k.val) =
      weinbergWittenSpatialChart (weinbergWittenSpinLorentz g *ᵥ
        weinbergWittenMasslessShell (weinbergWittenMasslessSpatialAction h k.val))
    rw [(weinberg_witten_spin_preserves_future_massless_shell h k.val k.property).2.2,
      map_mul, mulVec_mulVec]

/-- The spin action on the nonzero massless spatial chart is
equivariant with the four-momentum shell and has a single orbit. -/
theorem weinberg_witten_massless_spin_orbit :
    ∃ action : MulAction Spin X,
    letI := action
    (∀ (g : Spin) (x : X), (g • x).val = weinbergWittenMasslessSpatialAction g x.val) ∧
    (∀ (g : Spin) (x : X),
      weinbergWittenMasslessShell (g • x).val =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val) ∧
    ∀ x y : X, ∃ g : Spin, g • x = y := by
  let := masslessSpinAction
  have hOrbit (g : Spin) (x : X) :
      weinbergWittenMasslessShell (g • x).val =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val :=
    (weinberg_witten_spin_preserves_future_massless_shell g x.val x.property).2.2
  refine ⟨masslessSpinAction, fun _ _ => rfl, hOrbit, ?_⟩
  intro x y
  let u := atlasRealVector (weinbergWittenMasslessShell x.val)
  let v := atlasRealVector (weinbergWittenMasslessShell y.val)
  have hu : Lorentz.Vector.minkowskiProduct u u = 0 :=
    (atlasSquare_eq_product _).symm.trans (massless_shell_square x.val)
  have hv : Lorentz.Vector.minkowskiProduct v v = 0 :=
    (atlasSquare_eq_product _).symm.trans (massless_shell_square y.val)
  have hTimeX : 0 < u.timeComponent := by
    rw [massless_shell_realVector_time]
    exact norm_pos_iff.mpr x.property
  have hTimeY : 0 < v.timeComponent := by
    rw [massless_shell_realVector_time]
    exact norm_pos_iff.mpr y.property
  obtain ⟨L, hL⟩ := (momentum_orbit_iff u v (massless_shell_realVector_ne_zero x.property)
    (massless_shell_realVector_ne_zero y.property)).2
      ⟨hu.trans hv.symm, fun _ => iff_of_true hTimeX hTimeY⟩
  obtain ⟨g, hg⟩ := Lorentz.SL2C.toRestrictedLorentzGroup_surjective L
  refine ⟨g, Subtype.ext ?_⟩
  have h := chart_eq_of_realVector_eq (p := weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val)
    (q := weinbergWittenMasslessShell y.val) (by
      rw [atlasRealVector_spin]
      change (Lorentz.SL2C.toRestrictedLorentzGroup g).val • u = v
      rw [hg]
      exact hL)
  exact h.trans (shell_chart_leftInverse y.val)

end Coelestis.QuantumFieldTheory
