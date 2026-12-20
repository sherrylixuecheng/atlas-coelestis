import Mathlib

/-!
# QF-02 · Little-group induction on a momentum orbit

A choice of standard boost for each orbit point gives a stabilizer-valued
Wigner cocycle. Its cocycle law turns a unitary little-group representation
into a representation on wavefunctions on the orbit. When the momentum
measure is invariant, the action preserves the integrated squared norm.
A measurable standard-boost choice, descent to Hilbert equivalence classes,
strong continuity, and irreducible classification are separate.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

variable {G X : Type*} [Group G] [MulAction G X]

/-- Wigner transformation associated to an orbit section. -/
def wignerOrbitCocycle (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (g : G) (x : X) : MulAction.stabilizer G o :=
  ⟨(boost (g • x))⁻¹ * g * boost x, by
    change ((boost (g • x))⁻¹ * g * boost x) • o = o
    rw [mul_smul, mul_smul, hBoost x, inv_smul_eq_iff]
    exact (hBoost (g • x)).symm⟩

/-- The little-group element for successive boosts is the product at the
correct transported orbit points. -/
theorem wigner_orbit_cocycle (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (g h : G) (x : X) :
    wignerOrbitCocycle o boost hBoost (g * h) x =
      wignerOrbitCocycle o boost hBoost g (h • x) * wignerOrbitCocycle o boost hBoost h x := by
  apply Subtype.ext
  simp only [wignerOrbitCocycle, Subgroup.coe_mul, mul_smul]
  group

/-- The identity group element has trivial Wigner transformation. -/
theorem wigner_orbit_cocycle_one (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (x : X) : wignerOrbitCocycle o boost hBoost 1 x = 1 := by
  apply Subtype.ext
  simp [wignerOrbitCocycle]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Fiber action on ordinary wavefunctions using the inverse orbit displacement. -/
def wignerInducedMap (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V)) (g : G) :
    Module.End ℂ (X → V) where
  toFun f x := ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • x)) (f (g⁻¹ • x))
  map_add' f h := by ext x; simp
  map_smul' c f := by ext x; simp

/-- The maps induced on the full wavefunction module compose by group multiplication. -/
theorem wigner_induced_map_mul (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V)) (g h : G) :
    wignerInducedMap o boost hBoost ρ (g * h) =
      wignerInducedMap o boost hBoost ρ g * wignerInducedMap o boost hBoost ρ h := by
  ext f x
  change ρ (wignerOrbitCocycle o boost hBoost (g * h) ((g * h)⁻¹ • x)) (f ((g * h)⁻¹ • x)) =
    ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • x))
      (ρ (wignerOrbitCocycle o boost hBoost h (h⁻¹ • (g⁻¹ • x))) (f (h⁻¹ • (g⁻¹ • x))))
  simp only [mul_inv_rev, mul_smul, wigner_orbit_cocycle, smul_inv_smul, map_mul,
    LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- The identity acts trivially on wavefunctions. -/
theorem wigner_induced_map_one (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V)) :
    wignerInducedMap o boost hBoost ρ 1 = 1 := by
  ext f x
  simp [wignerInducedMap, wigner_orbit_cocycle_one]

/-- The induced action sends the zero wavefunction to zero. -/
theorem wigner_induced_map_zero (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V)) (g : G) :
    wignerInducedMap o boost hBoost ρ g 0 = 0 := by
  ext x
  simp [wignerInducedMap]

/-- The little-group induction action preserves the squared norm over an invariant momentum measure. -/
theorem wigner_induced_integrated_norm [MeasurableSpace X] (μ : Measure X)
    (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (g : G) (f : X → V) :
    (∫ x, ‖wignerInducedMap o boost hBoost ρ g f x‖^2 ∂μ) = ∫ x, ‖f x‖^2 ∂μ := by
  let e : X ≃ᵐ X :=
    ⟨MulAction.toPerm g⁻¹, (hPreserve g⁻¹).measurable, by simpa [MulAction.toPerm] using (hPreserve g).measurable⟩
  have he : MeasurePreserving e μ μ := hPreserve g⁻¹
  have h := he.integral_comp' (fun x => ‖f x‖^2)
  simpa [wignerInducedMap, e, MulAction.toPerm] using h

end Coelestis.QuantumFieldTheory
