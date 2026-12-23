import PhyslibAlpha.ProbabilisticTheory.StarAlgebra.GNS
import Mathlib.LinearAlgebra.Isomorphisms

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports PhyslibAlpha.ProbabilisticTheory.StarAlgebra.GNS. -/
/-!
# Algebraic vacuum reconstruction (QF-75)

A normalized, Hermitian, positive complex linear functional on a unital star algebra
determines a dense invariant domain in its GNS Hilbert space. Left multiplication acts on
that domain because Cauchy–Schwarz makes the null space a left ideal. The class of the unit
is a unit cyclic vector, and its matrix elements recover the functional.

This is the algebraic step of Wightman reconstruction. The construction of the test-function
algebra and its state from distributions, spacetime covariance, locality and the spectrum
condition require additional arguments.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open PhyslibAlpha.ProbabilisticTheory
open UniformSpace

namespace Coelestis.QuantumFieldTheory

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

private noncomputable def vacuumMap (ω : AlgState A) : A →ₗ[ℂ] ω.GNS where
  toFun a := (ω.toPre a : ω.GNS)
  map_add' a b := by rw [map_add, Completion.coe_add]
  map_smul' c a := by simp [Completion.coe_smul]

private theorem vacuumMap_inner (ω : AlgState A) (a b : A) :
    ⟪vacuumMap ω a, vacuumMap ω b⟫_ℂ = ω (star a * b) := by
  change ⟪(ω.toPre a : ω.GNS), (ω.toPre b : ω.GNS)⟫_ℂ = _
  rw [Completion.inner_coe, ω.inner_pre]
  rfl

private theorem vacuumMap_mul_eq_zero (ω : AlgState A) (a b : A)
    (hb : vacuumMap ω b = 0) : vacuumMap ω (a * b) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [vacuumMap_inner, star_mul, mul_assoc, ← mul_assoc (star a), ← vacuumMap_inner, hb,
    inner_zero_left]

/-- A positive algebraic vacuum functional is realized by a cyclic representation on
a dense invariant domain in its GNS Hilbert space, with the involution implemented by
the adjoint identity on that domain. -/
theorem wightman_algebraic_reconstruction (ω : AlgState A) :
    ∃ (D : Submodule ℂ ω.GNS) (π : A →ₐ[ℂ] Module.End ℂ D) (Ω : D),
      ‖(Ω : ω.GNS)‖ = 1 ∧
      DenseRange (fun a => ((π a Ω : D) : ω.GNS)) ∧
      Function.Surjective (fun a => π a Ω) ∧
      (∀ (a : A) (x y : D), ⟪(x : ω.GNS), ((π a y : D) : ω.GNS)⟫_ℂ =
        ⟪((π (star a) x : D) : ω.GNS), (y : ω.GNS)⟫_ℂ) ∧
      ∀ a, ⟪(Ω : ω.GNS), ((π a Ω : D) : ω.GNS)⟫_ℂ = ω a := by
  let j := vacuumMap ω
  let q := j.rangeRestrict
  have hq : Function.Surjective q := fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩
  let L (a : A) : A →ₗ[ℂ] A :=
    { toFun := fun b => a * b
      map_add' := mul_add a
      map_smul' := fun c b => by simp }
  have hker (a : A) : LinearMap.ker q ≤ LinearMap.ker (q.comp (L a)) := by
    intro b hb
    rw [LinearMap.mem_ker] at hb ⊢
    apply Subtype.ext
    exact vacuumMap_mul_eq_zero ω a b (congrArg Subtype.val hb)
  let act (a : A) : Module.End ℂ j.range :=
    q.liftOfSurjective hq ⟨q.comp (L a), hker a⟩
  have hact (a b : A) : act a (q b) = q (a * b) :=
    q.equivOfSurjective_apply hq (hker a)
  let π : A →ₐ[ℂ] Module.End ℂ j.range :=
    { toFun := act
      map_zero' := by
        apply LinearMap.ext
        intro x
        obtain ⟨b, rfl⟩ := hq x
        rw [hact, zero_mul, map_zero, LinearMap.zero_apply]
      map_one' := by
        apply LinearMap.ext
        intro x
        obtain ⟨b, rfl⟩ := hq x
        rw [hact, one_mul, one_apply_eq_self]
      map_add' := fun a b => by
        apply LinearMap.ext
        intro x
        obtain ⟨c, rfl⟩ := hq x
        change act (a + b) (q c) = act a (q c) + act b (q c)
        rw [hact, hact, hact, add_mul, map_add]
      map_mul' := fun a b => by
        apply LinearMap.ext
        intro x
        obtain ⟨c, rfl⟩ := hq x
        change act (a * b) (q c) = act a (act b (q c))
        rw [hact, hact, hact, mul_assoc]
      commutes' := fun c => by
        apply LinearMap.ext
        intro x
        obtain ⟨b, rfl⟩ := hq x
        change act (algebraMap ℂ A c) (q b) = c • q b
        rw [hact, ← Algebra.smul_def, map_smul] }
  have hπ (a b : A) : π a (q b) = q (a * b) := hact a b
  have hΩ (a : A) : π a (q 1) = q a := by rw [hπ, mul_one]
  refine ⟨j.range, π, q 1, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖j 1‖ = 1
    have h : ‖j 1‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (⟪j 1, j 1⟫_ℂ).re = 1
      rw [vacuumMap_inner, star_one, one_mul, ω.map_one, Complex.one_re]
    nlinarith [norm_nonneg (j 1)]
  · rw [show (fun a => ((π a (q 1) : j.range) : ω.GNS)) = j from
        funext fun a => congrArg Subtype.val (hΩ a)]
    intro v
    apply closure_mono _ (Completion.denseRange_coe v)
    rintro _ ⟨a, rfl⟩
    exact ⟨ω.ofPre a, rfl⟩
  · simpa only [hΩ] using hq
  · intro a x y
    obtain ⟨b, rfl⟩ := hq x
    obtain ⟨c, rfl⟩ := hq y
    rw [hπ, hπ]
    change ⟪j b, j (a * c)⟫_ℂ = ⟪j (star a * b), j c⟫_ℂ
    rw [vacuumMap_inner, vacuumMap_inner, star_mul, star_star, mul_assoc]
  · intro a
    rw [hΩ]
    change ⟪j 1, j a⟫_ℂ = ω a
    rw [vacuumMap_inner, star_one, one_mul]

end Coelestis.QuantumFieldTheory
