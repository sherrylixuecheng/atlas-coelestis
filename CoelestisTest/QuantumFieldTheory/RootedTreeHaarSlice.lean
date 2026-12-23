import Coelestis.QuantumFieldTheory.RootedTreeHaarSlice

/-! # QF-27 · A two-vertex tree with one extra link -/

open MeasureTheory
open scoped ENNReal
namespace Coelestis.QuantumFieldTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

example (U : Fin 1 → G) (X : Unit → G) :
    finiteTreeTransport (fun _ => 0) (fun _ => Nat.zero_le _) (fun _ => (1 : Fin 2))
      (fun _ => 0) U X () = (U 0)⁻¹ * X () := by
  simp [finiteTreeTransport, finiteTreeGauge, basedTreeGauge]
  rfl

example (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    let μT : Measure (Fin 1 → G) := Measure.pi fun _ => ν
    let μX : Measure (Unit → G) := Measure.pi fun _ => ν
    (∫ _ : (Fin 1 → G) × (Unit → G), (2 : ℝ) ∂(μT.prod μX)) =
      ∫ _ : Unit → G, (2 : ℝ) ∂μX :=
  finite_tree_haar_slice ν (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun _ : Unit => (1 : Fin 2)) (fun _ => 0) (fun _ => 2) measurable_const
    (fun _ _ _ _ => rfl)

/-- Normalized counting measure on the cyclic group of order two meets
the probability and invariance hypotheses. -/
example :
    let G₂ := Multiplicative (ZMod 2)
    let μ : Measure G₂ := (2 : ℝ≥0∞)⁻¹ • Measure.count
    IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant := by
  dsimp only
  refine ⟨⟨?_⟩, inferInstance, inferInstance⟩
  have hCount : Measure.count (Set.univ : Set (Multiplicative (ZMod 2))) = 2 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simp [show Fintype.card (Multiplicative (ZMod 2)) = 2 from ZMod.card 2]
  rw [smul_apply, hCount, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- A non-constant gauge-invariant observable: any measurable class of the loop
holonomy `U₀⁻¹ X` is integrated on the identity-tree slice, where it becomes `φ (X ())`. -/
example (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (φ : G → ℝ) (hφ : Measurable φ) :
    let μT : Measure (Fin 1 → G) := Measure.pi fun _ => ν
    let μX : Measure (Unit → G) := Measure.pi fun _ => ν
    (∫ p, φ ((p.1 0)⁻¹ * p.2 ()) ∂(μT.prod μX)) = ∫ X, φ (X ()) ∂μX := by
  have h := finite_tree_haar_slice ν (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun _ : Unit => (1 : Fin 2)) (fun _ => 0) (fun p => φ ((p.1 0)⁻¹ * p.2 ()))
    (hφ.comp (((measurable_pi_apply 0).comp measurable_fst).inv.mul
      ((measurable_pi_apply ()).comp measurable_snd)))
    (fun U X g hg => by
      simp only [Fin.val_zero, zero_add, Fin.val_one, hg, inv_one, mul_one]
      congr 1
      group)
  simpa using h

end Coelestis.QuantumFieldTheory
