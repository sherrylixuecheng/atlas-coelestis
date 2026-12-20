import CoelestisStatements.QuantumFieldTheory.KallenLehmannShellMeasure
import CoelestisStatements.QuantumFieldTheory.KallenLehmannRecovery

/-!
# QF-20 · Recovered shell measure and shell pairing

This restricted assembly combines conditional shell-measure recovery with the
positive-energy shell pairing formula. It does not assert the general
continuum Källén–Lehmann representation.
Human route: the spectral-measure decomposition and shell pairing follow the
Källén--Lehmann construction; see Reed--Simon, vol. II, p. 80,
https://www.astrosen.unam.mx/~aceves/Metodos/ebooks/reed_simon2.pdf#page=80.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

theorem kl_recovered_shell_pairing
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      ∀ (f : (ℝ × (Fin 3 → ℝ)) → ℂ),
        AEStronglyMeasurable f μ →
        Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ := by
  obtain ⟨ρ, hρ, hρ_unique⟩ :=
    kl_recover_shell_measure μ ν W hn hpos hfin hprofile
  letI : SigmaFinite ρ := hσ ρ hρ.1
  refine ⟨ρ, ⟨hρ.1, hρ.2, ?_⟩, ?_⟩
  · intro f hf hi
    rw [hρ.2] at hf hi ⊢
    have hi' : Integrable (f ∘ klEnergyCoordinates) (ρ.prod ν) :=
      hi.comp_measurable (by unfold klEnergyCoordinates; fun_prop)
    change (∫ z, f z ∂Measure.map (fun z : ℝ × (Fin 3 → ℝ) =>
      (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν)) = _
    exact kallen_lehmann_shell_pairing ρ ν f hf hi'
  · intro σ hσ
    apply hρ_unique σ
    exact ⟨hσ.1, hσ.2.1⟩

/-! The recovered mass measure has no negative mass-square weight when the
original spectral measure is supported in the forward cone. -/
theorem kl_recovered_no_spacelike_weight
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (ρ : Measure ℝ) (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hj : μ.map klMassCoordinates = ρ.prod ν)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ρ (Iio 0) = 0 := by
  exact kl_no_spacelike_weight μ ν ρ W hW hn hj hcone

theorem kl_no_negative_mass_closure (ρ : Measure ℝ) (hNo : ρ (Iio 0) = 0) :
    ρ (Iic 0) = ρ ({0} : Set ℝ) := by
  rw [show Iic 0 = Iio 0 ∪ ({0} : Set ℝ) by grind]
  rw [measure_union (by grind) (measurableSet_singleton _), hNo, zero_add]

theorem kl_no_negative_mass_massless_atom_iff
    (ρ : Measure ℝ) (hNo : ρ (Iio 0) = 0) :
    (ρ (Iic 0) = 0 ↔ ρ ({0} : Set ℝ) = 0) := by
  rw [kl_no_negative_mass_closure ρ hNo]

theorem kl_no_negative_mass_strictly_positive_support_iff
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hNo : ρ (Iio 0) = 0) :
    (ρ (Iic 0) = 0 ↔ ρ (Ioi 0) = ρ univ) := by
  have hUnion : Ioi (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
    ext x
    simp
  have hSplit : ρ (Ioi 0) + ρ (Iic 0) = ρ univ := by
    rw [← hUnion, measure_union (by simp) measurableSet_Iic]
  constructor
  · intro hZero
    simpa [hZero] using hSplit
  · intro hPos
    rw [hPos] at hSplit
    have hcancel : ρ (Ioi 0) + ρ (Iic 0) = ρ (Ioi 0) + 0 := by
      simpa using hSplit
    exact WithTop.add_left_cancel (measure_ne_top ρ (Ioi 0)) hcancel

theorem kl_no_negative_mass_positive_plus_atom_split
    (ρ : Measure ℝ) (hNo : ρ (Iio 0) = 0) :
    ρ (Ioi 0) + ρ ({0} : Set ℝ) = ρ univ := by
  have hUnion : Ioi (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
    ext x
    simp
  have hSplit : ρ (Ioi 0) + ρ (Iic 0) = ρ univ := by
    rw [← hUnion, measure_union (by simp) measurableSet_Iic]
  rw [kl_no_negative_mass_closure ρ hNo] at hSplit
  exact hSplit

theorem kl_recovered_shell_parent_assembly
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 := by
  obtain ⟨ρ, hρ, hUnique⟩ := kl_recovered_shell_pairing μ ν W hn hpos hfin hprofile hσ
  have hNo := kl_recovered_no_spacelike_weight μ ν ρ W hW hn hρ.1 hcone
  refine ⟨ρ, ⟨hρ.1, hρ.2.1, hρ.2.2, hNo⟩, ?_⟩
  intro σ hσ'
  apply hUnique σ
  exact ⟨hσ'.1, hσ'.2.1, hσ'.2.2.1⟩

/-! The recovered spectral measure has no negative mass-square weight, so its
nonpositive half-line is exactly the possible massless atom. -/
theorem kl_recovered_shell_massless_atom_closure
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 ∧ ρ (Iic 0) = ρ ({0} : Set ℝ) := by
  obtain ⟨ρ, hρ, hUnique⟩ := kl_recovered_shell_parent_assembly μ ν W hW hn
    hpos hfin hprofile hσ hcone
  have hZero := kl_no_negative_mass_closure ρ hρ.2.2.2
  refine ⟨ρ, ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2, hZero⟩, ?_⟩
  intro σ hσ'
  apply hUnique σ
  exact ⟨hσ'.1, hσ'.2.1, hσ'.2.2.1, hσ'.2.2.2.1⟩

/-! The nonpositive atom and the strictly positive continuum exhaust the
recovered mass measure. This is the measure-theoretic parent split of the
massless/massive spectral sectors. -/
theorem kl_recovered_massless_positive_split
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 ∧
      ρ (Iic 0) = ρ ({0} : Set ℝ) ∧
      ρ (Ioi 0) + ρ (Iic 0) = ρ univ := by
  obtain ⟨ρ, hρ, hUnique⟩ := kl_recovered_shell_massless_atom_closure μ ν W hW hn
    hpos hfin hprofile hσ hcone
  have hSplit : ρ (Ioi 0) + ρ (Iic 0) = ρ univ := by
    have hUnion : Ioi (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
      ext x
      simp [lt_or_ge x 0]
    rw [← hUnion, measure_union (by simp) measurableSet_Iic]
  refine ⟨ρ, ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2, hSplit⟩, ?_⟩
  intro σ hσ'
  apply hUnique σ
  exact ⟨hσ'.1, hσ'.2.1, hσ'.2.2.1,
    ⟨hσ'.2.2.2.1, hσ'.2.2.2.2.1⟩⟩

end Coelestis.QuantumFieldTheory
