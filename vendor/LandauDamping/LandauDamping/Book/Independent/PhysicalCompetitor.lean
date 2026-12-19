import LandauDamping.Book.Independent.PhysicalClass

/-!
# The source physical competitor, independently stated

This predicate copies the finite-horizon competitor clauses of `cleanLD.tex` in the independent
Fourier vocabulary.  Its density and field synthesis licences are explicit, so neither integrals
nor infinite sums can satisfy a clause through a totalized junk value.
-/

namespace LandauDamping.IndepMV

open MeasureTheory

variable {d : ℕ}

/-- A finite-horizon classical Vlasov competitor in the source's physical uniqueness class. -/
def IsPhysicalCompetitor (W : (Fin d → ℤ) → ℂ) (T : ℝ) (K L : ℕ) (n0 : ℂ)
    (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (rhoHat : ℝ → (Fin d → ℤ) → ℂ)
    (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ) : Prop :=
  (∀ t v i x, F t (Function.update x i (x i + 2 * Real.pi)) v = F t x v) ∧
  ContDiffOn ℝ 1
    (fun p : ℝ × (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 p.2.2)
    (Set.Ico (0 : ℝ) T ×ˢ
      (Set.univ : Set ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)))) ∧
  (∀ t x v, starRingEnd ℂ (F t x v) = F t x v) ∧
  ContinuousPhysicalHkEllOn K L F (Set.Icc (0 : ℝ) T) ∧
  ContinuousOn (fun p : ℝ × (Fin d → ℝ) =>
      ∫ v : EuclideanSpace ℝ (Fin d), F p.1 p.2 v)
    (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Fin d → ℝ))) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (F t x) volume) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    (∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫ v : EuclideanSpace ℝ (Fin d), F t x v) = n0) ∧
  (∀ t, IsTorusSynthesis (rhoHat t) fun x =>
    ∫ v : EuclideanSpace ℝ (Fin d), F t x v) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, Summable fun k => ‖rhoHat t k‖) ∧
  (∀ t k j, Ehat t k j = Complex.I * ((k j : ℝ) : ℂ) * W k * rhoHat t k) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, Summable fun k => ‖Ehat t k j‖) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x v,
    ∃ Lf : (ℝ × (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
      HasFDerivAt
        (fun q : ℝ × (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
        Lf (t, x, v) ∧
      Lf ((1 : ℝ), (fun i => v i : Fin d → ℝ), 0) +
        ∑ j : Fin d,
          (∑' k : Fin d → ℤ, Ehat t k j * posChar k x) *
            Lf ((0 : ℝ), 0, EuclideanSpace.single j (1 : ℝ)) = 0

/-- The independent competitor supplies continuity of the displayed scalar physical norm. -/
theorem IsPhysicalCompetitor.norm_continuous {W : (Fin d → ℤ) → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ}
    {F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat : ℝ → (Fin d → ℤ) → ℂ} {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (h : IsPhysicalCompetitor W T K L n0 F rhoHat Ehat) :
    ContinuousOn (fun t => physicalHkEllNorm K L (F t)) (Set.Icc (0 : ℝ) T) :=
  h.2.2.2.1.norm_continuous

end LandauDamping.IndepMV
