import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Data.Fin.VecNotation
import Coelestis.ExcitedStates.NonCrossing

/-!
# OR-03 · Orbital and state correlation in a finite electrocyclic model

A continuous unit eigenvector of one fixed symmetry operator with eigenvalues ±1 has a
constant symmetry sign, for an orbital or a state. Its sign is the continuous expectation
value of the symmetry operator, so a sign change would require a zero by the IVT.

For butadiene to cyclobutene, take as input the four frontier orbital labels under the
preserved twofold rotation or mirror, ordered within each endpoint by energy. The product
orbitals are ordered σ, π, π*, σ*. Correlate orbitals by symmetry and within-sector order
(the no-crossing assumption). The conrotatory diagram preserves closed-shell filling,
whereas in the disrotatory diagram the reactant HOMO cannot correlate to an occupied
product orbital.

At state level, two continuous diabatic configuration energies with reversed order at
the endpoints necessarily meet. A real symmetric two-state model with nonzero coupling
has distinct eigenvalues there. The endpoint labels, paths, and coupling are model inputs.
No molecular Hamiltonian, quantitative barrier, or general pericyclic selection rule is derived.
The orbital correlation follows Woodward and Hoffmann (1968), and the state distinction
follows Longuet-Higgins and Abrahamson (1965). Catalogue id OR-03.
-/

namespace Coelestis.Organic

open Set Coelestis.ExcitedStates
open scoped RealInnerProductSpace

/-- A continuous normalized orbital or state branch cannot switch symmetry sign. -/
theorem correlation_sign_constant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (symmetry : V →L[ℝ] V) (branch : ℝ → V) (sign : ℝ → ℝ)
    (hBranch : ContinuousOn branch (Icc 0 1))
    (hUnit : ∀ t ∈ Icc (0 : ℝ) 1, ‖branch t‖ = 1)
    (hSign : ∀ t ∈ Icc (0 : ℝ) 1, sign t = 1 ∨ sign t = -1)
    (hEigen : ∀ t ∈ Icc (0 : ℝ) 1, symmetry (branch t) = sign t • branch t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    sign t = sign 0 := by
  let expectation := fun q => @inner ℝ V _ (symmetry (branch q)) (branch q)
  have hExpect (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : expectation q = sign q := by
    dsimp [expectation]
    rw [hEigen q hq, real_inner_smul_left, real_inner_self_eq_norm_sq, hUnit q hq]
    ring
  have hCont : ContinuousOn expectation (Icc 0 1) :=
    (symmetry.continuous.comp_continuousOn hBranch).inner hBranch
  have hz (q : ℝ) (hq : q ∈ Icc (0 : ℝ) t) : expectation q ≠ 0 := by
    have hq' := Icc_subset_Icc_right ht.2 hq
    rw [hExpect q hq']
    rcases hSign q hq' with hp | hn
    · rw [hp]
      norm_num
    · rw [hn]
      norm_num
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hRestrict := hCont.mono (Icc_subset_Icc_right ht.2)
  rw [← hExpect t ht, ← hExpect 0 h0]
  have hs0 := hSign 0 h0
  have hst := hSign t ht
  rw [← hExpect 0 h0] at hs0
  rw [← hExpect t ht] at hst
  rcases hs0 with hs0 | hs0 <;> rcases hst with hst | hst
  · rw [hs0, hst]
  · obtain ⟨q, hq, heq⟩ := intermediate_value_Icc' ht.1 hRestrict
      (show (0 : ℝ) ∈ Icc (expectation t) (expectation 0) by rw [hst, hs0]; norm_num)
    exact (hz q hq heq).elim
  · obtain ⟨q, hq, heq⟩ := intermediate_value_Icc ht.1 hRestrict
      (show (0 : ℝ) ∈ Icc (expectation 0) (expectation t) by rw [hs0, hst]; norm_num)
    exact (hz q hq heq).elim
  · rw [hs0, hst]

/-- Symmetric (`true`) or antisymmetric (`false`) butadiene orbital labels, in energy order. -/
def butadieneCorrelationSign (conrotatory : Bool) : Fin 4 → Bool :=
  if conrotatory then ![false, true, false, true] else ![true, false, true, false]

/-- Cyclobutene labels in energy order σ, π, π*, σ*; true means symmetric. -/
def cyclobuteneCorrelationSign (conrotatory : Bool) : Fin 4 → Bool :=
  if conrotatory then ![true, false, true, false] else ![true, true, false, false]

/-- The branch map preserves labels and order among orbitals of a common label. -/
def IsElectrocyclicCorrelation (conrotatory : Bool) (link : Equiv.Perm (Fin 4)) : Prop :=
  (∀ i, butadieneCorrelationSign conrotatory i =
    cyclobuteneCorrelationSign conrotatory (link i)) ∧
  (∀ i j, i < j → butadieneCorrelationSign conrotatory i =
    butadieneCorrelationSign conrotatory j → link i < link j)

/-- There is an ordered correlation preserving both occupied orbitals exactly in the
conrotatory case. Four independent electrons doubly occupy the two lowest orbitals. -/
theorem butadiene_closed_shell_correlation (conrotatory : Bool) :
    (∃ link, IsElectrocyclicCorrelation conrotatory link ∧
      ∀ i : Fin 4, i < 2 → link i < 2) ↔ conrotatory = true := by
  cases conrotatory
  · constructor
    · rintro ⟨link, hLink, hOccupied⟩
      have hParity := hLink.1 1
      exact False.elim ((show ∀ j : Fin 4, j < 2 →
          butadieneCorrelationSign false 1 ≠ cyclobuteneCorrelationSign false j by decide)
        (link 1) (hOccupied 1 (by decide)) hParity)
    · intro h
      contradiction
  · constructor
    · exact fun _ => rfl
    · intro _
      refine ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, ?_, ?_⟩
      · unfold IsElectrocyclicCorrelation
        decide
      · decide

/-- The disrotatory orbital diagram connects the reactant HOMO to the product LUMO. -/
theorem butadiene_disrotatory_correlation :
    IsElectrocyclicCorrelation false (Equiv.swap (1 : Fin 4) 2) := by
  unfold IsElectrocyclicCorrelation
  decide

/-- Reversed diabatic state ordering forces a crossing. Nonzero state coupling removes it. -/
theorem electrocyclic_state_avoided_crossing
    (a d : ℝ → ℝ) (coupling : ℝ)
    (ha : ContinuousOn a (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1))
    (hReactant : a 0 < d 0) (hProduct : d 1 < a 1) (hCoupling : coupling ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, a t = d t ∧
      realLower (a t) coupling (d t) < realUpper (a t) coupling (d t) := by
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (ha.sub hd) (show (0 : ℝ) ∈ Icc (a 0 - d 0) (a 1 - d 1) from
      ⟨by linarith, by linarith⟩)
  change a t - d t = 0 at heq
  have hInterior : t ∈ Ioo (0 : ℝ) 1 := ⟨
    lt_of_le_of_ne ht.1 (by intro h; rw [← h] at heq; linarith),
    lt_of_le_of_ne ht.2 (by intro h; rw [h] at heq; linarith)⟩
  refine ⟨t, hInterior, sub_eq_zero.mp heq, ?_⟩
  have hGap := realTwoLevel_gap (a t) coupling (d t)
  have hPositive : 0 < Real.sqrt ((a t - d t) ^ 2 + 4 * coupling ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  linarith

end Coelestis.Organic
