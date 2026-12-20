import CoelestisStatements.QuantumFieldTheory.ScalarOccupationHilbert
import BosonicLean.Fock.Ladder

/-!
# QF-01 · Closable finite-smearing fields on multimode Fock space

An arbitrary mode index set is allowed. A finitely supported one-particle
smearing couples each occupation coefficient to finitely many neighbors.
The field preserves the finite occupation core, and its graph sits in a
closed maximal coordinate graph. This supplies a common dense core and
closability for every finite smearing. Infinite smearing and identification
with the continuum Klein–Gordon pairing require further analysis.
-/

set_option autoImplicit false
open BosonicLean.Fock
open scoped ENNReal BigOperators ComplexConjugate

namespace Coelestis.QuantumFieldTheory

variable {ι : Type*}

/-- The coefficient of the real field associated with a finite mode smearing. -/
noncomputable def scalarMultimodeCoordinate (a : ι →₀ ℂ) (x : (ι →₀ ℕ) → ℂ)
    (n : ι →₀ ℕ) : ℂ :=
  ∑ i ∈ a.support, (star (a i) * sqrtC (n i + 1) * x (n + Finsupp.single i 1) +
    if 0 < n i then a i * sqrtC (n i) * x (n - Finsupp.single i 1) else 0)

/-- The output of the field on a finite occupation input is finitely supported. -/
noncomputable def scalarMultimodeCore (a : ι →₀ ℂ) (v : (ι →₀ ℕ) →₀ ℂ) :
    (ι →₀ ℕ) →₀ ℂ := by
  classical
  let reach := a.support.biUnion fun i =>
    (v.support.image fun n => n + Finsupp.single i 1) ∪
    (v.support.image fun n => n - Finsupp.single i 1)
  refine Finsupp.onFinset reach (scalarMultimodeCoordinate a v) ?_
  intro n hn
  by_contra hNot
  apply hn
  apply Finset.sum_eq_zero
  intro i hi
  have hMinus : v (n + Finsupp.single i 1) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hm
    apply hNot
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_right _ ?_⟩
    exact Finset.mem_image.mpr ⟨_, hm, FormalFock.add_single_sub_single n i⟩
  by_cases hp : 0 < n i
  · have hPlus : v (n - Finsupp.single i 1) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hm
      apply hNot
      refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _ ?_⟩
      exact Finset.mem_image.mpr ⟨_, hm, FormalFock.sub_single_add_single hp⟩
    simp [hp, hMinus, hPlus]
  · simp [hp, hMinus]

theorem scalar_multimode_core_coordinate (a : ι →₀ ℂ) (v : (ι →₀ ℕ) →₀ ℂ)
    (n : ι →₀ ℕ) :
    scalarOccupationEmbed ι (scalarMultimodeCore a v) n = scalarMultimodeCoordinate a v n := by
  rw [scalar_occupation_embed_coordinate]
  rfl

/-- The closed maximal coordinate graph contains the closure of the finite occupation graph. -/
theorem scalar_multimode_field_closable (a : ι →₀ ℂ)
    (x y z : lp (fun _ : ι →₀ ℕ => ℂ) 2)
    (hy : (x, y) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarOccupationEmbed ι (scalarMultimodeCore a v))))
    (hz : (x, z) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarOccupationEmbed ι (scalarMultimodeCore a v)))) :
    y = z := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let H := lp (fun _ : ι →₀ ℕ => ℂ) 2
  let E (n : ι →₀ ℕ) : H →L[ℂ] ℂ :=
    lp.evalCLM (𝕜 := ℂ) (E := fun _ : ι →₀ ℕ => ℂ) (p := 2) n
  let G (n : ι →₀ ℕ) := {p : H × H | E n p.2 = scalarMultimodeCoordinate a p.1 n}
  have hClosed (n : ι →₀ ℕ) : IsClosed (G n) := by
    apply isClosed_eq ((E n).continuous.comp continuous_snd)
    unfold scalarMultimodeCoordinate
    apply continuous_finsetSum
    intro i _
    apply Continuous.add (((E (n + Finsupp.single i 1)).continuous.comp continuous_fst).const_mul _)
    by_cases h : 0 < n i
    · simp only [h, ite_true]
      exact (((E (n - Finsupp.single i 1)).continuous.comp continuous_fst).const_mul
        (a i * sqrtC (n i)))
    · simpa only [h, ite_false] using (continuous_const : Continuous fun _ : H × H => (0 : ℂ))
  have hSub : closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarOccupationEmbed ι (scalarMultimodeCore a v))) ⊆
      ⋂ n, G n := by
    apply closure_minimal _ (isClosed_iInter hClosed)
    rintro _ ⟨v, rfl⟩
    apply Set.mem_iInter.mpr
    intro n
    change scalarOccupationEmbed ι (scalarMultimodeCore a v) n =
      scalarMultimodeCoordinate a (scalarOccupationEmbed ι v) n
    rw [scalar_multimode_core_coordinate]
    congr 1
    funext k
    exact (scalar_occupation_embed_coordinate v k).symm
  apply Subtype.ext
  funext n
  have hyN : y n = scalarMultimodeCoordinate a x n := Set.mem_iInter.mp (hSub hy) n
  have hzN : z n = scalarMultimodeCoordinate a x n := Set.mem_iInter.mp (hSub hz) n
  exact hyN.trans hzN.symm

end Coelestis.QuantumFieldTheory
