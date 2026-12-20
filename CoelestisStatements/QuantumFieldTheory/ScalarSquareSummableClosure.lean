import CoelestisStatements.QuantumFieldTheory.ScalarOccupationHilbert
import CoelestisStatements.QuantumFieldTheory.ScalarSquareSummableSmearing

/-!
# QF-01 · Closability of the square-summably smeared occupation field

Creation and annihilation are adjoints on occupation vectors, with
conjugated smearing coefficients. In Hilbert norm the cutoff sums
preserve the corresponding identities against every occupation-vector
test. The closed intersection of these coordinate identities contains
the graph of the field on finite occupation inputs and is single valued.
This gives closability on the dense core. Essential self-adjointness and
identification of the mode pairing with the continuum causal kernel are
outside the statement.
-/

set_option autoImplicit false
open BosonicLean.Fock
open scoped Classical ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {ι : Type*}

private theorem scalar_creation_coordinate_eq_star_lowering (a : ℂ)
    (n m : ι →₀ ℕ) (i : ι) :
    ((lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n + Finsupp.single i 1)
      (a * sqrtC (n i + 1))) m : ℂ) =
      star ((if 0 < m i then lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (m - Finsupp.single i 1) (star a * sqrtC (m i))
        else (0 : lp (fun _ : ι →₀ ℕ => ℂ) 2)) n) := by
  classical
  by_cases hm : m = n + Finsupp.single i 1
  · subst m
    have hval : (n + Finsupp.single i 1 : ι →₀ ℕ) i = n i + 1 := by simp
    have hp : 0 < (n + Finsupp.single i 1 : ι →₀ ℕ) i := by rw [hval]; omega
    rw [lp.single_apply_self, if_pos hp, FormalFock.add_single_sub_single,
      lp.single_apply_self, hval]
    have hs : star (sqrtC (n i + 1)) = sqrtC (n i + 1) :=
      Complex.conj_ofReal _
    rw [star_mul', star_star, hs]
  · rw [lp.single_apply_ne _ _ _ hm]
    by_cases hp : 0 < m i
    · have hn : n ≠ m - Finsupp.single i 1 := by
        intro h
        apply hm
        rw [h, FormalFock.sub_single_add_single hp]
      rw [if_pos hp, lp.single_apply_ne _ _ _ hn, star_zero]
    · rw [if_neg hp]
      simp

/-- The single-mode matrix element is conjugated by transposing occupation labels. -/
theorem scalar_number_mode_field_coordinate_star (a : ℂ) (n m : ι →₀ ℕ) (i : ι) :
    scalarNumberModeField a n i m = star (scalarNumberModeField a m i n) := by
  classical
  let C (v w : ι →₀ ℕ) : ℂ :=
    (lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (v + Finsupp.single i 1) (a * sqrtC (v i + 1))) w
  let A (v w : ι →₀ ℕ) : ℂ :=
    (if 0 < v i then lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (v - Finsupp.single i 1) (star a * sqrtC (v i))
      else (0 : lp (fun _ : ι →₀ ℕ => ℂ) 2)) w
  change C n m + A n m = star (C m n + A m n)
  have h₁ : C n m = star (A m n) := scalar_creation_coordinate_eq_star_lowering a n m i
  have h₂ : star (C m n) = A n m := by
    have h : C m n = star (A n m) := scalar_creation_coordinate_eq_star_lowering a m n i
    rw [h, star_star]
  rw [star_add, h₁, h₂, add_comm]

/-- The norm limit of the finite-mode cutoffs acting on a finite occupation input. -/
noncomputable def scalarSquareSummableField (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) : lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
  ∑' i, scalarFiniteInputModeField a v i

private theorem scalar_finite_input_mode_probe (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) (n : ι →₀ ℕ) (i : ι) :
    scalarFiniteInputModeField a v i n =
      ⟪scalarNumberModeField (a i) n i, scalarOccupationEmbed ι v⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := v.support)]
  · unfold scalarFiniteInputModeField
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RCLike.inner_apply, scalar_occupation_embed_coordinate]
    apply Finset.sum_congr rfl
    intro m _
    rw [scalar_number_mode_field_coordinate_star (a i) m n i, starRingEnd_apply]
  · intro m hm
    rw [scalar_occupation_embed_coordinate, Finsupp.notMem_support_iff.mp hm, inner_zero_right]

/-- For each number-vector probe, the output coordinate is a continuous
functional of the input Hilbert vector. -/
theorem scalar_square_summable_field_coordinate (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) (n : ι →₀ ℕ) :
    scalarSquareSummableField a v n =
      ⟪∑' i, scalarNumberModeField (a i) n i, scalarOccupationEmbed ι v⟫_ℂ := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let E := lp.evalCLM (𝕜 := ℂ) (E := fun _ : ι →₀ ℕ => ℂ) (p := 2) n
  have hLeft := E.hasSum (scalar_square_summable_smearing a v)
  have hRight := (innerSLFlip ℂ (scalarOccupationEmbed ι v)).hasSum
    (scalar_number_mode_field_summable a n).hasSum
  apply hLeft.unique
  change HasSum (fun i => scalarFiniteInputModeField a v i n)
    ⟪∑' i, scalarNumberModeField (a i) n i, scalarOccupationEmbed ι v⟫_ℂ
  simpa only [scalar_finite_input_mode_probe, innerSLFlip_apply_apply] using hRight

/-- The graph closure has at most one output for each Hilbert-space input. -/
theorem scalar_square_summable_field_closable (a : lp (fun _ : ι => ℂ) 2)
    (x y z : lp (fun _ : ι →₀ ℕ => ℂ) 2)
    (hy : (x, y) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v)))
    (hz : (x, z) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v))) :
    y = z := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let H := lp (fun _ : ι →₀ ℕ => ℂ) 2
  let E (n : ι →₀ ℕ) : H →L[ℂ] ℂ :=
    lp.evalCLM (𝕜 := ℂ) (E := fun _ : ι →₀ ℕ => ℂ) (p := 2) n
  let P (n : ι →₀ ℕ) : H := ∑' i, scalarNumberModeField (a i) n i
  let G (n : ι →₀ ℕ) := {p : H × H | E n p.2 = ⟪P n, p.1⟫_ℂ}
  have hClosed (n : ι →₀ ℕ) : IsClosed (G n) :=
    isClosed_eq ((E n).continuous.comp continuous_snd)
      ((innerSL ℂ (P n)).continuous.comp continuous_fst)
  have hSup : closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v)) ⊆ ⋂ n, G n := by
    apply closure_minimal _ (isClosed_iInter hClosed)
    rintro _ ⟨v, rfl⟩
    exact Set.mem_iInter.mpr fun n => scalar_square_summable_field_coordinate a v n
  apply Subtype.ext
  funext n
  have hyN : y n = ⟪P n, x⟫_ℂ := Set.mem_iInter.mp (hSup hy) n
  have hzN : z n = ⟪P n, x⟫_ℂ := Set.mem_iInter.mp (hSup hz) n
  exact hyN.trans hzN.symm

end Coelestis.QuantumFieldTheory
