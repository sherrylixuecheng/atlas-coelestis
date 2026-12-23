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

/-- The single-mode matrix element is conjugated by transposing occupation labels. -/
theorem scalar_number_mode_field_coordinate_star (a : ℂ) (n m : ι →₀ ℕ) (i : ι) :
    scalarNumberModeField a n i m = star (scalarNumberModeField a m i n) := by
  sorry

/-- The norm limit of the finite-mode cutoffs acting on a finite occupation input. -/
noncomputable def scalarSquareSummableField (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) : lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
  ∑' i, scalarFiniteInputModeField a v i

/-- For each number-vector probe, the output coordinate is a continuous
functional of the input Hilbert vector. -/
theorem scalar_square_summable_field_coordinate (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) (n : ι →₀ ℕ) :
    scalarSquareSummableField a v n =
      ⟪∑' i, scalarNumberModeField (a i) n i, scalarOccupationEmbed ι v⟫_ℂ := by
  sorry

/-- The graph closure has at most one output for each Hilbert-space input. -/
theorem scalar_square_summable_field_closable (a : lp (fun _ : ι => ℂ) 2)
    (x y z : lp (fun _ : ι →₀ ℕ => ℂ) 2)
    (hy : (x, y) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v)))
    (hz : (x, z) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v))) :
    y = z := by
  sorry

end Coelestis.QuantumFieldTheory
