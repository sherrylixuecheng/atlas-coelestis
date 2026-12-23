import BosonicLean.Fock.Ladder
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# QF-01 · Square-summable mode cutoffs on finite occupation inputs

On an occupation vector the creation outputs for distinct modes are
orthogonal. The square-root weight differs from one at only finitely
many occupied modes, and the annihilation sum is finite. The field
cutoffs therefore converge in Hilbert norm on every finite occupation
superposition for an arbitrary square-summable mode vector. The
continuum spacetime pairing and the closure of this limit operator
are separate questions.
-/

set_option autoImplicit false
open BosonicLean.Fock Filter
open scoped Classical ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {ι : Type*}

/-- Contribution of a mode to the field acting on one number vector. -/
noncomputable def scalarNumberModeField (a : ℂ) (n : ι →₀ ℕ) (i : ι) :
    lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
  lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n + Finsupp.single i 1) (a * sqrtC (n i + 1)) +
    if 0 < n i then lp.single (E := fun _ : ι →₀ ℕ => ℂ) 2 (n - Finsupp.single i 1) (star a * sqrtC (n i)) else 0

/-- One-mode field applied to a finite combination of number vectors. -/
noncomputable def scalarFiniteInputModeField (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) (i : ι) : lp (fun _ : ι →₀ ℕ => ℂ) 2 :=
  ∑ n ∈ v.support, v n • scalarNumberModeField (a i) n i

theorem scalar_number_mode_field_summable (a : lp (fun _ : ι => ℂ) 2)
    (n : ι →₀ ℕ) : Summable (fun i => scalarNumberModeField (a i) n i) := by
  sorry

/-- The finite-mode cutoff net has a Hilbert norm limit on each finite
occupation superposition, regardless of the cardinality of the mode set. -/
theorem scalar_square_summable_smearing (a : lp (fun _ : ι => ℂ) 2)
    (v : (ι →₀ ℕ) →₀ ℂ) :
    HasSum (scalarFiniteInputModeField a v) (∑' i, scalarFiniteInputModeField a v i) := by
  sorry

end Coelestis.QuantumFieldTheory
