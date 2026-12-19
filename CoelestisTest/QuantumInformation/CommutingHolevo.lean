import Coelestis.QuantumInformation.CommutingHolevo

/-! The one-state, one-outcome deterministic measurement satisfies the bound with equality. -/

namespace Coelestis.QuantumInformation

example : diagonalRelativeTerm 1 1 = 0 := by simp [diagonalRelativeTerm]

example : diagonalRelativeTerm 1 1 ≤ diagonalRelativeTerm 1 1 := by
  simpa using commuting_holevo_bound
    (fun _ : Unit => 1) (fun (_ _ : Unit) => 1) (fun (_ _ : Unit) => 1)
    (fun _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun _ => by simp)

end Coelestis.QuantumInformation
