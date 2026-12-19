import Coelestis.QuantumFieldTheory.RootedTreeGauge

/-! QF-27 · Nonabelian transport along two tree links. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def p (n : ℕ) : ℕ := n
private def hp (n : ℕ) : p n ≤ n := le_rfl

private def links (n : ℕ) : Equiv.Perm (Fin 3) :=
  if n = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

example : basedTreeGauge p hp links 2 =
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ * (Equiv.swap 1 2)⁻¹ := by
  simp [basedTreeGauge, p, links]

example : treeGaugeLink p (basedTreeGauge p hp links) links 1 = 1 :=
  (basedTreeGauge_fixes p hp links).2 1

end Coelestis.QuantumFieldTheory
