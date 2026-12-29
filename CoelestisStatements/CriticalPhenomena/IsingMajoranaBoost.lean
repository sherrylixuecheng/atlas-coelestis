import FermionicLean.Fock.Gate

/-!
# CP-05 · Majorana action of a layer of Ising bonds

For a finite row, pair each first Majorana with a distinct second Majorana
by a permutation. Each pair has its own real coupling, so the antiperiodic
seam can use the negative coupling. The ordered product intertwines both
Majoranas of each pair with the corresponding hyperbolic rotation. The
proof uses the Clifford relations for one pair and commutation with all
other pairs. This is an operator identity on the entire Fock space. It
does not identify the physical transfer matrix or count its eigenvalues.
See Kastening, arXiv:cond-mat/0111380v2, equations (25)–(35).
-/

set_option autoImplicit false
open Fermionic Matrix
namespace Coelestis.CriticalPhenomena

/-- A real Ising coupling multiplying the involution −i cₐ cᵦ. -/
noncomputable def isingMajoranaBoost {n : ℕ} (a b : MajoranaIndex n) (K : ℝ) :
    Matrix (FockIndex n) (FockIndex n) ℂ :=
  (Real.cosh K : ℂ) • 1 + (-Complex.I * (Real.sinh K : ℂ)) • pairGen a b

/-- A layer of disjoint pairs, with the first labels ordered by site. -/
noncomputable def isingMajoranaLayer {n : ℕ} (e : Equiv.Perm (Fin n)) (K : Fin n → ℝ) :
    Matrix (FockIndex n) (FockIndex n) ℂ :=
  ((List.finRange n).map fun j => isingMajoranaBoost (Sum.inl j) (Sum.inr (e j)) (K j)).prod

theorem ising_majorana_boost_action {n : ℕ} (a b : MajoranaIndex n) (hab : a ≠ b) (K : ℝ) :
    let V := isingMajoranaBoost a b K
    V * majorana a =
      ((Real.cosh (2 * K) : ℂ) • majorana a +
        (Complex.I * (Real.sinh (2 * K) : ℂ)) • majorana b) * V ∧
    V * majorana b =
      ((-Complex.I * (Real.sinh (2 * K) : ℂ)) • majorana a +
        (Real.cosh (2 * K) : ℂ) • majorana b) * V := by
  sorry

theorem ising_majorana_layer_action {n : ℕ} (e : Equiv.Perm (Fin n)) (K : Fin n → ℝ)
    (j : Fin n) :
    let V := isingMajoranaLayer e K
    let a := Sum.inl j
    let b := Sum.inr (e j)
    V * majorana a =
      ((Real.cosh (2 * K j) : ℂ) • majorana a +
        (Complex.I * (Real.sinh (2 * K j) : ℂ)) • majorana b) * V ∧
    V * majorana b =
      ((-Complex.I * (Real.sinh (2 * K j) : ℂ)) • majorana a +
        (Real.cosh (2 * K j) : ℂ) • majorana b) * V := by
  sorry

end Coelestis.CriticalPhenomena
