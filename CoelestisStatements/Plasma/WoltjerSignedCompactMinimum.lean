import CoelestisStatements.Plasma.WoltjerHilbertRigidity

/-!
# Signed Woltjer minima and compactness of minimizing sequences (PL-12)

For a compact symmetric inverse-curl operator on a real Hilbert space,
a feasible nonzero helicity selects the upper Rayleigh edge of either
the operator or its negative. This edge is derived from the feasible
field and the boundedness of the operator. The sharp energy is attained
and its equality fields have the corresponding signed eigenvalue.
Every sequence at that helicity whose squared norms approach the sharp
energy has a strongly convergent subsequence with an attaining limit.
For use on a bounded domain, the Hilbert space, the compressed
Biot–Savart inverse, and its relation to physical helicity and curl must
be established with the appropriate boundary and flux conditions.

References: L. Woltjer, PNAS 44, 489–491 (1958), doi:10.1073/pnas.44.6.489;
J. Cantarella et al., J. Math. Phys. 41, 5615–5641 (2000), doi:10.1063/1.533429.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Coelestis.Plasma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Rayleigh supremum on the unit sphere, with sign selected by helicity. -/
noncomputable def woltjerSignedRayleighEdge (K : H →L[ℝ] H) (h : ℝ) : ℝ :=
  let s : ℝ := if h < 0 then -1 else 1
  sSup (range fun x : {x : H // ‖x‖ = 1} => ⟪(s • K) (x : H), (x : H)⟫)

/-- A feasible nonzero signed helicity has a sharp attained energy. Every
field at that helicity attains the bound exactly in the signed edge eigenspace. -/
theorem woltjer_compact_signed_helicity_minimum (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (h : ℝ) (hh : h ≠ 0)
    (hFeasible : ∃ x, ⟪K x, x⟫ = h) :
    let L := woltjerSignedRayleighEdge K h
    let s : ℝ := if h < 0 then -1 else 1
    0 < L ∧
      (∃ x, ⟪K x, x⟫ = h ∧ ‖x‖ ^ 2 = |h| / L) ∧
      (∀ x, ⟪K x, x⟫ = h → |h| / L ≤ ‖x‖ ^ 2 ∧
        (‖x‖ ^ 2 = |h| / L ↔ K x = (s * L) • x)) := by
  sorry

/-- Fixed-helicity minimizing sequences have a strongly convergent
subsequence whose limit is an attaining field. -/
theorem woltjer_compact_signed_helicity_minimizing_subseq
    (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (h : ℝ) (hh : h ≠ 0)
    (u : ℕ → H) (hHel : ∀ n, ⟪K (u n), u n⟫ = h)
    (hEnergy : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (|h| / woltjerSignedRayleighEdge K h))) :
    ∃ x : H, ⟪K x, x⟫ = h ∧ ‖x‖ ^ 2 = |h| / woltjerSignedRayleighEdge K h ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 x) := by
  sorry

end Coelestis.Plasma
