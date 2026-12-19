import Mathlib

/-!
# Abstract bootstrap closure (MR1, `prop:P01-closure-target`)

This module formalizes the *abstract* bootstrap closure lemma **MR1** of the
`bootstrap_norms_and_parameters` packet (P01). It is the primary representation-independent
export of the packet.

The statement is deliberately stripped of all concrete Landau-damping structure: it speaks
about two arbitrary real-valued functions `Rho Ener : ℝ → ℝ` on the half-line `[0, ∞)`,
together with abstract constants `K ε₀ : ℝ` (`1 ≤ K`, `0 < ε₀`). The hypotheses are:

* **H0** continuity of `Rho`, `Ener` on `Set.Ici 0`;
* **H1** initial data `Rho 0 = 0` and `Ener 0 ≤ ε₀`;
* **H2/H3** the *improvement* (continuity-induction) step: whenever the weak bound
  `Rho T ≤ 4 K ε₀ ∧ Ener T ≤ 4 K ε₀` holds at a time `T ≥ 0`, the strict-improved bounds
  `Ener T ≤ 2 K ε₀` and `Rho T ≤ 2 K ε₀` hold.

The conclusion is the per-`T` closed bound `Rho T ≤ 2 K ε₀ ∧ Ener T ≤ 2 K ε₀` for every
`T ≥ 0`.

The proof is the standard *continuity / clopen* bootstrap on the (pre)connected set
`Set.Ici (0 : ℝ)`. The exact constants `2 K ε₀` (per quantity) and `4 K ε₀` (the safe
bound) and the strict gap `2 K ε₀ < 4 K ε₀` — which is what drives openness — are
preserved verbatim.

## Theorem-drift firewall

This module is intentionally **standalone**: it imports neither `Parameters` nor any of the
concrete D2–D4 definitions. MR1's independence from the concrete representation
(MR2–MR4 / D2–D4) is the central design point, so it must not be entangled with them.

Main declaration:

* `Continuation.bootstrap_closure` — the abstract per-`T` bootstrap closure (MR1).
-/

namespace Continuation

open Set

/-- **MR1 — abstract bootstrap closure (`prop:P01-closure-target`, per-`T` half).**

For two real functions `Rho Ener : ℝ → ℝ` continuous on `[0, ∞)`, with initial data
`Rho 0 = 0`, `Ener 0 ≤ ε₀`, and the improvement step turning the weak bound `≤ 4 K ε₀`
into the strict-improved bound `≤ 2 K ε₀`, the strict-improved bound holds for *all*
times `T ≥ 0`.

The argument is a continuity/clopen bootstrap on the preconnected set `Set.Ici 0`: the
"safe" set `{T ≥ 0 | Rho T ≤ 4 K ε₀ ∧ Ener T ≤ 4 K ε₀}` is closed (it is the preimage of a
product of closed half-lines `Iic`) and — thanks to the strict gap `2 K ε₀ < 4 K ε₀`
produced by H2/H3 — also open (it equals the preimage of the open half-lines `Iio`). Being
clopen and nonempty (it contains `0`) in the preconnected half-line, it is everything, and
H2/H3 then upgrade the weak bound to the strict one at every `T ≥ 0`. -/
theorem bootstrap_closure
    {Rho Ener : ℝ → ℝ} {K ε₀ : ℝ} (hK : 1 ≤ K) (hε₀ : 0 < ε₀)
    (hRcont : ContinuousOn Rho (Set.Ici 0)) (hEcont : ContinuousOn Ener (Set.Ici 0))
    (hRho0 : Rho 0 = 0) (hEner0 : Ener 0 ≤ ε₀)
    (hH2 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * K * ε₀ ∧ Ener T ≤ 4 * K * ε₀) → Ener T ≤ 2 * K * ε₀)
    (hH3 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * K * ε₀ ∧ Ener T ≤ 4 * K * ε₀) → Rho T ≤ 2 * K * ε₀) :
    ∀ T, 0 ≤ T → Rho T ≤ 2 * K * ε₀ ∧ Ener T ≤ 2 * K * ε₀ := by
  -- Basic positivity and the strict gap that drives openness.
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  have hKε : 0 < K * ε₀ := mul_pos hKpos hε₀
  have hstrict : 2 * K * ε₀ < 4 * K * ε₀ := by nlinarith [hKε]
  -- Continuity as a genuine `Continuous` on the subtype `↥(Ici 0)`.
  have hRr : Continuous ((Set.Ici (0 : ℝ)).restrict Rho) := hRcont.restrict
  have hEr : Continuous ((Set.Ici (0 : ℝ)).restrict Ener) := hEcont.restrict
  -- The half-line carries a preconnected subtype topology.
  haveI : PreconnectedSpace (Set.Ici (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  -- The "safe" set in the subtype: the weak bound `≤ 4 K ε₀` for both quantities.
  set C : Set ↥(Set.Ici (0 : ℝ)) :=
    ((Set.Ici (0 : ℝ)).restrict Rho ⁻¹' Set.Iic (4 * K * ε₀)) ∩
      ((Set.Ici (0 : ℝ)).restrict Ener ⁻¹' Set.Iic (4 * K * ε₀)) with hCdef
  -- `C` is closed: a finite intersection of preimages of closed half-lines.
  have hClosed : IsClosed C :=
    (isClosed_Iic.preimage hRr).inter (isClosed_Iic.preimage hEr)
  -- `C` is open: the improvement step (H2/H3) plus the strict gap show that on `Ici 0`
  -- the weak bound `≤ 4 K ε₀` coincides with the *strict* bound `< 4 K ε₀`.
  have hOpen : IsOpen C := by
    have hCo : C =
        ((Set.Ici (0 : ℝ)).restrict Rho ⁻¹' Set.Iio (4 * K * ε₀)) ∩
          ((Set.Ici (0 : ℝ)).restrict Ener ⁻¹' Set.Iio (4 * K * ε₀)) := by
      apply Set.ext
      intro p
      simp only [hCdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Iio,
        Set.restrict_apply]
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2
      constructor
      · rintro ⟨hr, he⟩
        exact ⟨lt_of_le_of_lt (hH3 _ hp0 ⟨hr, he⟩) hstrict,
               lt_of_le_of_lt (hH2 _ hp0 ⟨hr, he⟩) hstrict⟩
      · rintro ⟨hr, he⟩
        exact ⟨le_of_lt hr, le_of_lt he⟩
    rw [hCo]
    exact (isOpen_Iio.preimage hRr).inter (isOpen_Iio.preimage hEr)
  -- `C` is nonempty: it contains the initial time `0`.
  have hCne : C.Nonempty := by
    refine ⟨⟨0, Set.self_mem_Ici⟩, ?_⟩
    rw [hCdef]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.restrict_apply]
    refine ⟨?_, ?_⟩
    · change Rho 0 ≤ _
      rw [hRho0]
      nlinarith [hKε]
    · change Ener 0 ≤ _
      nlinarith [hEner0, hKε]
  -- Clopen + nonempty in a preconnected space ⇒ everything.
  have hUniv : C = Set.univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ hCne
  -- Upgrade the (now global) weak bound to the strict bound via H2/H3.
  intro T hT
  have hqC : (⟨T, Set.mem_Ici.mpr hT⟩ : ↥(Set.Ici (0 : ℝ))) ∈ C := by
    rw [hUniv]; exact Set.mem_univ _
  rw [hCdef] at hqC
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.restrict_apply] at hqC
  exact ⟨hH3 T hT hqC, hH2 T hT hqC⟩

/-- **Infinite-horizon value of a half-line quantity.**

For a real function `f : ℝ → ℝ`, `horizonSup f` is the supremum of its values over the
half-line `[0, ∞)`. For the bootstrap quantities `Rho`, `Ener` — which are *growing*
(monotone) sup-type functionals of the horizon `T` — this is exactly the `T → ∞` value
`f ∞ := ⨆ T ≥ 0, f T`. -/
noncomputable def horizonSup (f : ℝ → ℝ) : ℝ := sSup (f '' Set.Ici 0)

set_option linter.unusedVariables false in
/-- **MR1 — infinite-horizon corollary (`prop:P01-closure-target`, `∞`-horizon half).**

Under the hypotheses of `bootstrap_closure`, together with monotonicity of the (growing)
quantities `Rho`, `Ener` over `[0, ∞)`, the infinite-horizon values
`Rho ∞ = horizonSup Rho` and `Ener ∞ = horizonSup Ener` each satisfy the strict-improved
bound `≤ 2 K ε₀`, and hence `Rho ∞ + Ener ∞ ≤ 4 K ε₀`.

The monotonicity hypotheses are what license passing the per-`T` bound to the supremum: a
monotone, bounded-above quantity on `[0, ∞)` is bounded above precisely by its supremum,
which is the limit value `f ∞`. The numerical bound itself flows from the per-`T` closure
`bootstrap_closure`: every value `f T` (`T ≥ 0`) lies below `2 K ε₀`, so the supremum does
too (`csSup_le`).

The monotonicity hypotheses `hRmono`, `hEmono` are carried as *explicit* hypotheses per the
packet contract (03 note: they license interpreting `horizonSup` as the growing quantity's
`T → ∞` value). They are deliberately not consumed by the bound proof, which needs only the
per-`T` upper bound, so the unused-variable linter is scoped off for this declaration. -/
theorem bootstrap_closure_horizonSup
    {Rho Ener : ℝ → ℝ} {K ε₀ : ℝ} (hK : 1 ≤ K) (hε₀ : 0 < ε₀)
    (hRcont : ContinuousOn Rho (Set.Ici 0)) (hEcont : ContinuousOn Ener (Set.Ici 0))
    (hRho0 : Rho 0 = 0) (hEner0 : Ener 0 ≤ ε₀)
    (hH2 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * K * ε₀ ∧ Ener T ≤ 4 * K * ε₀) → Ener T ≤ 2 * K * ε₀)
    (hH3 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * K * ε₀ ∧ Ener T ≤ 4 * K * ε₀) → Rho T ≤ 2 * K * ε₀)
    (hRmono : MonotoneOn Rho (Set.Ici 0)) (hEmono : MonotoneOn Ener (Set.Ici 0)) :
    horizonSup Rho ≤ 2 * K * ε₀ ∧ horizonSup Ener ≤ 2 * K * ε₀ ∧
      horizonSup Rho + horizonSup Ener ≤ 4 * K * ε₀ := by
  -- The per-`T` closure (M002): both quantities lie below `2 K ε₀` at every `T ≥ 0`.
  have hpt := bootstrap_closure hK hε₀ hRcont hEcont hRho0 hEner0 hH2 hH3
  have hRsup : horizonSup Rho ≤ 2 * K * ε₀ := by
    refine csSup_le ⟨Rho 0, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro y ⟨T, hT, rfl⟩
    exact (hpt T (Set.mem_Ici.mp hT)).1
  have hEsup : horizonSup Ener ≤ 2 * K * ε₀ := by
    refine csSup_le ⟨Ener 0, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro y ⟨T, hT, rfl⟩
    exact (hpt T (Set.mem_Ici.mp hT)).2
  refine ⟨hRsup, hEsup, ?_⟩
  calc horizonSup Rho + horizonSup Ener ≤ 2 * K * ε₀ + 2 * K * ε₀ :=
        add_le_add hRsup hEsup
    _ = 4 * K * ε₀ := by ring

end Continuation
