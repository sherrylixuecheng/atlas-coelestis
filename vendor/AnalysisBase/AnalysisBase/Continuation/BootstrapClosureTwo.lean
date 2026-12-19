import AnalysisBase.Continuation.BootstrapClosure

/-!
# Two-constant abstract bootstrap closure

`AnalysisBase.Continuation.BootstrapClosure` proves the abstract continuity-induction
("clopen") closure for two half-line quantities `Rho`, `Ener` sharing a **single** amplitude
constant `K`. In applications the two quantities are measured in different units and carry
**different** constants `KR`, `KE`: the improvement step delivers `Rho T ≤ 2 KR ε₀` from
`Rho T ≤ 4 KR ε₀ ∧ Ener T ≤ 4 KE ε₀`, and symmetrically for `Ener`.

This module supplies that `(KR, KE)`-separated form. It is a **rescaling corollary**, not a
second proof: applying the landed single-`K` statement to `Rho / KR` and `Ener / KE` at `K = 1`
turns every hypothesis into a `div_le_iff₀` rewrite of the corresponding two-constant one, and
the conclusion divides back. Nothing about the clopen argument is repeated here.

It lives in its own file rather than being appended to `BootstrapClosure.lean` so that adding it
does not invalidate that module's `.olean` for the broad set of downstream files that import it.

Main declarations:

* `Continuation.bootstrap_closure_two` — the per-`T` two-constant closure.
* `Continuation.bootstrap_closure_two_horizonSup` — its infinite-horizon corollary.
-/

namespace Continuation

open Set

/-- **Two-constant abstract bootstrap closure (per-`T` half).**

For two real functions `Rho Ener : ℝ → ℝ` continuous on `[0, ∞)`, with initial data
`Rho 0 = 0`, `Ener 0 ≤ ε₀`, and an improvement step turning the *joint* weak bound
`Rho T ≤ 4 KR ε₀ ∧ Ener T ≤ 4 KE ε₀` into the strict-improved bounds `Rho T ≤ 2 KR ε₀` and
`Ener T ≤ 2 KE ε₀`, those strict-improved bounds hold for **all** times `T ≥ 0`.

The two amplitudes `KR`, `KE` are separated: `Rho` is measured against `KR` and `Ener` against
`KE` on both sides of the improvement step. Taking `KR = KE` recovers `bootstrap_closure`.

The proof rescales: `bootstrap_closure` is applied at `K := 1` to `Rho / KR` and `Ener / KE`,
which is legitimate because `KR, KE ≥ 1 > 0`. Under that rescaling each hypothesis above is the
`div_le_iff₀` transcription of the single-`K` one (`Ener 0 ≤ ε₀ ≤ KE ε₀` supplies the initial
datum), and the conclusion divides back. -/
theorem bootstrap_closure_two
    {Rho Ener : ℝ → ℝ} {KR KE ε₀ : ℝ} (hKR : 1 ≤ KR) (hKE : 1 ≤ KE) (hε₀ : 0 < ε₀)
    (hRcont : ContinuousOn Rho (Set.Ici 0)) (hEcont : ContinuousOn Ener (Set.Ici 0))
    (hRho0 : Rho 0 = 0) (hEner0 : Ener 0 ≤ ε₀)
    (hH2 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * KR * ε₀ ∧ Ener T ≤ 4 * KE * ε₀) → Ener T ≤ 2 * KE * ε₀)
    (hH3 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * KR * ε₀ ∧ Ener T ≤ 4 * KE * ε₀) → Rho T ≤ 2 * KR * ε₀) :
    ∀ T, 0 ≤ T → Rho T ≤ 2 * KR * ε₀ ∧ Ener T ≤ 2 * KE * ε₀ := by
  have hKRpos : (0 : ℝ) < KR := lt_of_lt_of_le one_pos hKR
  have hKEpos : (0 : ℝ) < KE := lt_of_lt_of_le one_pos hKE
  -- The rescaled quantities `Rho / KR`, `Ener / KE` inherit continuity and the initial data.
  have hRcont' : ContinuousOn (fun T => Rho T / KR) (Set.Ici 0) := hRcont.div_const KR
  have hEcont' : ContinuousOn (fun T => Ener T / KE) (Set.Ici 0) := hEcont.div_const KE
  have hRho0' : (fun T => Rho T / KR) 0 = 0 := by simp [hRho0]
  have hEner0' : (fun T => Ener T / KE) 0 ≤ ε₀ := by
    simp only
    rw [div_le_iff₀ hKEpos]
    nlinarith
  -- Each improvement hypothesis is the `div_le_iff₀` transcription of the two-constant one.
  have hH2' : ∀ T, 0 ≤ T →
      ((fun T => Rho T / KR) T ≤ 4 * 1 * ε₀ ∧ (fun T => Ener T / KE) T ≤ 4 * 1 * ε₀) →
      (fun T => Ener T / KE) T ≤ 2 * 1 * ε₀ := by
    rintro T hT ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    rw [div_le_iff₀ hKRpos] at h1
    rw [div_le_iff₀ hKEpos] at h2
    rw [div_le_iff₀ hKEpos]
    have hstep := hH2 T hT ⟨by linarith, by linarith⟩
    linarith
  have hH3' : ∀ T, 0 ≤ T →
      ((fun T => Rho T / KR) T ≤ 4 * 1 * ε₀ ∧ (fun T => Ener T / KE) T ≤ 4 * 1 * ε₀) →
      (fun T => Rho T / KR) T ≤ 2 * 1 * ε₀ := by
    rintro T hT ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    rw [div_le_iff₀ hKRpos] at h1
    rw [div_le_iff₀ hKEpos] at h2
    rw [div_le_iff₀ hKRpos]
    have hstep := hH3 T hT ⟨by linarith, by linarith⟩
    linarith
  -- The landed single-`K` closure at `K = 1`, then divide back.
  have key := bootstrap_closure (K := 1) (ε₀ := ε₀) le_rfl hε₀ hRcont' hEcont' hRho0' hEner0'
    hH2' hH3'
  intro T hT
  obtain ⟨h1, h2⟩ := key T hT
  rw [div_le_iff₀ hKRpos] at h1
  rw [div_le_iff₀ hKEpos] at h2
  exact ⟨by linarith, by linarith⟩

/-- **Two-constant abstract bootstrap closure (`∞`-horizon half).**

Under the hypotheses of `bootstrap_closure_two`, the infinite-horizon values
`horizonSup Rho` and `horizonSup Ener` satisfy the same strict-improved bounds, and hence their
sum is at most `2 KR ε₀ + 2 KE ε₀`.

Each supremum is bounded by `csSup_le`: the value set `Rho '' Ici 0` is nonempty (it contains
`Rho 0`) and every element lies below `2 KR ε₀` by the per-`T` closure. -/
theorem bootstrap_closure_two_horizonSup
    {Rho Ener : ℝ → ℝ} {KR KE ε₀ : ℝ} (hKR : 1 ≤ KR) (hKE : 1 ≤ KE) (hε₀ : 0 < ε₀)
    (hRcont : ContinuousOn Rho (Set.Ici 0)) (hEcont : ContinuousOn Ener (Set.Ici 0))
    (hRho0 : Rho 0 = 0) (hEner0 : Ener 0 ≤ ε₀)
    (hH2 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * KR * ε₀ ∧ Ener T ≤ 4 * KE * ε₀) → Ener T ≤ 2 * KE * ε₀)
    (hH3 : ∀ T, 0 ≤ T → (Rho T ≤ 4 * KR * ε₀ ∧ Ener T ≤ 4 * KE * ε₀) → Rho T ≤ 2 * KR * ε₀) :
    horizonSup Rho ≤ 2 * KR * ε₀ ∧ horizonSup Ener ≤ 2 * KE * ε₀ ∧
      horizonSup Rho + horizonSup Ener ≤ 2 * KR * ε₀ + 2 * KE * ε₀ := by
  have hpt := bootstrap_closure_two hKR hKE hε₀ hRcont hEcont hRho0 hEner0 hH2 hH3
  have hRsup : horizonSup Rho ≤ 2 * KR * ε₀ := by
    refine csSup_le ⟨Rho 0, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro y ⟨T, hT, rfl⟩
    exact (hpt T (Set.mem_Ici.mp hT)).1
  have hEsup : horizonSup Ener ≤ 2 * KE * ε₀ := by
    refine csSup_le ⟨Ener 0, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro y ⟨T, hT, rfl⟩
    exact (hpt T (Set.mem_Ici.mp hT)).2
  exact ⟨hRsup, hEsup, add_le_add hRsup hEsup⟩

end Continuation
