import LandauDamping.Limit.Admissible
import LandauDamping.Gevrey.Density.Repair

/-!
# P22 Layer E items E1–E2 — `GlobalData13`'s three resolvent fields at an admissible equilibrium

`LandauDamping.GlobalData13` carries three hypotheses about the Volterra resolvent of
`ass:P10-resolvent`:

    hres   : Volterra.Resolvent.ResDecay Res C_R gamma
    hRmeas : ∀ k, Measurable fun t => Res t k
    hid    : Volterra.Resolvent.ResIdent (Density.Kern W f0hat) Res

This module produces all three from `Limit.EquilibriumClass` alone, and in doing so pins the
structure's two resolvent constants to the explicit values of `eq:P10a-CRgamma`:

    C_R := Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0
    gamma := Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0 .

## The cast seam, and why it is the whole content of E1

`Limit.resolvent_of_equilibriumClass` (`Limit/Admissible.lean`) already produces a resolvent, but
it states its identity clause at `Volterra.Resolvent.kernP10 W EC.f0hat`, whereas `GlobalData13`
asks for `LandauDamping.Density.Kern W EC.f0hat`. The two kernels are

    kernP10 W f̂⁰ t k = −(t : ℂ) · ((|k| : ℝ) : ℂ)²   · Ŵ(k) · f̂⁰(t • k)
    Kern    W f̂⁰ t k = −(t : ℂ) · ((|k|² : ℝ) : ℂ)   · Ŵ(k) · f̂⁰(t • k)

— *the same mathematics*, differing only in whether the square is taken before or after the
`ℝ → ℂ` coercion. `kernP10_eq_Kern` is that one-step cast identity, and it is the seam register
entry `MATH-P10a-downstream-unconditional` has owed since 2026-08-19.

## Why a `Volterra.Resolvent` lemma lives at the `Limit` layer

`kernP10_eq_Kern` is named for its subject — it is a fact about `Volterra.Resolvent.kernP10` — but
it cannot live under `LandauDamping/Volterra/`: `Density.Kern` is declared in
`LandauDamping/Gevrey/Density/Repair.lean`, and `Gevrey/Density/` already depends on
`Volterra/Resolvent/Scalars.lean`, so an import in the other direction would invert the
repository's dependency layering (and, for `Repair.lean` itself, come within one file of a cycle).
The bridge therefore sits at the first layer that legitimately sees both trees. The page for this
module declares both namespaces.

## What E1/E2 do **not** close

`MATH-P10a-downstream-unconditional` has two clauses. This module discharges the second one (the
`kernP10` ↔ `Density.Kern` bridge, added to the entry on 2026-08-22). The first — *every* landed
P10–P15 theorem that takes `ass:P10-resolvent` as a hypothesis still quantifies over an abstract
`Res` with `hRd`/`hRi`, `thm:P14-main` included — is untouched here and the entry stays open.

## Interval and regime

Nothing here is time-localized: `ResDecay` is a bound at every `0 ≤ t` and `ResIdent` is an a.e.
identity on `Set.Ioi 0`, both quantified over every nonzero mode `k`. The constants
`kappa0`/`gammaRes` depend only on the fixed data `(C_W, C_{f⁰}, λ₀)`; the threshold that makes
`gammaRes` positive is `EquilibriumClass.hstar` (`eq:P10a-star`).

## Source

`IntakeTex/P10a_resolvent_perturbative_pedantic.tex`, `thm:P10a-existence` and `eq:P10a-CRgamma`.
No new mathematics on the resolvent side: the existence is `Volterra.Resolvent.thm_P10a_existence`,
already landed, and this module only moves its conclusion onto the kernel `GlobalData13` names.
-/

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

namespace Volterra.Resolvent

variable {d : ℕ}

/-! ## E1 — the cast bridge between the two spellings of `eq:P10-Kern` -/

/-- **P22 Layer E1.** The P10a kernel and the P10/P11 density kernel are the same function:

`kernP10 W f̂⁰ t k = Density.Kern W f̂⁰ t k`.

Both are `−t|k|²Ŵ(k)f̂⁰(kt)`; they differ only in whether `|k|²` is squared in `ℝ` and then coerced
(`Density.Kern`) or coerced and then squared in `ℂ` (`kernP10`). `Complex.ofReal_pow` is the whole
proof.

This is the bridge register entry `MATH-P10a-downstream-unconditional` records as owed, and it is
what lets `Limit.resolvent_of_equilibriumClass`'s conclusion be read at `GlobalData13.hid`'s
kernel.

Faithfulness: exact — an identity of two landed definitions, with no hypotheses. -/
theorem kernP10_eq_Kern (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (k : LatticeVec d) :
    kernP10 W f0hat t k = LandauDamping.Density.Kern W f0hat t k := by
  rw [kernP10_def, LandauDamping.Density.Kern_def, Complex.ofReal_pow]

/-- The function-level form of `kernP10_eq_Kern`, which is what a rewrite inside `ResIdent` — a
predicate on the *kernel as a function* — actually needs. -/
theorem kernP10_eq_Kern' (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) :
    kernP10 W f0hat = LandauDamping.Density.Kern W f0hat := by
  funext t k
  exact kernP10_eq_Kern W f0hat t k

end Volterra.Resolvent

namespace LandauDamping

namespace Limit

variable {d : ℕ}

/-! ## E2 — `GlobalData13.hRmeas`/`hres`/`hid` from `EquilibriumClass` -/

/-- **P22 Layer E2 — `thm:P10a-existence` in `GlobalData13`'s own shape.**

For an admissible equilibrium and a potential satisfying `ass:P00-potential`, there is a resolvent
`Res` supplying `GlobalData13`'s three resolvent fields simultaneously:

* `hRmeas` — each mode slice `t ↦ Res t k` is measurable;
* `hres` — `ResDecay Res (kappa0 C_W C_{f⁰} λ₀) (gammaRes C_W C_{f⁰} λ₀)`, i.e.
  `‖R(t,k)‖ ≤ κ₀|k|⁻¹e^{−γ|k|t}` with the explicit constants of `eq:P10a-CRgamma`;
* `hid` — `ResIdent (Density.Kern W f̂⁰) Res`, **at the kernel `GlobalData13` names**, which is
  where this differs from `Limit.resolvent_of_equilibriumClass`.

The positivity `0 < gammaRes C_W EC.C_f0 EC.lam0` is *not* restated in the conclusion — it is
`Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hC_f0.le EC.hstar` at any time, and `GlobalData13`
does not carry it as a field.

Faithfulness: `partial`. The statement is the source's, with the same one added hypothesis
`resolvent_of_equilibriumClass` already carries — `Measurable f̂⁰`, here the class field
`EquilibriumClass.hf0meas`, which the source leaves implicit in writing its convolution integrals.
The *other* half of that theorem's recorded divergence — the conclusion being stated at
`kernP10` rather than at `Density.Kern` — is discharged here by `Volterra.Resolvent.kernP10_eq_Kern`
and is gone. -/
theorem resolvent_fields_of_equilibriumClass (P : LDParameters d) (W : LatticeVec d → ℂ)
    {C_W gamma : ℝ} (hCW : 0 ≤ C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    ∃ Res : ℝ → LatticeVec d → ℂ,
      (∀ k : LatticeVec d, Measurable fun t => Res t k)
        ∧ Volterra.Resolvent.ResDecay Res (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
        ∧ Volterra.Resolvent.ResIdent (Density.Kern W EC.f0hat) Res := by
  obtain ⟨Res, hRmeas, -, hres, hid⟩ :=
    resolvent_of_equilibriumClass P W hCW hgam hW EC
  refine ⟨Res, hRmeas, hres, ?_⟩
  rwa [Volterra.Resolvent.kernP10_eq_Kern' W EC.f0hat] at hid

end Limit

end LandauDamping
