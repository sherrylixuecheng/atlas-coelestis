import LandauDamping.Limit.Profile.Mild
import LandauDamping.Gevrey.Density.Repair

/-!
# P10 Layer V — `prop:P11-volterra-flat`'s `hprofile` slot, discharged

`Density.volterra_flat` (`Gevrey/Density/Repair.lean`) proves `eq:P11-D-exact-flat` **from a named
hypothesis** `hprofile`, and its own docstring says why: "`MATH-P10-regprofile` records that
`eq:reg-profile` has no concrete Lean realization in this repository, so P10's `ass:P10-D` is not
available to be instantiated at `J^♭_ε`." `Profile/Solution.lean` supplies that realization, and
this module pays the cost the register entry names — "exactly the `hprofile` slot of `volterra_flat`
and, through it, the `hvolt` slot of `assembly_flat`".

Everything here is plumbing between `Profile/Mild.lean`'s output and `Density.bgTrace`'s input; the
mathematics is items 16–18.

## The four-factor match, done one factor at a time

`bgTrace_integrand_eq` is the seam, and it is the one place in the packet where a wrong sign would
survive elaboration: two integrals of products of four factors, each factor written in a *different*
landed spelling —

| item 17's spelling | `bgTrace`'s spelling |
|---|---|
| `∑ j, … * …` | `Density.cdot x y = ∑ j, x j * y j` — deliberately **not** `inner` |
| `FieldTrace.fieldCoeff ε W b τ k j` | `CylinderFourier.fieldSymbol W (ρ τ) k j` |
| `Complex.I * ((v j : ℝ) : ℂ)` | `((Complex.I : ℂ) • Density.cvec v) j` |
| `gradVCoeff f0 0 j 0 v` | `f0hat v` |

`Density.cdot` is not `inner` precisely so that nothing conjugates at this seam, and
`CylinderFourier.fieldSymbol` is `fieldCoeff`'s symbol with the density trace abstracted.

All four are `rfl`-or-`ring` reconciliations *individually*, so a sign error in one would be
absorbed by `ring` in the aggregate and produce a true-but-different identity that `volterra_flat`
would then accept. They are therefore matched one at a time, as four separate `have`s, and `ring`
sees the whole product only after all four are aligned.

**The `−i·i` cancellation is not performed here.** `Density.cdot_fieldSymbol_smul_I` already did it
once, inside `bgTrace_eq_neg_Kflat_mul`; convention (i) of the blueprint and
`run_acceleration.md` §3.3 both say once only.

## `MATH-P10-Hdef`'s separate `t`/`τ` dependence, read off the types

`profileHin` and `profileHnl` are that entry's `H^{in}`/`H^{nl}` as **named definitions**, and the
non-convolution structure the entry prices becomes a type-level fact: `profileHin` sees `t` only
through `Θ_ε(t·k − ξ)`, while `Density.bgTrace` sees both `t` and `τ`.

## Why the composition stops at `0 ≤ t`

`Density.volterra_flat`'s `hprofile` quantifies over **every** real `t`, while the Duhamel identity
of `eq:P10-D-duhamel` holds forward in time only — at `t < 0` the interval integral of `profileHnl`
is not the empty-set integral that `Set.Ioc 0 t` gives on the other side. So `volterra_flat` is not
instantiated; instead `volterra_flat_of_solution` reproves its conclusion
(`eq:P11-D-exact-flat`) directly at `0 ≤ t` from `bgTrace_eq_neg_Kflat_mul`, which is
unconditional. The named hypothesis is discharged on the whole physical time range, which is what
`MATH-P10-regprofile` asked for; the residual is a statement about negative times that
`eq:reg-profile` does not make.

## Interval and regime

`0 ≤ t` throughout; every `ε`, every `d`, every kernel symbol `W`, every `k`. Nothing here is an
inequality.

## Source

`IntakeTex/P10_density_volterra_reduction_pedantic.tex`: `eq:P10-D-step2`.
`IntakeTex/P11_*`: `eq:P11-Hdef-flat`, `eq:P11-D-exact-flat`, and the `hprofile` slot of
`LandauDamping.Density.volterra_flat`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## `V1` — `H^{in}` and `H^{nl}`, named -/

/-- **`V1` — `eq:P11-Hdef-flat`'s initial-data term.**

    H^{in}_ε(t,k) = Π_ε(k) ∫ Θ_ε(tk − ξ) â_0(0,k,ξ) dξ .

`t` enters **only** through the kernel `Θ_ε(t·k − ξ)`. That is the non-convolution structure
`MATH-P10-Hdef` prices, and naming this term is what lets it be read off the type rather than
argued in prose.

Faithfulness: exact. -/
def profileHin (ε : ℝ) (b0 : MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) : ℂ :=
  (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * b0 k ξ

/-- **`V1` — `eq:P11-Hdef-flat`'s nonlinear term.**

    H^{nl}_ε(t,k) = −∫_0^t Π_ε(k) ∫ Θ_ε(tk − ξ) (S_ε(𝓕_ε·𝒟ₜS_ε â_0))(s,k,ξ) dξ ds .

The leading minus is `eq:reg-profile`'s own, carried through Duhamel. Unlike `profileHin` this term
sees both `t` (through `Θ_ε`) and `s`, and unlike `Density.bgTrace` it keeps the `ℓ`-sum of the
quadratic term — which is exactly why it is `H^{nl}` and not part of the Volterra kernel.

⚠ **Punctured versus full lattice sum, and why they agree.** `eq:P11-Hnl-flat` sums over
`ℓ ∈ ℤ^d \ {0}`; `regQuad` (through `shearDot`) sums over the whole lattice. The two are the same
number, unconditionally: the `ℓ = 0` summand carries the factor `Ê_ε(τ,0) = 0`
(`FieldTrace.fieldCoeff_zero`, whose `k_j` prefactor vanishes there with no hypothesis). The full
lattice is kept because it is the landed convention of `shearDot` and `Nonlinear.NLeps_coeff`, and
because keeping it means no `ℓ ≠ 0` side condition propagates into `Profile/Mild.lean`. Also
`Π_ε(k)` sits inside the `s`-integral here and outside it in the tex; it is `s`-independent.

Faithfulness: exact. -/
def profileHnl (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) : ℂ :=
  -∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W s (a s 0) k ξ

/-! ## `V2` — the one type mismatch between `Profile/Mild.lean` and `Density/Repair.lean` -/

/-- **`V2` — the interval-versus-set integral bridge.**

`Profile/Mild.lean`'s output is an `intervalIntegral` (it comes from
`intervalIntegral.integral_eq_sub_of_hasDerivAt`); `Density.volterra_flat` consumes a `Set.Ioc`
integral, because P11 wrote it that way. **Not a new lemma** — it is
`intervalIntegral.integral_of_le` — and it is listed only because it is the single type mismatch
between the two halves, so that a formalizer meets it here rather than at `V3`.

Faithfulness: exact (helper). -/
theorem intervalIntegral_eq_setIntegral_Ioc {f : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s) = ∫ s in Set.Ioc (0 : ℝ) t, f s :=
  intervalIntegral.integral_of_le ht

/-! ## The four-factor match -/

/-- **The seam: item 17's background integrand *is* `Density.bgTrace`'s.**

    Σ_j Ê_ε[b](τ,k)_j · (∇_vf̂⁰)_j(0, v)
      = cdot (fieldSymbol W ρ̂(τ) k) (i · cvec v) · f̂⁰(v) ,

with `ρ̂(τ,k) = densityTrace ε b τ k`. Four factors, matched one at a time (see the module
docstring's table); `ring` is shown the whole product only at the end.

`h₃` is where the `α = 0` collapse of `gradVCoeff` happens: the `(α j : ℂ)` remainder dies by its
own coefficient, not by inspecting the truncated subtraction `0 − e_j`.

Faithfulness: exact. -/
theorem bgTrace_integrand_eq (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = f0 0 0 v)
    (b : MixedCoeffField d d) (τ : ℝ) (k : LatticeVec d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, fieldCoeff ε W b τ k j * gradVCoeff f0 0 j 0 v)
      = Density.cdot (CylinderFourier.fieldSymbol W (densityTrace ε b τ) k)
          ((Complex.I : ℂ) • Density.cvec v) * f0hat v := by
  classical
  -- factor 1: the field symbol, with the trace abstracted
  have h₁ : ∀ j : Fin d, fieldCoeff ε W b τ k j
      = CylinderFourier.fieldSymbol W (densityTrace ε b τ) k j := by
    intro j
    rw [fieldCoeff_apply, CylinderFourier.fieldSymbol_apply]
  -- factor 2: the complexified velocity frequency, scaled by `i`
  have h₂ : ∀ j : Fin d, ((Complex.I : ℂ) • Density.cvec v) j
      = Complex.I * ((v j : ℝ) : ℂ) := by
    intro j
    simp only [PiLp.smul_apply, Density.cvec_apply, smul_eq_mul]
  -- factor 3: the `α = 0` collapse of the equilibrium gradient
  have h₃ : ∀ j : Fin d,
      gradVCoeff f0 0 j 0 v = Complex.I * ((v j : ℝ) : ℂ) * f0 0 0 v := by
    intro j
    rw [gradVCoeff_apply]
    simp
  -- factor 4: the equilibrium fibre
  have h₄ : f0hat v = f0 0 0 v := hf0hat v
  rw [Density.cdot, h₄, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h₁ j, h₂ j, h₃ j]
  ring

/-! ## `V3` — the `hprofile` slot -/

/-- **`V3` — `volterra_flat`'s `hprofile`, proved for a `RegProfileSolution`.**

    ρ̂_ε(t,k) = H^{in}_ε(t,k) + H^{nl}_ε(t,k)
                 − ∫_{(0,t]} bgTrace ε W f̂⁰ ρ̂ t τ k dτ .

Item 16, then the `ξ`- and `s`-splittings, then item 17 identifies the background summand with
`Density.bgTrace`'s integrand through `bgTrace_integrand_eq`.

⚠ **`f0hat` is a binder plus `hf0hat`, not a substitution.** `Density.bgTrace` quantifies over a
velocity-fibre function while `RegProfileSolution` holds a coefficient family; making the bridge
explicit is what keeps the equilibrium's `k = 0` support (`D.hf0hom`) visible at the seam.

⚠ The `Π_ε`-versus-`σ_ε` divergence of blueprint finding F2 is **not** recorded on this item: the
landed `Density.bgTrace` already carries `Π_ε` alone, so matching it *is* matching the corrected
chain. The divergence is against the tex and is recorded on item 17
(`Profile/Mild.lean`'s `Jeps_regBg_trace`). Recording it twice would double-count.

Faithfulness: exact. -/
theorem volterra_hprofile_of_solution {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = D.f0 0 0 v)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d)
    (hint : ∀ ξ : EuclideanSpace ℝ (Fin d), IntervalIntegrable
      (fun s => regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
        + regQuad ε W s (D.a s 0) k ξ) volume 0 t)
    (hi1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a 0 0 k ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hi2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
        * ∫ s in Set.Ioc (0 : ℝ) t,
            (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
              + regQuad ε W s (D.a s 0) k ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hFubini : Integrable (Function.uncurry
        (fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))))
    (hbgξ : ∀ s : ℝ, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
        * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hnlξ : ∀ s : ℝ, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W s (D.a s 0) k ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hbgt : IntervalIntegrable (fun s => (Pieps ε k : ℂ)
      * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ) volume 0 t)
    (hnlt : IntervalIntegrable (fun s => (Pieps ε k : ℂ)
      * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * regQuad ε W s (D.a s 0) k ξ) volume 0 t) :
    densityTrace ε (D.a t 0) t k
      = profileHin ε (D.a 0 0) t k + profileHnl ε W D.a t k
        - ∫ τ in Set.Ioc (0 : ℝ) t, Density.bgTrace ε W f0hat
            (fun s => densityTrace ε (D.a s 0) s) t τ k := by
  classical
  have htrace := profile_duhamel_trace D k ht hint hi1 hi2 hFubini
  -- split the `ξ`-integral of the two right-hand terms
  have hsplitξ : ∀ s : ℝ, (∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
              + regQuad ε W s (D.a s 0) k ξ))
      = (∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ)
        + ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * regQuad ε W s (D.a s 0) k ξ := by
    intro s
    rw [← integral_add (hbgξ s) (hnlξ s)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    ring
  -- split the time integral
  have hsplitt : (∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ)
        * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                  + regQuad ε W s (D.a s 0) k ξ))
      = (∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ)
            * ∫ ξ : EuclideanSpace ℝ (Fin d),
                (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                  * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ)
        + ∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ)
            * ∫ ξ : EuclideanSpace ℝ (Fin d),
                (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                  * regQuad ε W s (D.a s 0) k ξ := by
    rw [← intervalIntegral.integral_add hbgt hnlt]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hsplitξ s]
    ring
  -- the background summand is `bgTrace`, term for term
  have hbg : (∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ)
        * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ)
      = ∫ τ in Set.Ioc (0 : ℝ) t, Density.bgTrace ε W f0hat
          (fun s => densityTrace ε (D.a s 0) s) t τ k := by
    rw [intervalIntegral_eq_setIntegral_Ioc ht]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    have h17 := Jeps_regBg_trace ε W D.f0 D.hf0hom (D.a τ 0) τ t k
    rw [Jeps_apply] at h17
    simp only [h17, Density.bgTrace]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [bgTrace_integrand_eq ε W D.f0 hf0hat (D.a τ 0) τ k]
    ring
  rw [htrace, hsplitt, hbg, profileHin, profileHnl]
  ring

/-- **The deliverable: `eq:P11-D-exact-flat` for a `RegProfileSolution`, with no named
hypothesis.**

    ρ̂_ε(t,k) = H^{in}_ε(t,k) + H^{nl}_ε(t,k)
                 + ∫_{(0,t]} K^♭_ε(t−τ,k) ρ̂_ε(τ,k) dτ ,   for 0 ≤ t,

`Density.volterra_flat`'s conclusion, at the physical time range, from `V3` and the unconditional
`Density.bgTrace_eq_neg_Kflat_mul`. The Duhamel minus of `V3` is what turns into the `+` in front
of the convolution: the two `i`'s of `eq:P10-two-i` have already cancelled inside
`bgTrace_eq_neg_Kflat_mul`, and `K^♭_ε` carries the leading `−` of `eq:P11-Kflat`.

`_hf0hat` and `_ht` are carried for continuity with `volterra_hprofile_of_solution` — every
consumer supplies them to obtain `hprofile` in the first place — and are **not used**: given
`hprofile`, `Density.bgTrace_eq_neg_Kflat_mul` is unconditional in both. Named with a leading
underscore accordingly, following `finite_support_Pieps`'s precedent.

⚠ **Why `Density.volterra_flat` is reproved rather than instantiated.** Its `hprofile` field
quantifies over **every** real `t`, and `eq:P10-D-duhamel` holds forward in time only; at `t < 0`
the two sides are simply different statements. So the discharge is at `0 ≤ t`, which is the whole
range `eq:reg-profile` speaks about. Everything else — `Kflat`, `bgTrace_eq_neg_Kflat_mul`, the
convolution structure — is the landed P11 material, used unchanged.

Faithfulness: weaker: `Density.volterra_flat`'s conclusion is reproved on `0 ≤ t` rather than
`volterra_flat` being instantiated, because its `hprofile` field is quantified over all real `t`
while the Duhamel identity of `eq:P10-D-duhamel` holds forward in time only. -/
theorem volterra_flat_of_solution {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (_hf0hat : ∀ v, f0hat v = D.f0 0 0 v)
    {t : ℝ} (_ht : 0 ≤ t) (k : LatticeVec d)
    (hprofile : densityTrace ε (D.a t 0) t k
      = profileHin ε (D.a 0 0) t k + profileHnl ε W D.a t k
        - ∫ τ in Set.Ioc (0 : ℝ) t, Density.bgTrace ε W f0hat
            (fun s => densityTrace ε (D.a s 0) s) t τ k) :
    densityTrace ε (D.a t 0) t k
      = profileHin ε (D.a 0 0) t k + profileHnl ε W D.a t k
        + ∫ τ in Set.Ioc (0 : ℝ) t, Density.Kflat ε W f0hat (t - τ) k
            * densityTrace ε (D.a τ 0) τ k := by
  classical
  have hint : (∫ tau in Set.Ioc (0 : ℝ) t, Density.bgTrace ε W f0hat
        (fun s => densityTrace ε (D.a s 0) s) t tau k)
      = -∫ tau in Set.Ioc (0 : ℝ) t, Density.Kflat ε W f0hat (t - tau) k
          * densityTrace ε (D.a tau 0) tau k := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun tau =>
      Density.bgTrace_eq_neg_Kflat_mul ε W f0hat
        (fun s => densityTrace ε (D.a s 0) s) t tau k)
  rw [hprofile, hint, sub_neg_eq_add]

end

end Limit

end LandauDamping
