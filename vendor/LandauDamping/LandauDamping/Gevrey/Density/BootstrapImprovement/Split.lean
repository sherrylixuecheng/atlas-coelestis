/-
# The `T_HL` identification — P13 items 6 and 7 (`lem:P13-split`)

Packet P13 (`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`), `sec:P13-elem`,
`lem:P13-split` and `eq:P13-split-identity`.

Three identities and one packaging lemma:

* `Hnl_eq_THL_add_Tnl` — the two-region form `H^{nl} = T_HL + T_nl`, the one the landed density
  tree is stated in (correction C2 of `Gevrey/Density/Splitting.lean`);
* `Tnl_eq_TLH_add_THH` — the complementary term's own split, `T_nl = T_LH + T_HH`;
* `Hnl_eq_THL_add_TLH_add_THH` — the source's own three-region `eq:P13-split-identity`;
* `hHsplit_of_Hnl` — the consumer-facing packaging: `Density.assembly_flat_of_P12`'s `hHsplit`
  and its `hsplitHL`, produced simultaneously at the instantiation `THL := Density.THL …`,
  `Tnl := Density.Tnl …`.  It is named for `hHsplit`, which is the only conjunct with content;
  see the warning below.

## What "discharges `hsplitHL`" does and does not mean (source flag F2)

`assembly_flat_of_P12`'s `hsplitHL` is a hypothesis *identifying an abstractly quantified* `THL`
with `Density.THL`.  It cannot be proved as a free-standing theorem — it is a constraint on a
universally quantified function — and it is not proved here.  What it can be is **`rfl` at the
instantiation `THL := Density.THL …`**, which is the second conjunct of `hHsplit_of_Hnl`.  What
P13 genuinely adds is the *first* conjunct: the identity that makes that instantiation compatible
with `hHsplit`, i.e. that inserting `Density.THL` and `Density.Tnl` into the four-way source
decomposition reproduces `H_ε`.  Nothing here touches `hfin` (`Ρ_ε(T) < ∞`, P00's qualitative
input) or `hres`/`hid` (P10's resolvent, `MATH-P10-penrose`); both remain exactly as open as they
were.  `MATH-P11-THL` therefore **narrows** on this module and does not close: neither
`assembly_flat` nor `assembly_flat_of_P12` drops `hsplitHL` from its signature here.

## The four (six) integrability side conditions are hypotheses, not derived

Decision gate G2, branch (a).  The `ξ`- and `τ`-integrability of each region's integrand is
carried as named hypotheses rather than derived from absolute convergence of the `ℓ`-sum by the
source's domination argument (`|h_HL|, |h_LH|, |h_HH| ≤ S`).  This matches the landed style:
`Density.assembly_flat` and `Density.Nb_easy_flat_le` both take their integrability this way
(`Assembly.lean:201-224`), and nothing in the landed tree currently produces the dominating
function `S(τ,ξ)`.  The `hxiNL`/`htauNL` pair of the two-region statement is *derived* from the
`LH` and `HH` pair in the three-region statement, so the source's three regions are the only
integrability data the headline identity asks for.

## Regime

`t` and `k` are arbitrary; the `τ`-integral runs over `Set.Ioc 0 t` and every hypothesis is
restricted to that interval, never to all of `ℝ`.
-/
import Mathlib
import LandauDamping.Gevrey.Density.BootstrapImprovement.Regions

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 6 — the split identities -/

/-- **`lem:P13-split`, two-region form (`eq:P13-split-identity` at `T_nl = T_LH + T_HH`).**

`H^{nl}_ε(t,k) = T_HL(t,k) + T_nl(t,k)`.

The `ℓ`-sum is split by `tsum_split_HL` under the source's standing absolute convergence `hsum`,
the two resulting integrands are integrated separately in `ξ` (`hxiHL`, `hxiNL`) and then in `τ`
(`htauHL`, `htauNL`), and the outer minus sign is distributed.  No estimate is used: this is
`rem:P13-split-is-bookkeeping`'s identity between two already-defined objects. -/
theorem Hnl_eq_THL_add_Tnl (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d)
    (hsum : ∀ (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖)
    (hxiHL : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (hxiNL : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (htauHL : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t))
    (htauNL : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t)) :
    Hnl P eps W rho A r t k = THL P eps W rho A r t k + Tnl P eps W rho A r t k := by
  have hinner : Set.EqOn
      (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0}, nlSummand eps W rho A tau k xi l)
      (fun tau : ℝ =>
        (∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
        + ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
      (Set.Ioc 0 t) := by
    intro tau htau
    dsimp only
    rw [← integral_add (hxiHL tau htau) (hxiNL tau htau)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun xi => ?_))
    dsimp only
    rw [tsum_split_HL eps W rho A tau k xi (hsum tau xi), mul_add]
  rw [THL_eq_indHL, Hnl, Tnl,
    setIntegral_congr_fun measurableSet_Ioc hinner, integral_add htauHL htauNL, neg_add]

/-- **`lem:P13-split`, the complementary term's own split.**

`T_nl(t,k) = T_LH(t,k) + T_HH(t,k)`.

Same argument as `Hnl_eq_THL_add_Tnl`, driven by `tsum_split_notHL` — i.e. by P11's landed
`Density.indicator_LH_add_indicator_HH`, transported to the ℂ-valued indicator in
`indLH_add_indHH`. -/
theorem Tnl_eq_TLH_add_THH (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d)
    (hsum : ∀ (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖)
    (hxiLH : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (hxiHH : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (htauLH : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t))
    (htauHH : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t)) :
    Tnl P eps W rho A r t k = TLH P eps W rho A r t k + THH P eps W rho A r t k := by
  have hinner : Set.EqOn
      (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
      (fun tau : ℝ =>
        (∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
        + ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
      (Set.Ioc 0 t) := by
    intro tau htau
    dsimp only
    rw [← integral_add (hxiLH tau htau) (hxiHH tau htau)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun xi => ?_))
    dsimp only
    rw [tsum_split_notHL eps W rho A tau k xi (hsum tau xi), mul_add]
  rw [Tnl, TLH, THH,
    setIntegral_congr_fun measurableSet_Ioc hinner, integral_add htauLH htauHH, neg_add]

/-- **`lem:P13-split` (`eq:P13-split-identity`) — the source's three-region identity.**

`H^{nl}_ε = T_HL + T_LH + T_HH`.

The `HL^c` integrability data the two-region route needs is *derived* here from the `LH` and `HH`
data, so the hypothesis list is exactly the source's three regions: absolute convergence of the
`ℓ`-sum plus `ξ`- and `τ`-integrability of each of the three region integrands. -/
theorem Hnl_eq_THL_add_TLH_add_THH (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d)
    (hsum : ∀ (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖)
    (hxiHL : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (hxiLH : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (hxiHH : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (htauHL : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t))
    (htauLH : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t))
    (htauHH : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t)) :
    Hnl P eps W rho A r t k
      = THL P eps W rho A r t k + TLH P eps W rho A r t k + THH P eps W rho A r t k := by
  -- the `HL^c` integrand is the sum of the `LH` and `HH` integrands, pointwise in `ξ`
  have hptwise : ∀ (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)),
      (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l
        = ((thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
              * ∑' l : {l : LatticeVec d // l ≠ 0},
                  indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
          + (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
              * ∑' l : {l : LatticeVec d // l ≠ 0},
                  indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l := by
    intro tau xi
    rw [tsum_split_notHL eps W rho A tau k xi (hsum tau xi), mul_add]
  have hxiNL : ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l := by
    intro tau htau
    exact ((hxiLH tau htau).add (hxiHH tau htau)).congr
      (Filter.Eventually.of_forall (fun xi => (hptwise tau xi).symm))
  have hNLint : Set.EqOn
      (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
      (fun tau : ℝ =>
        (∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
        + ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
      (Set.Ioc 0 t) := by
    intro tau htau
    dsimp only
    rw [← integral_add (hxiLH tau htau) (hxiHH tau htau)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun xi => hptwise tau xi))
  have htauNL : IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
        * ∑' l : {l : LatticeVec d // l ≠ 0},
            indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t) := by
    refine IntegrableOn.congr_fun (htauLH.add htauHH) ?_ measurableSet_Ioc
    intro tau htau
    exact (hNLint htau).symm
  rw [Hnl_eq_THL_add_Tnl P eps W rho A r t k hsum hxiHL hxiNL htauHL htauNL,
    Tnl_eq_TLH_add_THH P eps W rho A r t k hsum hxiLH hxiHH htauLH htauHH, add_assoc]

/-! ## Item 7 — packaging for `Density.assembly_flat_of_P12` -/

/-- **What "P13 discharges `hsplitHL`" actually means (source flag F2).**

Given P11's exact source decomposition `H = H^{in} + H^{nl} + H^{def}`
(`prop:P11-volterra-flat`) and the standing hypotheses of `lem:P13-split`, this produces
**simultaneously** the two hypotheses `Density.assembly_flat_of_P12` needs about its abstract
`THL`, at the instantiation `THL := Density.THL …`, `Tnl := Density.Tnl …`:

* `hHsplit : H t k = H^{in} t k + T_HL t k + T_nl t k + H^{def} t k` — this is the content, and it
  is `hH` rewritten by `lem:P13-split` and reassociated;
* `hsplitHL : T_HL = Density.THL …` — `rfl` at this instantiation, and **only** at this
  instantiation.

`hsplitHL` is a constraint on a universally quantified function and cannot be proved as a
free-standing theorem; the honest statement is that it is discharged *by instantiating*, which is
what the second conjunct records.

**Why the name says `hHsplit` and not `hsplitHL`.**  The second conjunct, read at this
instantiation, is literally `X = X` — it carries no mathematics, and a name advertising it would
advertise the wrong thing.  All of this theorem's content is the first conjunct, so the
declaration is named for that one.  The third hypothesis a caller of `assembly_flat_of_P12` still
owes — `hsplit`, the explicit formula for `Tnl` — is `Tnl_eq_hsplit_rhs`.  Neither `hfin` nor
`hres`/`hid` is touched. -/
theorem hHsplit_of_Hnl (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (H Hin Hdef : ℝ → LatticeVec d → ℂ)
    (hH : ∀ (t : ℝ) (k : LatticeVec d),
      H t k = Hin t k + Hnl P eps W rho A r t k + Hdef t k)
    (hsum : ∀ (_t : ℝ) (k : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖)
    (hxiHL : ∀ (t : ℝ) (k : LatticeVec d), ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (hxiNL : ∀ (t : ℝ) (k : LatticeVec d), ∀ tau ∈ Set.Ioc (0 : ℝ) t,
      Integrable fun xi : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
    (htauHL : ∀ (t : ℝ) (k : LatticeVec d),
      IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t))
    (htauNL : ∀ (t : ℝ) (k : LatticeVec d),
      IntegrableOn (fun tau : ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l) (Set.Ioc 0 t)) :
    (∀ (t : ℝ) (k : LatticeVec d), H t k
        = Hin t k + THL P eps W rho A r t k + Tnl P eps W rho A r t k + Hdef t k)
      ∧ (∀ (t' : ℝ) (k' : LatticeVec d),
        THL P eps W rho A r t' k' = THL P eps W rho A r t' k') := by
  refine ⟨fun t k => ?_, fun _ _ => rfl⟩
  rw [hH t k,
    Hnl_eq_THL_add_Tnl P eps W rho A r t k (hsum t k) (hxiHL t k) (hxiNL t k)
      (htauHL t k) (htauNL t k)]
  ring

end LandauDamping.Density

