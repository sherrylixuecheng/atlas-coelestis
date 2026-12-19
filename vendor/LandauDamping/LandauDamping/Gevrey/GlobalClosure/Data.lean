import LandauDamping.Gevrey.GlobalClosure
import LandauDamping.Gevrey.BootstrapContinuity
import LandauDamping.Gevrey.Dissipation
import LandauDamping.Gevrey.Density.BootstrapImprovement
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import LandauDamping.Gevrey.EnergyBootstrap.Absorption
import LandauDamping.Volterra.Resolvent.Reduction

/-!
# `GlobalData` — the standing regularity of §`sec:P14-conv`, bundled

The single input bundle of P14's headline theorem. Every field is a hypothesis the source's
§`sec:P14-conv` states as *standing* — "a solution `f_ε` meeting all of P00–P13's standing
regularity requirements" — and **nothing that P09 or P13 concludes is a field**. The two
improvement implications `hH2`/`hH3` that the abstract closure consumes are *derived* from this
bundle, in `GlobalClosure/Improvement.lean`, by calling the landed
`EnergyBootstrap.energy_improvement` and `Density.density_improvement_toReal`. That is the whole
content of the packet's gate G-A, resolved to branch (b) by human ruling: the composition
P09 ∘ P13 ∘ closure is machine-checked, and only the inputs are assumed.

## Three halves, not one structure

`GlobalData` is assembled from three smaller bundles, because they have disjoint subject matter
and disjoint failure modes:

* `GlobalData13` — the 40-odd standing hypotheses of `Density.density_improvement_toReal`,
  transcribed field by field from that signature. It carries the regularization `ε`, the
  interaction potential `W`, the background profile `f₀`, the resolvent `Res`, the six density
  fields `ρ, H, H_in, T_HL, T_nl, H_def`, the initial moment family `fin` and the solution's
  moment family `A`.
* `GlobalDataEner` — the modulus-of-continuity data of `lem:P14-pointwise-cont`: the increments of
  the coefficient family tend to `0` in the `𝖡`-surrogate norm, plus measurability and finiteness.
  This is the one place register entry `DEC-P19-ener-modulus` enters. It carries **no** function
  space and no `RegularizedVP` object; the superseded `X_*`-curve form survives as the sufficient
  condition `enerModulus_of_xast_curve`.
* `GlobalData09` — P09's scalar data `𝖱`, `G` with the six integrability conditions, the
  integrated energy inequality (E), the **pre-absorption** forcing bound and the trace bound (T).

## What is *pinned* rather than assumed

`fcoeff` and `rhohat` are **not** free fields. P13 states its conclusion at
`Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T` and `Volterra.Resolvent.Nb P T rho`, so the
energy side's coefficient family is pinned to `GlobalData13.A` and the density side's to
`GlobalData13.rho`. Without that pinning the two improvement steps would be about two different
solutions and would not compose.

`dotlam` and `D` are pinned as well, at `fun t => -deriv (lam P) t` and `dissD P fcoeff`. That
is the substitution `EnergyScalars`' own docstring says P09 must eventually support, and it buys
three things: `EnergyScalars.dlnn` from `deriv_lam_nonpos`, `Dnn` from `dissD_nonneg`, and the
`Diss_ε` identification `diss_eps_sq_eq_setIntegral` as a *theorem* rather than a hypothesis.

## What was a field in the blueprint and is derived here

* `bddE` — `EnergyScalars`' `BddAbove (E '' Icc 0 T)`, and P13's own H37, are the *same*
  hypothesis at the pinned `fcoeff`; both come from `continuousOn_enerFun` through
  `RunningSup.bddAbove_image_Icc`. One hypothesis, two packets, zero fields.
* `(Λ)`, `hLambda : c_λ⟨t⟩^{-2} ≤ -λ̇(t)` — the blueprint carried this as a field and gate G-E
  recorded that it is **false at `t = 0`** under P01's closed-form radius. The `DEC-10` Slice B
  packet replaced that radius by the tail integral `λ†`, and (Λ) is now the landed
  `neg_deriv_lam_ge` with `c_λ = a·δ`. The field is deleted, and `c_λ` is pinned at `P.a * P.delta`
  wherever the absorption is used.
* P13's H25 `Nb P T ρ ≠ ⊤` and the finiteness `Rho_ε` continuity needs are, after the packet's
  repair R2 re-indexed `Rho_eps` to the punctured lattice, the *same* hypothesis: one field
  `hfinRho`, three consumers (`Nb_ne_top`, `continuousOn_Rho_eps`, `monotoneOn_Rho_eps`).
* Measurability of the `Rho_ε` time-density is derived from per-mode measurability of `ρ̂_ε`
  (`measurable_rhoIntegrand`), rather than assumed.

## Interval and regime

Every pointwise field is stated on the forward half-line `Set.Ici 0` and every horizon-indexed
field for all `0 ≤ T` (`0 < T` where P13's own signature asks for it). Constants are bound
*outside* the data, as structure parameters, so they are uniform in everything the structure
quantifies.
-/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## The P13 half — `Density.density_improvement_toReal`'s standing hypotheses -/

/-- **The standing hypotheses of `thm:P13-main`**, transcribed field by field from the landed
`Density.density_improvement_toReal`.

Everything from that signature is here **except** the four things P14 supplies itself:
`1 ≤ K_Ener` (item `one_le_KEner`), the smallness `eq:P13-eps0` (item `epsStar`),
`SmallData … ε₀` (which mentions `ε₀` and so travels with the headline's `∀ ε₀` binder), and
`eq:P13-Enerboot` (which is admissibility, i.e. what the closure supplies).

Two further hypotheses are *derived* rather than carried: P13's `hbddE` (H37) is
`EnergyScalars`' `bddE` at the pinned coefficient family, and P13's `hfin` (H25) is the
finiteness field `hfinRho` below.

⚠️ P13's own proof calls the moment family `fin` and the finiteness hypothesis `hfin`; the two
are unrelated. The names are kept as they are landed. -/
structure GlobalData13 (P : LDParameters d) (C_R gamma C_W C_W' : ℝ) where
  /-- The regularization parameter `ε` of §`sec:P14-conv`. -/
  eps : ℝ
  /-- The initial-datum Gevrey budget `G₀` of P13's `hG0`. -/
  G0 : ℝ
  /-- The sup bound `M` on the background profile. -/
  Mbd : ℝ
  /-- The interaction potential's Fourier coefficients. -/
  W : LatticeVec d → ℂ
  /-- The background profile's velocity Fourier transform. -/
  f0hat : EuclideanSpace ℝ (Fin d) → ℂ
  /-- Its gradient. -/
  gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ
  /-- The Volterra resolvent. -/
  Res : ℝ → LatticeVec d → ℂ
  /-- The density coefficients `ρ̂_ε`. -/
  rho : ℝ → LatticeVec d → ℂ
  /-- The source `H` of the Volterra equation. -/
  H : ℝ → LatticeVec d → ℂ
  /-- Its initial-data piece. -/
  Hin : ℝ → LatticeVec d → ℂ
  /-- Its high-low reaction piece. -/
  THLf : ℝ → LatticeVec d → ℂ
  /-- Its nonlinear piece. -/
  Tnlf : ℝ → LatticeVec d → ℂ
  /-- Its kernel-defect piece. -/
  Hdeff : ℝ → LatticeVec d → ℂ
  /-- The initial velocity-moment family `f_{ε,in}`. -/
  fin : (Fin d → ℕ) → MixedCoeffField d d
  /-- The solution's velocity-moment family `t ↦ v^α f_ε(t)`. -/
  A : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- `ε > 0` (P13 H1). -/
  heps_pos : 0 < eps
  /-- `ε ≤ ε₁` (P13 H2). -/
  heps_le : eps ≤ Density.eps1 P C_R gamma C_W' G0
  /-- The `C_W` decay of the potential (P13 H6). -/
  hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W
  /-- The `C_W'` decay of the potential (P13 H7). -/
  hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ)
  /-- `gradf0hat` is the Fréchet derivative of `f0hat` (P13 H8). -/
  hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ
  /-- The Gevrey budget of the background profile (P13 H9). -/
  hG0bd : ∀ ζ : EuclideanSpace ℝ (Fin d),
    Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0
  /-- Measurability of the background profile (P13 H10). -/
  hf0meas : Measurable f0hat
  /-- The sup bound on the background profile (P13 H11). -/
  hf0bd : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ Mbd
  /-- `ass:P10-resolvent`(i), the resolvent decay (P13 H12). -/
  hres : Volterra.Resolvent.ResDecay Res C_R gamma
  /-- Per-mode measurability of the resolvent (P13 H13). -/
  hRmeas : ∀ k : LatticeVec d, Measurable fun t => Res t k
  /-- `ass:P10-resolvent`(ii), the resolvent identity (P13 H14). -/
  hid : Volterra.Resolvent.ResIdent (Density.Kern W f0hat) Res
  /-- Per-mode measurability of `ρ̂_ε` (P13 H15). -/
  hrhomeas : ∀ k : LatticeVec d, Measurable fun t => rho t k
  /-- Per-mode measurability of `H` (P13 H16). -/
  hHmeas : ∀ k : LatticeVec d, Measurable fun t => H t k
  /-- Per-mode measurability of `H_in` (P13 H17). -/
  hHinmeas : ∀ k : LatticeVec d, Measurable fun t => Hin t k
  /-- Per-mode measurability of `T_HL` (P13 H18). -/
  hTHLmeas : ∀ k : LatticeVec d, Measurable fun t => THLf t k
  /-- Per-mode measurability of `T_nl` (P13 H19). -/
  hTnlmeas : ∀ k : LatticeVec d, Measurable fun t => Tnlf t k
  /-- Per-mode measurability of `H_def` (P13 H20). -/
  hHdefmeas : ∀ k : LatticeVec d, Measurable fun t => Hdeff t k
  /-- Time-integrability of `ρ̂_ε` on each finite window (P13 H21). -/
  hrhoint : ∀ T : ℝ, 0 < T →
    ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T)
  /-- Time-integrability of `H` on each finite window (P13 H22). -/
  hHint : ∀ T : ℝ, 0 < T →
    ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T)
  /-- The Volterra equation, a.e. on each finite window (P13 H23). -/
  hvolt : ∀ T : ℝ, 0 < T → ∀ k : LatticeVec d, k ≠ 0 →
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + ∫ tau in Set.Ioc (0 : ℝ) t, Density.Kern W f0hat (t - tau) k * rho tau k
  /-- The four-way split of the source (P13 H24). -/
  hHsplit : ∀ (t : ℝ) (k : LatticeVec d), H t k = Hin t k + THLf t k + Tnlf t k + Hdeff t k
  /-- **P13 H25, and the finiteness that `Rho_ε`'s continuity needs**, in the `lintegral` form.
  After the packet's repair R2 re-indexed `Rho_eps` to the punctured lattice these are the same
  hypothesis; `Nb_ne_top` below recovers P13's own shape. -/
  hfinRho : ∀ T : ℝ, 0 ≤ T → (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P rho t) ≠ ⊤
  /-- **The datum radius the three analytic initial-datum fields are asserted at** (R11 Part A).

  P13 states H28/H29/H31 at the full Gevrey radius `λ₁`; that reading is `lamin = P.lam1` and is
  what `LandauDamping.Limit.globalData13_of_solution` produces from an `InitialClass`. The radius
  is a **field** rather than a parameter because the datum class it is read off
  (`Limit.InitialClassAt`) is only *derivable* from `MomentData`/`GevData` at a radius strictly
  below `λ₁` (`Limit.initialClass_of_momentGev`), and no consumer of these three fields inspects
  the radius beyond the two side conditions below. -/
  lamin : ℝ
  /-- The datum radius dominates the solution window's initial radius. -/
  hlaminlo : lam P 0 ≤ lamin
  /-- The datum radius is at most the full Gevrey radius `λ₁`, so the `λ₁`-typed `SmallData`
  budget dominates the requirement at `lamin`. -/
  hlaminhi : lamin ≤ P.lam1
  /-- The initial family is a velocity-moment family (P13 H27). -/
  hvelin : IsVelocityMomentFamily fin
  /-- `S3` regularity of the weighted initial family (P13 H28). -/
  hregin : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
    ((sobolevGevreyWeight (P.sigma + P.b + 5) lamin P.s k (xToEuclidean ζ) : ℝ) : ℂ)
      * fin 0 k (xToEuclidean ζ))
  /-- `L²` integrability of the weighted initial moments (P13 H29). -/
  hL2in : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
    (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + P.b + 5) lamin P.s k ξ * ‖fin α k ξ‖) ^ 2)
  /-- Integrability of the heat-kernel convolution against the initial family (P13 H30). -/
  hintin : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps (η - ξ) * ‖fin 0 k ξ‖)
      volume
  /-- Boundedness of the weighted initial family (P13 H31). -/
  hbddin : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
    sobolevGevreyWeight (P.sigma + P.b + 5) lamin P.s k ξ * ‖fin 0 k ξ‖))
  /-- The defining formula for `H_in` (P13 H32). -/
  hHinf : ∀ (t : ℝ) (k : LatticeVec d), Hin t k
    = ∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t • latticeToEuclidean k - ξ) : ℂ) * (Pieps eps k : ℂ) * fin 0 k ξ
  /-- The solution's family is a velocity-moment family at each nonnegative time (P13 H33). -/
  hvel : ∀ tau ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (A tau)
  /-- `S3` regularity of the weighted solution family (P13 H34). -/
  hreg : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * A tau 0 k (xToEuclidean ζ))
  /-- `L²` integrability of the weighted solution moments (P13 H35). -/
  hL2 : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ (k : LatticeVec d),
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2)
  /-- Finiteness of the surrogate functional at each nonnegative time (P13 H36). -/
  hfinA : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
      (mixedCoeffUncurry (A tau α)) ≠ ⊤
  /-- Measurability of the `V`-sum (P13 H38). -/
  hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Density.Vsum P (fun t => A t 0) rho tau k
  /-- The defining formula for `T_nl` (P13 H39). -/
  hTnlf_eq : ∀ (t' : ℝ) (k' : LatticeVec d), Tnlf t' k'
    = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
          * ((Pieps eps k' * sepsSymbol eps k' xi : ℝ) : ℂ)
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ Density.HLregion k' l.1 tau p}
                  (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                * Density.cdot ((Complex.I : ℂ) • Density.cvec
                    (xi - tau • latticeToEuclidean k'))
                    (fieldSymbol W (rho tau) l.1)
                * ((sepsSymbol eps (k' - l.1)
                    (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)
  /-- The defining formula for `H_def` (P13 H40). -/
  hHdeff_eq : ∀ (t : ℝ) (k : LatticeVec d), Hdeff t k
    = ∫ tau in Set.Ioc (0 : ℝ) t,
        (Density.Kflat eps W f0hat (t - tau) k - Density.Kern W f0hat (t - tau) k) * rho tau k
  /-- The defining formula for `T_HL` (P13 H41). -/
  hTHLf_eq : ∀ (t' : ℝ) (k' : LatticeVec d), THLf t' k'
    = Density.THL P eps W rho (fun tau => A tau 0)
        (fun k'' xi => ((Pieps eps k'' * sepsSymbol eps k'' xi : ℝ) : ℂ)) t' k'
  /-- **`f_ε(0) = f_{ε,in}` on the admissible multi-indices** — the identification
  `lem:P01-initial` needs, register entry `D-4`. It is not definitional here, exactly as in the
  landed `initial_bounds`. -/
  hinit : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    mixedCoeffUncurry (A 0 α) = mixedCoeffUncurry (fin α)

/-- **The pinned energy-side coefficient family.** P13 states its conclusion at
`Ener_eps P (fun t α => mixedCoeffUncurry (A t α))`, so P14's `fcoeff` *is* that family, not a
free input. -/
noncomputable def GlobalData13.fcoeff {P : LDParameters d} {C_R gamma C_W C_W' : ℝ}
    (GD : GlobalData13 P C_R gamma C_W C_W') :
    ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ :=
  fun t α => mixedCoeffUncurry (GD.A t α)

/-- **The pinned initial coefficient family**, in the shape `SmallData` and `initial_bounds`
consume. -/
noncomputable def GlobalData13.fincoeff {P : LDParameters d} {C_R gamma C_W C_W' : ℝ}
    (GD : GlobalData13 P C_R gamma C_W C_W') : (Fin d → ℕ) → CoeffIndex d d → ℂ :=
  fun α => mixedCoeffUncurry (GD.fin α)

/-! ## The continuity half — `lem:P14-pointwise-cont`'s modulus data -/

/-- **The modulus-of-continuity data of `lem:P14-pointwise-cont`.**

`Ener_ε`'s coefficient family is an abstract input with no function space attached, so nothing in
this repository proves that it varies continuously. `hmod` is the modulus of continuity itself
(`LandauDamping.EnerModulus`, `Gevrey/BootstrapContinuity/Modulus.lean`): for every base point of
the forward half-line, the `𝖡`-surrogate norm of the increment tends to `0`. Reading
`continuousOn_gevreyNormB_curve`'s proof shows that this — one `Tendsto` per base point and
multi-index — is *exactly* what the three consumers use, so it is the weakest possible bundle
hypothesis and hence the easiest for a later packet to discharge from a solution.

**What is owed is a proof of `hmod`, not a function space.** The superseded form of this bundle
carried an `X_*`-curve triple `(x, hxcont, hdiff)` in the carrier
`Lp ℂ 2 (RegularizedVP.muXast d M_x)`, together with the parameters `M_x`, `r_*`, `s_*`; that
triple was consumed at exactly one place, in one proof, to build one `Tendsto`, so the `X_*`
carrier was never load-bearing in this bundle. It is retained as the landed *sufficient* condition
`enerModulus_of_xast_curve` (`Gevrey/GlobalClosure/EnerModulus.lean`), beside the fixed-radius
Gevrey route `enerModulus_of_gevrey_continuity`, so `Gevrey/XastBridge/` keeps a live consumer.
Register entry `DEC-P19-ener-modulus`.

Interval/regime: the forward half-line `Set.Ici 0` throughout, matching
`continuousOn_gevreyNormB_curve`. -/
structure GlobalDataEner (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) where
  /-- The modulus of continuity of the coefficient family in the `𝖡`-surrogate norm. -/
  hmod : EnerModulus P fcoeff (Nat.floor P.m)
  /-- Measurability of each coefficient field. -/
  hmeas : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    AEStronglyMeasurable (fcoeff t α) (coeffMeasure d d)
  /-- Finiteness of each coefficient field against the `t = 0` weight. -/
  hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) (fcoeff t α) ≠ ⊤

/-! ## The P09 half — the scalar data of `thm:P09-master` -/

/-- **P09's standing scalar data**, over the pinned coefficient family.

`R` is the source's `𝖱` and `G` is `τ ↦ |Λ(τ)| + |𝒩(τ)|`. `𝖤`, `𝖰`, `𝖣` and `−λ̇` are **not**
fields: they are pinned at `EnergyBootstrap.enerFun P fcoeff`, `enerSqFun P fcoeff`,
`dissD P fcoeff` and `fun t => -deriv (lam P) t`.

`forcingPre` is the forcing bound **before** the absorption (D) is applied — the sum of P07's
background estimate and P08's nonlinear estimate, with P08's dissipation term still on the right.
Carrying the pre-absorption form is what makes the absorption a *theorem* here
(`forcing_of_absorption`) rather than a free assumption, which the source explicitly forbids.

`hLambda`, the lower bound (Λ), is **not** a field: it is the landed `neg_deriv_lam_ge` with
`c_λ = a·δ`. Under P01's closed-form Gevrey radius it was false at `t = 0` (gate G-E, register
entry `DEC-10`); the `DEC-10` Slice B packet replaced that radius by the tail integral `λ†`, and
the bound is now a theorem.

Interval/regime: pointwise fields on `Set.Ici 0`, horizon-indexed fields for every `0 ≤ T`. -/
structure GlobalData09 (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (rhohat : ℝ → LatticeVec d → ℂ)
    (Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ) where
  /-- The source's `𝖱`, the density trace. -/
  R : ℝ → ℝ
  /-- The source's `|Λ| + |𝒩|`, the forcing. -/
  G : ℝ → ℝ
  /-- P07's constant is nonnegative. -/
  hCstar : 0 ≤ Cstar
  /-- P08's first constant is nonnegative. -/
  hCsharp : 0 ≤ Csharp
  /-- P08's absorption constant is nonnegative. -/
  hCflat : 0 ≤ Cflat
  /-- P08's trace constant is nonnegative. -/
  hCT : 0 ≤ CT
  /-- `κ ≥ 4` (`rem:P09-kappa`; P01's `σ > b + d + 10` and `b > 6` give `κ > 15`). -/
  hkap : 4 ≤ kap
  /-- `𝖱 ≥ 0` on the forward half-line. -/
  Rnn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R t
  /-- `ass:P09-M`: `⟨τ⟩𝖱` is integrable on every finite window. -/
  intI1 : ∀ T : ℝ, 0 ≤ T → IntegrableOn (fun τ => jbr τ * R τ) (Set.Ioc 0 T) volume
  /-- `ass:P09-M`: `⟨τ⟩²𝖱` is integrable on every finite window. -/
  intI2 : ∀ T : ℝ, 0 ≤ T → IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ) (Set.Ioc 0 T) volume
  /-- `ass:P09-M`: the dissipation is integrable on every finite window. -/
  intD : ∀ T : ℝ, 0 ≤ T →
    IntegrableOn (fun τ => (-deriv (lam P) τ) * dissD P fcoeff τ) (Set.Ioc 0 T) volume
  /-- Integrability of the background forcing integrand. -/
  intER : ∀ T : ℝ, 0 ≤ T →
    IntegrableOn (fun τ => jbr τ * R τ * EnergyBootstrap.enerFun P fcoeff τ)
      (Set.Ioc 0 T) volume
  /-- Integrability of the nonlinear forcing integrand. -/
  intQR : ∀ T : ℝ, 0 ≤ T →
    IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ * EnergyBootstrap.enerSqFun P fcoeff τ)
      (Set.Ioc 0 T) volume
  /-- Integrability of the forcing itself. -/
  intG : ∀ T : ℝ, 0 ≤ T → IntegrableOn G (Set.Ioc 0 T) volume
  /-- **(E)**, `eq:P09-E`: the integrated energy inequality. -/
  energy : ∀ t ∈ Set.Ici (0 : ℝ),
    EnergyBootstrap.enerSqFun P fcoeff t
        + 2 * (∫ τ in Set.Ioc 0 t, (-deriv (lam P) τ) * dissD P fcoeff τ)
      ≤ EnergyBootstrap.enerSqFun P fcoeff 0 + 2 * ∫ τ in Set.Ioc 0 t, G τ
  /-- **`eq:P09-pointwise`, before absorption**: P07's background estimate plus P08's nonlinear
  estimate, with P08's dissipation term `C_♭λ⟨t⟩^{2−κ}𝖱𝖣` still on the right. -/
  forcingPre : ∀ t ∈ Set.Ici (0 : ℝ),
    2 * G t ≤ 2 * Cstar * jbr t * R t * EnergyBootstrap.enerFun P fcoeff t
      + 2 * Csharp * jbr t ^ (2 : ℝ) * R t * EnergyBootstrap.enerSqFun P fcoeff t
      + 2 * (Cflat * lam P t * jbr t ^ (2 - kap) * R t) * dissD P fcoeff t
  /-- **(T)**, P08's trace bound `𝖱(t) ≤ C_T𝖤(t)`. -/
  hTr : ∀ t ∈ Set.Ici (0 : ℝ), R t ≤ CT * EnergyBootstrap.enerFun P fcoeff t
  /-- `eq:P09-Ibounds`, first weight: `∫₀^T⟨τ⟩𝖱 ≤ C_{b,1}ρ_ε(T)`. -/
  hI1 : ∀ T : ℝ, 0 ≤ T →
    (∫ τ in Set.Ioc 0 T, jbr τ * R τ) ≤ Cb1 * Rho_eps P rhohat T
  /-- `eq:P09-Ibounds`, second weight: `∫₀^T⟨τ⟩²𝖱 ≤ C_{b,2}ρ_ε(T)`. -/
  hI2 : ∀ T : ℝ, 0 ≤ T →
    (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ Cb2 * Rho_eps P rhohat T

/-! ## The bundle -/

/-- **`GlobalData` — the whole standing input of `thm:P14-main`.**

Three halves, sharing the regularization `ε`, the solution's moment family `A` and its density
`ρ̂_ε`: the energy side's coefficient family and the density side's mode family are *pinned* to
the P13 block's own `A` and `rho`, which is what makes the two improvement steps compose. -/
structure GlobalData (P : LDParameters d)
    (C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ) where
  /-- P13's standing hypotheses. -/
  data13 : GlobalData13 P C_R gamma C_W C_W'
  /-- The modulus-of-continuity data, at the pinned coefficient family. -/
  dataE : GlobalDataEner P data13.fcoeff
  /-- P09's scalar data, at the pinned coefficient family and density. -/
  data09 : GlobalData09 P data13.fcoeff data13.rho Cstar Csharp Cflat CT kap Cb1 Cb2

variable {P : LDParameters d}
variable {C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}

/-- The pinned energy-side coefficient family of the bundle. -/
noncomputable def GlobalData.fcoeff
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2) :
    ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ := GD.data13.fcoeff

/-- The pinned density-side mode family of the bundle. -/
def GlobalData.rhohat
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2) :
    ℝ → LatticeVec d → ℂ := GD.data13.rho

/-- The pinned initial coefficient family of the bundle. -/
noncomputable def GlobalData.fincoeff
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2) :
    (Fin d → ℕ) → CoeffIndex d d → ℂ := GD.data13.fincoeff

/-! ### Unfolding the three pinned families

The `data09` and `dataE` halves are *typed* at `data13.fcoeff` and `data13.rho`, so their fields
mention those spellings while statements are written at the shorter `GD.fcoeff` / `GD.rhohat`.
The two are definitionally equal, but `linarith`/`ring_nf` normalize syntactically and would treat
them as distinct atoms; these three `rfl` lemmas are what a proof rewrites with to put both in the
same spelling. -/

/-- `GD.fcoeff` unfolds to the P13 half's pinned coefficient family. -/
theorem GlobalData.fcoeff_eq
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2) :
    GD.fcoeff = GD.data13.fcoeff := rfl

/-- `GD.rhohat` unfolds to the P13 half's density coefficients. -/
theorem GlobalData.rhohat_eq
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2) :
    GD.rhohat = GD.data13.rho := rfl

/-- `GD.fincoeff` unfolds to the P13 half's pinned initial family. -/
theorem GlobalData.fincoeff_eq
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2) :
    GD.fincoeff = GD.data13.fincoeff := rfl

end LandauDamping
