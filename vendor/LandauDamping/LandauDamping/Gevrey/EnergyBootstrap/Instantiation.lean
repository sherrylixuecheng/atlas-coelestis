import LandauDamping.Gevrey.EnergyBootstrap.Scalars
import LandauDamping.Gevrey.EnergyBootstrap.Improvement

/-!
# Instantiating `EnergyScalars` at P01's coefficient-side bootstrap quantities

`EnergyBootstrap/Master.lean` is stated over abstract scalars. This module carries out the one
instantiation P09 actually cares about: `𝖤` and `𝖰` at the **coefficient carrier**, where `𝖤` is
literally what `Ener_eps` takes the supremum of, so that

    Ener_eps P fcoeff T = sSup (enerFun P fcoeff '' Set.Icc 0 T)     by `rfl` .

Four fields of `EnergyScalars` are then discharged outright — `Enn`, `Qnn`, and both halves of
`lem:P09-QE` (`Scalars.lean`) — and the rest are exactly the hypotheses (E), (M) and the sign
clauses, which is what the source hypothesizes too.

## What this does *not* do

It does **not** bridge the `𝖤`/`𝖰` carrier seam. P07's landed `sum_abs_inner_background_le` lives
on this (`gevreyNormB`/`weightedCoeffSq`) carrier, while P08's landed
`nonlinear_commutator_estimate` lives on the `mixedL2`/`CylinderL2` one; supplying the `energy`
and `forcing` fields from *both* landed estimates needs a bridge that neither repository has.
Register entry `MATH-P09-carrier-seam`. The same entry carries the `ℝ≥0∞ ↔ ℝ` bridge that would
identify `Rho_eps`/`Diss_eps` with the Bochner integrals appearing in `energy_improvement` and
`dissipation_bound`.

So the hypotheses of `EnergyScalars_of_bootstrapQuantities` are genuine obligations, not
formalities — but the *shape* of the obligation is now pinned, and the algebra above it is proved.
-/

namespace LandauDamping.EnergyBootstrap

open CylinderFourier MeasureTheory MultiIndex

variable {d : ℕ}

/-- **`eq:P09-Efun` at the coefficient carrier** — `𝖤(t) = ∑_{|α| ≤ ⌊m⌋₊} ‖𝖡 v^α f_ε(t)‖`, with
the `L²` norms replaced by their `gevreyNormB` surrogates.

This is precisely the function `Ener_eps` takes the supremum of, so
`Ener_eps_eq_sSup_enerFun` is `rfl`. -/
noncomputable def enerFun (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α)

/-- **`eq:P09-Qfun` at the coefficient carrier** — `𝖰(t) = ∑_{|α| ≤ ⌊m⌋₊} ‖𝖡 v^α f_ε(t)‖²`, the
*sum of squares* the energy identity controls, as opposed to `enerFun`'s *sum of norms*. -/
noncomputable def enerSqFun (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α) ^ 2

/-- `Ener_ε(T)` **is** the supremum of `enerFun` over `[0,T]`, definitionally. This is the whole
point of stating the master theorem over an abstract `E`: the P01 quantity is reached by
instantiation, not by redefinition. -/
theorem Ener_eps_eq_sSup_enerFun (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) :
    Ener_eps P fcoeff T = sSup (enerFun P fcoeff '' Set.Icc 0 T) := rfl

/-- `𝖤(t) ≥ 0` — a finite sum of `Real.sqrt`s. -/
theorem enerFun_nonneg (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : 0 ≤ enerFun P fcoeff t :=
  Finset.sum_nonneg fun α _ => gevreyNormB_nonneg P t (fcoeff t α)

/-- `𝖰(t) ≥ 0` — a finite sum of squares. -/
theorem enerSqFun_nonneg (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : 0 ≤ enerSqFun P fcoeff t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **`EnergyScalars` at P01's coefficient-side bootstrap quantities.**

`Enn`, `Qnn` and both halves of `lem:P09-QE` are discharged from `Scalars.lean`; `hNm` is
`one_le_Nm_cast`. Everything else is passed through, because it is what the source hypothesizes:
(E), (M), and the sign clauses of `ass:P09-SR`.

`Nm` is instantiated at `(Nonlinear.Nm d ⌊P.m⌋₊ : ℝ)`, i.e. at the **cardinality** of the
multi-index set and nothing more — `MATH-P08-Nmchoose` stays avoided. -/
theorem EnergyScalars_of_bootstrapQuantities (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) {T Cstar Csharp : ℝ}
    {D R G dotlam : ℝ → ℝ}
    (hT : 0 ≤ T) (hCstar : 0 ≤ Cstar) (hCsharp : 0 ≤ Csharp)
    (Dnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ D t) (Rnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (dlnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ dotlam t)
    (intI1 : IntegrableOn (fun τ => jbr τ * R τ) (Set.Ioc 0 T) volume)
    (intI2 : IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ) (Set.Ioc 0 T) volume)
    (intD : IntegrableOn (fun τ => dotlam τ * D τ) (Set.Ioc 0 T) volume)
    (intER : IntegrableOn (fun τ => jbr τ * R τ * enerFun P fcoeff τ) (Set.Ioc 0 T) volume)
    (intQR : IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ * enerSqFun P fcoeff τ)
      (Set.Ioc 0 T) volume)
    (intG : IntegrableOn G (Set.Ioc 0 T) volume)
    (bddE : BddAbove (enerFun P fcoeff '' Set.Icc 0 T))
    (energy : ∀ t ∈ Set.Icc 0 T,
      enerSqFun P fcoeff t + 2 * (∫ τ in Set.Ioc 0 t, dotlam τ * D τ)
        ≤ enerSqFun P fcoeff 0 + 2 * ∫ τ in Set.Ioc 0 t, G τ)
    (forcing : ∀ t ∈ Set.Icc 0 T,
      2 * G t ≤ 2 * Cstar * jbr t * R t * enerFun P fcoeff t
        + 2 * Csharp * jbr t ^ (2 : ℝ) * R t * enerSqFun P fcoeff t + dotlam t * D t) :
    EnergyScalars T (Nonlinear.Nm d (Nat.floor P.m) : ℝ) Cstar Csharp
      (enerFun P fcoeff) (enerSqFun P fcoeff) D R G dotlam where
  hT := hT
  hNm := one_le_Nm_cast d (Nat.floor P.m)
  hCstar := hCstar
  hCsharp := hCsharp
  Enn := fun t _ => enerFun_nonneg P fcoeff t
  Qnn := fun t _ => enerSqFun_nonneg P fcoeff t
  Dnn := Dnn
  Rnn := Rnn
  dlnn := dlnn
  QE := fun t _ => sum_gevreyNormB_sq_le P t (fcoeff t)
  EQ := fun t _ => sq_sum_gevreyNormB_le P t (fcoeff t)
  intI1 := intI1
  intI2 := intI2
  intD := intD
  intER := intER
  intQR := intQR
  intG := intG
  bddE := bddE
  energy := energy
  forcing := forcing

/-- **`eq:P09-master` read off at `Ener_ε`.** The specialization the whole abstract layer exists
to produce: under the smallness `eq:P09-small2`,

    Ener_ε(T) ≤ 2√(N_m)·𝖤(0) + 4N_mC_⋆∫₀^T⟨τ⟩𝖱 .

The left-hand side is `Ener_eps P fcoeff T` on the nose — `Ener_eps_eq_sSup_enerFun` is `rfl` — so
nothing is transported. -/
theorem Ener_eps_le_of_energyScalars (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) {T Cstar Csharp : ℝ}
    {D R G dotlam : ℝ → ℝ}
    (hS : EnergyScalars T (Nonlinear.Nm d (Nat.floor P.m) : ℝ) Cstar Csharp
      (enerFun P fcoeff) (enerSqFun P fcoeff) D R G dotlam)
    (hsmall : 4 * (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * Csharp
      * (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ 1) :
    Ener_eps P fcoeff T
      ≤ 2 * Real.sqrt (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * enerFun P fcoeff 0
        + 4 * (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * Cstar
          * ∫ τ in Set.Ioc 0 T, jbr τ * R τ := by
  rw [Ener_eps_eq_sSup_enerFun]
  exact hS.sup_le hsmall

end LandauDamping.EnergyBootstrap
