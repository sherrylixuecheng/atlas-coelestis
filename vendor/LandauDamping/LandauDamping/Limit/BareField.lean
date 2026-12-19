import LandauDamping.Base.FieldTrace.Field

/-!
# The regularizer-free field, and the three bridges

`lem:P15-field` — the packet's central new estimate — is stated for an **arbitrary** coefficient
field `u`, not for `J_ε f_ε`. `cor:P15-field-appl` then reads it off twice: once "with
`u := J_ε f_ε(t)`" (the background application) and once at a difference of two regularizations.
For that to be a *composition* rather than a re-derivation, the trace/field/pullback triple has to
exist in a form that does not mention `ε` at all.

That is what this module supplies. `bareTrace`, `bareFieldCoeff`, `bareField` and
`barePullbackField` are the landed `densityTrace`/`fieldCoeff`/`field`/`pullbackField` with the
regularizer argument removed, and the four bridges

    densityTrace ε a t      = bareTrace (Jeps ε a) t
    fieldCoeff ε W a t      = bareFieldCoeff W (Jeps ε a) t
    field ε W a t           = bareField W (Jeps ε a) t
    pullbackField ε W a t   = barePullbackField W (Jeps ε a) t

are all `rfl`: the landed definitions apply the regularizer to the datum and nothing else. Every
Layer F/G statement of the packet is then stated at the bare objects and specializes to the
regularized ones for free.

## Why the zero mode may be ignored

`bareFieldCoeff W b t 0 = 0` identically, because of the `k_j` factor in the symbol. The mode sums
of `lem:P15-field` are therefore the same over the full lattice and over the punctured lattice
`{k ≠ 0}`, which is why the estimate may hypothesize `‖W(k)‖ ≤ C_W|k|^{-(1+γ_W)}` only away from
the origin and still bound the *full* sum. `bareFieldCoeff_zero` records this.

## Interval and regime

No hypotheses at all: these are definitions plus `rfl` bridges, valid for every `d`, every `t`,
every kernel symbol `W` and every coefficient field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry PeriodicBox PeriodicSynthesis

variable {d : ℕ}

/-! ## The regularizer-free objects -/

/-- **The bare density trace** `b ↦ b(k, tk)` — `densityTrace` with the regularizer stripped. -/
noncomputable def bareTrace (b : MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) : ℂ :=
  b k (t • latticeToEuclidean k)

/-- **The bare field coefficient** `Ê[b](t,k)_j = −i k_j Ŵ(k) b(k, tk)`. -/
noncomputable def bareFieldCoeff (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) : Fin d → ℂ :=
  fun j => -Complex.I * (k j : ℂ) * W k * bareTrace b t k

/-- **The bare field** `E[b](t,x) = ∑_k Ê[b](t,k)e^{ik·x}`, componentwise. -/
noncomputable def bareField (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (x : X d) : Fin d → ℂ :=
  fun j => inverseFourierSeries (fun k => bareFieldCoeff W b t k j) x

/-- **The bare free-transport pullback** `𝓕[b](t,z,v) = E[b](t, z + t·v)`. -/
noncomputable def barePullbackField (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (z v : X d) : Fin d → ℂ :=
  bareField W b t (z + t • v)

/-! ## The four bridges — all `rfl` -/

theorem densityTrace_eq_bareTrace (ε : ℝ) (a : MixedCoeffField d d) (t : ℝ) :
    densityTrace ε a t = bareTrace (Jeps ε a) t := rfl

theorem fieldCoeff_eq_bareFieldCoeff (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) :
    fieldCoeff ε W a t = bareFieldCoeff W (Jeps ε a) t := rfl

theorem field_eq_bareField (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) :
    field ε W a t = bareField W (Jeps ε a) t := rfl

theorem pullbackField_eq_barePullbackField (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) :
    pullbackField ε W a t = barePullbackField W (Jeps ε a) t := rfl

/-! ## Elementary structure -/

@[simp]
theorem bareFieldCoeff_zero (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ) :
    bareFieldCoeff W b t 0 = 0 := by
  funext j
  simp [bareFieldCoeff]

/-- The modulus of a bare field coefficient, factored: `‖Ê(k)_j‖ = |k_j|·‖Ŵ(k)‖·‖b(k,tk)‖`. -/
theorem norm_bareFieldCoeff (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) (j : Fin d) :
    ‖bareFieldCoeff W b t k j‖ = |(k j : ℝ)| * ‖W k‖ * ‖bareTrace b t k‖ := by
  rw [bareFieldCoeff]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [show (((k j : ℤ) : ℂ)) = ((k j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs]

theorem barePullbackField_apply (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (z v : X d) :
    barePullbackField W b t z v = bareField W b t (z + t • v) := rfl

end Limit

end LandauDamping
