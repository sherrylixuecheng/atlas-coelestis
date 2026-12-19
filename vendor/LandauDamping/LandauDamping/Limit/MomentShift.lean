import LandauDamping.Parameters

/-!
# The one-extra-velocity-moment parameter shift

`Limit.extraMomentParameters P` is `P` with its velocity-moment budget replaced by
`⌊P.m⌋ + 1` and **nothing else changed**.  Every analytic field of `LDParameters` — `s`, `sstar`,
`sigma`, `b`, `lam1`, `lamInf`, `lam2`, `a`, `delta` — is carried across untouched, so every
quantity built from those fields alone is *definitionally* unchanged:
`lam`, `sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s`, `gevreyNormB`.  The only thing that moves
is the finite index set `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`.

## Why this exists

`Limit.Jeps_sub_xlow_le_of_extra_moment` (`Limit/RegCauchy/Rem.lean`) already used exactly this
device *privately*, to run a landed retained-range estimate one moment higher and read its
conclusion back at the original `P`.  The same device answers a second, structural question that
`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass` calls obstruction (2),
"one velocity moment short":

> `Limit.exists_regProfileSolution_globalData13_unconditional`'s Gevrey clauses live on
> `multiIndexLeDeg d ⌊P.m⌋`, but `Limit.RegClass.hL2Top`, `hfinTop` and `henerTop` ask for
> `multiIndexLeDeg d (⌊P.m⌋ + 1)`.

That gap is an **indexing artefact of where the construction was instantiated**, not a missing
estimate: the underlying glue theorem
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional` states its Gevrey
clauses at an *arbitrary* `Pp : LDParameters d` carrying `Limit.GevData d Pp Gf0 Gin f0 f_in`, and
the moment budget is the only thing those clauses read off `Pp` beyond the weight.  Instantiating
at `extraMomentParameters P` therefore yields the same three clauses one moment higher, at the
**same** weight and at the **same** constructed solution.  See
`Limit.exists_regProfileSolution_globalData13_extraMoment`.

## What it costs

One hypothesis, and it is a hypothesis about the *data* rather than about the solution:
`Limit.GevData d (extraMomentParameters P) Gf0 Gin f0 f_in`, i.e. the equilibrium's and the datum's
Gevrey envelopes through `|α| ≤ ⌊P.m⌋ + 1` instead of `|α| ≤ ⌊P.m⌋`.  Nothing about `f_ε` is
strengthened.

Interval and regime: every `d`, every `P`.  No estimate is proved here; the module is definitional
plus the four transfer equations.
-/

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-- **`P` with one additional velocity moment.**  Only the field `m` moves, and it moves to the
natural number `⌊P.m⌋ + 1`; `hm` survives because `P.m < ⌊P.m⌋ + 1`. -/
def extraMomentParameters (P : LDParameters d) : LDParameters d :=
  { P with
    m := (Nat.floor P.m + 1 : ℕ)
    hm := P.hm.trans (by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one P.m) }

/-- The shifted budget, unfolded.  Deliberately **not** `@[simp]`: rewriting `.m` to the cast races
`floor_extraMomentParameters`, and it is the floor that every consumer wants. -/
theorem extraMomentParameters_m (P : LDParameters d) :
    (extraMomentParameters P).m = ((Nat.floor P.m + 1 : ℕ) : ℝ) := rfl

/-- The shifted budget's floor is the original floor plus one — the whole point of the device. -/
@[simp] theorem floor_extraMomentParameters (P : LDParameters d) :
    Nat.floor (extraMomentParameters P).m = Nat.floor P.m + 1 := by
  rw [extraMomentParameters_m]
  exact Nat.floor_natCast (Nat.floor P.m + 1)

@[simp] theorem extraMomentParameters_s (P : LDParameters d) :
    (extraMomentParameters P).s = P.s := rfl

@[simp] theorem extraMomentParameters_sstar (P : LDParameters d) :
    (extraMomentParameters P).sstar = P.sstar := rfl

@[simp] theorem extraMomentParameters_sigma (P : LDParameters d) :
    (extraMomentParameters P).sigma = P.sigma := rfl

@[simp] theorem extraMomentParameters_a (P : LDParameters d) :
    (extraMomentParameters P).a = P.a := rfl

@[simp] theorem extraMomentParameters_lam1 (P : LDParameters d) :
    (extraMomentParameters P).lam1 = P.lam1 := rfl

@[simp] theorem extraMomentParameters_lamInf (P : LDParameters d) :
    (extraMomentParameters P).lamInf = P.lamInf := rfl

/-- **The Gevrey radius does not move.**  `lam` reads only `lamInf`, `a` and `delta`. -/
@[simp] theorem lam_extraMomentParameters (P : LDParameters d) (t : ℝ) :
    lam (extraMomentParameters P) t = lam P t := rfl

/-- The dimensional threshold survives the shift, in the direction that matters. -/
theorem extraMomentParameters_two_mul_floor_lt (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) : d < 2 * Nat.floor (extraMomentParameters P).m := by
  rw [floor_extraMomentParameters]
  omega

end

end Limit

end LandauDamping
