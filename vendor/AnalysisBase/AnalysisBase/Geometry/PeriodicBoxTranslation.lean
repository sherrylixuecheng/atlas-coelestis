import AnalysisBase.Geometry.PeriodicBoxIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Translation invariance of the periodic box integral

Arbitrary-real translation invariance of the Bochner integral over the fundamental
periodic box `periodicBox d = [0, 2π]^d`, together with the integer-lattice surface
that specialises it.

The atomic engine is the one-dimensional fact that the integral of a `2π`-periodic
function over an interval of length `2π` does not depend on the left endpoint
(`intervalIntegral_periodic_shift`, a thin wrapper over Mathlib's unconditional
`Function.Periodic.intervalIntegral_add_eq`).  Everything else is a dimension
induction that peels coordinate `0` with
`PeriodicBoxIntegral.boxIntegral_succ_eq_iterated` and applies the engine to the
outer integral.

## Contents

* `realTranslatedPeriodicBox a = {x | x - a ∈ periodicBox d}` and its integral
  `realTranslatedBoxIntegral a F`, for an arbitrary real shift `a : X d`, with the
  membership / preimage / image bookkeeping.
* `map_addRight_restrict_periodicBox` — the pushforward of the box-restricted
  Lebesgue measure under `y ↦ y + a` is the measure restricted to the translated
  box.  Pure translation invariance of Lebesgue measure; **no periodicity**.
* `realTranslatedBoxIntegral_eq_boxIntegral_shift` — hence the translated-box
  integral is the box integral of the shifted integrand `fun y => F (y + a)`.
  Again no periodicity.
* `ae_prop_shift` — an a.e.-in-`s` property of reals that is invariant under the
  `2π`-lattice may be moved across an arbitrary real shift.
* `boxIntegral_add_realShift_eq_of_periodic` — the headline: for `2π`-periodic `F`,
  `boxIntegral (fun x => F (x + a)) = boxIntegral F`, and its subtract-shift form
  `periodicBoxIntegral_sub_realShift_eq`.
* `translatedPeriodicBox`, `translatedBoxIntegral` — the integer-lattice surface, as
  thin `abbrev`s at `a := twoPiShift m`, with
  `translatedBoxIntegral_eq_boxIntegral_of_periodic`.

## Why both the real and the lattice invariance theorems exist

`realTranslatedBoxIntegral_eq_boxIntegral_of_periodic` (real shift `a`) and
`translatedBoxIntegral_eq_boxIntegral_of_periodic` (lattice shift `twoPiShift m`) are
*not* the same statement with different arguments, and the second is not an instance
of the first.  For a **lattice** shift the shifted integrand is literally the original
function — `(fun y => h (y + twoPiShift m)) = h` by `funext ∘ hper` — so the lattice
statement needs **one** integrability hypothesis (on the translated box) and no
Fubini, no dimension induction and no fundamental-domain argument at all.  For an
arbitrary **real** shift the shifted integrand is a genuinely different function, so
the real statement carries **three** integrability hypotheses (two boxes are
involved) and its proof runs the whole induction below.  Keeping both means lattice
consumers pay neither the extra hypotheses nor the extra imports.

## Scope

Like `Geometry/PeriodicBoxIntegral.lean`, this module is deliberately Fourier-free:
no modes, no pairings, no coefficients, no quotient tori.
-/

namespace PeriodicBoxIntegral

open Geometry PeriodicBox MeasureTheory intervalIntegral
open scoped Pointwise

/-! ### The one-dimensional engine -/

/-- One-dimensional periodic interval-integral invariance: the integral of a
`2π`-periodic function over any interval of length `2π` does not depend on the left
endpoint.  Dimension-independent atomic engine, reused coordinate by coordinate in
the box invariance argument.  Unconditional: no integrability hypothesis, because
Mathlib's `Function.Periodic.intervalIntegral_add_eq` is unconditional. -/
theorem intervalIntegral_periodic_shift
    (g : ℝ → ℂ) (hg : Function.Periodic g (2 * Real.pi)) (c : ℝ) :
    ∫ s in c..(c + 2 * Real.pi), g s = ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
  simpa using hg.intervalIntegral_add_eq c 0

/-- Set-integral form of the one-dimensional periodic shift, the version the Fubini
inner integral consumes: for a `2π`-periodic `g`, shifting the argument by an
arbitrary real `c` leaves the integral over `Set.Icc 0 (2π)` unchanged.  Obtained by
bridging `Set.Icc` integrals to interval integrals and applying
`intervalIntegral_periodic_shift`; still unconditional. -/
theorem setIntegral_Icc_periodic_shift
    (g : ℝ → ℂ) (hg : Function.Periodic g (2 * Real.pi)) (c : ℝ) :
    ∫ s in Set.Icc 0 (2 * Real.pi), g (s + c) ∂volume
      = ∫ s in Set.Icc 0 (2 * Real.pi), g s ∂volume := by
  have hbridge : ∀ h : ℝ → ℂ,
      ∫ s in Set.Icc 0 (2 * Real.pi), h s ∂volume
        = ∫ s in (0 : ℝ)..(2 * Real.pi), h s := by
    intro h
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      integral_Icc_eq_integral_Ioc]
  rw [hbridge (fun s => g (s + c)), hbridge g,
    intervalIntegral.integral_comp_add_right g c,
    show (0 : ℝ) + c = c by ring, show 2 * Real.pi + c = c + 2 * Real.pi by ring]
  exact intervalIntegral_periodic_shift g hg c

/-! ### The real-translated box -/

/-- The fundamental periodic box translated by an arbitrary real vector `a : X d`.
The integer-lattice translate `translatedPeriodicBox m` below is the special case
`a = twoPiShift m`. -/
def realTranslatedPeriodicBox {d : ℕ} (a : X d) : Set (X d) :=
  {x | x - a ∈ periodicBox d}

/-- Membership in the real-translated box, unfolded. -/
theorem mem_realTranslatedPeriodicBox {d : ℕ} (a x : X d) :
    x ∈ realTranslatedPeriodicBox a ↔ x - a ∈ periodicBox d := Iff.rfl

/-- `y + a` lies in the `a`-translated box exactly when `y` lies in the base box. -/
theorem add_mem_realTranslatedPeriodicBox_iff {d : ℕ} (a y : X d) :
    y + a ∈ realTranslatedPeriodicBox a ↔ y ∈ periodicBox d := by
  simp [realTranslatedPeriodicBox]

/-- The preimage of the `a`-translated box under right translation by `a` is the
base box. -/
theorem preimage_realTranslatedPeriodicBox_addRight {d : ℕ} (a : X d) :
    (fun y : X d => y + a) ⁻¹' realTranslatedPeriodicBox a = periodicBox d := by
  ext y
  exact add_mem_realTranslatedPeriodicBox_iff a y

/-- The image of the base box under right translation by `a` is the `a`-translated
box. -/
theorem realTranslatedPeriodicBox_image_periodicBox {d : ℕ} (a : X d) :
    (fun y : X d => y + a) '' periodicBox d = realTranslatedPeriodicBox a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (add_mem_realTranslatedPeriodicBox_iff a y).2 hy
  · intro hx
    refine ⟨x - a, ?_, ?_⟩
    · simpa [realTranslatedPeriodicBox] using hx
    · ext i
      simp

/-- Integral of `F` over the real-translated periodic box, as the Bochner integral
against `volume.restrict (realTranslatedPeriodicBox a)`. -/
noncomputable def realTranslatedBoxIntegral {d : ℕ} (a : X d) (F : X d → ℂ) : ℂ :=
  ∫ x, F x ∂(volume.restrict (realTranslatedPeriodicBox a))

/-- Pushforward of the box-restricted Lebesgue measure under the right translation
`y ↦ y + a` is Lebesgue measure restricted to the translated box.  Uses only
translation invariance of Lebesgue measure (`map_add_right_eq_self`) and holds for
arbitrary real `a`; no periodicity is involved.  At `a = twoPiShift m` this is the
integer-lattice statement, so no separate lattice version is carried. -/
theorem map_addRight_restrict_periodicBox {d : ℕ} (a : X d) :
    Measure.map (fun y : X d => y + a) (volume.restrict (periodicBox d))
      = volume.restrict (realTranslatedPeriodicBox a) := by
  let e : X d ≃ᵐ X d := MeasurableEquiv.addRight a
  have hpre : e ⁻¹' realTranslatedPeriodicBox a = periodicBox d := by
    simpa [e] using preimage_realTranslatedPeriodicBox_addRight a
  calc Measure.map (fun y : X d => y + a) (volume.restrict (periodicBox d))
      = Measure.map e (volume.restrict (e ⁻¹' realTranslatedPeriodicBox a)) := by
        rw [hpre]; rfl
    _ = (Measure.map e volume).restrict (realTranslatedPeriodicBox a) := by
        rw [← e.restrict_map volume (realTranslatedPeriodicBox a)]
    _ = volume.restrict (realTranslatedPeriodicBox a) := by
        rw [show Measure.map e volume = (volume : Measure (X d)) by
          simpa [e] using MeasureTheory.map_add_right_eq_self (volume : Measure (X d)) a]

/-- Measure-translation conversion: the integral over the real-translated box equals
the box integral of the shifted integrand `fun y => F (y + a)`.  Uses only
translation invariance, no periodicity. -/
theorem realTranslatedBoxIntegral_eq_boxIntegral_shift {d : ℕ} (a : X d) (F : X d → ℂ)
    (hF : Integrable F (volume.restrict (realTranslatedPeriodicBox a))) :
    realTranslatedBoxIntegral a F = boxIntegral (fun y => F (y + a)) := by
  rw [realTranslatedBoxIntegral, boxIntegral]
  have hmap := map_addRight_restrict_periodicBox a
  rw [← hmap] at hF ⊢
  exact integral_map (measurable_add_const a).aemeasurable hF.aestronglyMeasurable

/-! ### Slice periodicity -/

/-- Integer-multiple coordinate-`0` slice periodicity: for a lattice-`2π`-periodic
`F` on `Fin (n+1)`, shifting the head coordinate by `2π * m` (`m : ℤ`) leaves the
slice value unchanged.  This is the lattice invariance input to `ae_prop_shift`. -/
theorem cons_head_int_period {n : ℕ} {F : X (n + 1) → ℂ} (hF : PeriodicX2pi F)
    (m : ℤ) (t : ℝ) (y : X n) :
    F (Fin.cons (t + 2 * Real.pi * (m : ℝ)) y) = F (Fin.cons t y) := by
  rw [show (Fin.cons (t + 2 * Real.pi * (m : ℝ)) y : X (n + 1))
        = (Fin.cons t y)
          + (fun i => if i = (0 : Fin (n + 1)) then 2 * Real.pi * ((m : ℤ) : ℝ) else 0)
      from ?_]
  · exact hF.coordinate_int_period_complex 0 m (Fin.cons t y)
  · ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

/-- Coordinate-`0` slice periodicity: the head slice `s ↦ F (Fin.cons s y)` of a
lattice-`2π`-periodic `F` is `Function.Periodic` with period `2π`, for every fixed
tail `y`.  The `m = 1` case of `cons_head_int_period`. -/
theorem periodic_cons_head {n : ℕ} {F : X (n + 1) → ℂ} (hF : PeriodicX2pi F) (y : X n) :
    Function.Periodic (fun s => F (Fin.cons s y)) (2 * Real.pi) := by
  intro s
  have h := cons_head_int_period hF 1 s y
  push_cast at h
  simpa using h

/-- Tail-slice periodicity: for a lattice-`2π`-periodic `F` on `Fin (n+1)`, every
fixed head value `s` gives a lattice-`2π`-periodic tail slice `y ↦ F (Fin.cons s y)`
on `Fin n`.  The lattice shift `m : LatticeVec n` is lifted to `Fin.cons 0 m`, which
fixes coordinate `0`.  This is the periodicity the dimension-`n` induction hypothesis
consumes. -/
theorem periodic_tail_slice {n : ℕ} {F : X (n + 1) → ℂ} (hF : PeriodicX2pi F) (s : ℝ) :
    PeriodicX2pi (fun y : X n => F (Fin.cons s y)) := by
  intro m y
  change F (Fin.cons s (y + twoPiShift m)) = F (Fin.cons s y)
  rw [show (Fin.cons s (y + twoPiShift m) : X (n + 1))
        = (Fin.cons s y) + twoPiShift (Fin.cons (0 : ℤ) m) from ?_]
  · exact hF (Fin.cons (0 : ℤ) m) (Fin.cons s y)
  · ext i
    refine Fin.cases ?_ ?_ i
    · simp [twoPiShift]
    · intro j; simp [twoPiShift]

/-! ### Moving an a.e. property across a real shift -/

/-- Move an a.e.-in-`s` real-valued property across a real shift `c`, using
invariance of the property under the `2π`-lattice.  If `P` holds for almost every
`t ∈ [0, 2π]` and `P` is invariant under adding `2π * m` for every `m : ℤ`, then
`P (· + c)` holds for almost every `s ∈ [0, 2π]`.

The bad set `{t | ¬ P t}` is `AddSubgroup.zmultiples (2π)`-invariant and null on the
fundamental domain `Set.Ioc 0 (0 + 2π)` (`isAddFundamentalDomain_Ioc`), hence null on
all of `ℝ` (`IsAddFundamentalDomain.measure_zero_of_invariant`); translation
invariance of `volume` then transfers the a.e. statement across `c`. -/
theorem ae_prop_shift (P : ℝ → Prop)
    (hper : ∀ (m : ℤ) (t : ℝ), P (t + 2 * Real.pi * (m : ℝ)) ↔ P t)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), P t) (c : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), P (s + c) := by
  set T : ℝ := 2 * Real.pi with hT
  have hTpos : (0 : ℝ) < T := by positivity
  have hfd : IsAddFundamentalDomain (AddSubgroup.zmultiples T)
      (Set.Ioc (0 : ℝ) (0 + T)) volume := isAddFundamentalDomain_Ioc hTpos 0
  have hinv : ∀ g : (AddSubgroup.zmultiples T),
      g +ᵥ {t : ℝ | ¬ P t} = {t : ℝ | ¬ P t} := by
    rintro ⟨val, hval⟩
    rw [AddSubgroup.mem_zmultiples_iff] at hval
    obtain ⟨k, hk⟩ := hval
    have hval_eq : val = 2 * Real.pi * (k : ℝ) := by
      rw [← hk, hT, zsmul_eq_mul]; ring
    ext y
    simp only [Set.mem_vadd_set, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ¬ P (val + x)
      intro hcon
      apply hx
      rw [show val + x = x + 2 * Real.pi * (k : ℝ) by rw [hval_eq]; ring] at hcon
      exact (hper k x).mp hcon
    · intro hy
      refine ⟨y - val, ?_, ?_⟩
      · intro hcon
        apply hy
        rw [show y = (y - val) + 2 * Real.pi * (k : ℝ) by rw [hval_eq]; ring]
        exact (hper k (y - val)).mpr hcon
      · change val + (y - val) = y
        ring
  have hIcc : volume ({t : ℝ | ¬ P t} ∩ Set.Icc (0 : ℝ) T) = 0 := by
    have h0 := hae
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at h0
    exact h0
  have hzero_fd : volume ({t : ℝ | ¬ P t} ∩ Set.Ioc (0 : ℝ) (0 + T)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc volume ({t : ℝ | ¬ P t} ∩ Set.Ioc (0 : ℝ) (0 + T))
        ≤ volume ({t : ℝ | ¬ P t} ∩ Set.Icc (0 : ℝ) T) := by
          refine measure_mono (Set.inter_subset_inter_right _ ?_)
          rw [zero_add]
          exact Set.Ioc_subset_Icc_self
      _ = 0 := hIcc
  have hNzero : volume {t : ℝ | ¬ P t} = 0 :=
    hfd.measure_zero_of_invariant {t : ℝ | ¬ P t} hinv hzero_fd
  have hae_vol : ∀ᵐ t ∂(volume : Measure ℝ), P t := ae_iff.mpr hNzero
  have hmp : MeasurePreserving (fun x : ℝ => x + c) volume volume :=
    ⟨measurable_add_const c, MeasureTheory.map_add_right_eq_self volume c⟩
  exact ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae hae_vol)

/-! ### The dimension induction -/

/-- Generalized helper for `boxIntegral_add_realShift_eq_of_periodic`, quantified over
`n` explicitly so that the induction on `X n = Fin n → ℝ` is well-typed.

Base `n = 0`: `X 0` is a subsingleton, so `x + a = x` and the shift is trivial.
Step: peel coordinate `0` (`boxIntegral_succ_eq_iterated`), apply the dimension-`n`
hypothesis to the tail slice for almost every head value — `ae_prop_shift` supplies
the *unshifted* slice integrability at the *shifted* head `s + a 0` — then apply the
one-dimensional periodic shift (`setIntegral_Icc_periodic_shift`) to the
coordinate-`0` outer integral. -/
private theorem boxIntegral_add_realShift_aux :
    ∀ (n : ℕ) (F : X n → ℂ) (a : X n),
      PeriodicX2pi F →
      Integrable F (volume.restrict (periodicBox n)) →
      Integrable (fun x => F (x + a)) (volume.restrict (periodicBox n)) →
      boxIntegral (fun x => F (x + a)) = boxIntegral F := by
  intro n
  induction n with
  | zero =>
    intro F a _ _ _
    have hxa : (fun x : X 0 => F (x + a)) = F := by
      funext x
      rw [show x + a = x from funext fun i => i.elim0]
    rw [hxa]
  | succ n ih =>
    intro F a hF hFint hFaint
    rw [boxIntegral_succ_eq_iterated (fun x => F (x + a)) hFaint,
      boxIntegral_succ_eq_iterated F hFint]
    have hsh : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
        Integrable (fun y => F ((Fin.cons s y : X (n + 1)) + a))
          (volume.restrict (periodicBox n)) := by
      filter_upwards [integrable_cons_slice_ae (fun x => F (x + a)) hFaint] with s hs
      exact hs
    have hPper : ∀ (m : ℤ) (t : ℝ),
        Integrable (fun y => F (Fin.cons (t + 2 * Real.pi * (m : ℝ)) y))
            (volume.restrict (periodicBox n))
          ↔ Integrable (fun y => F (Fin.cons t y)) (volume.restrict (periodicBox n)) := by
      intro m t
      rw [show (fun y : X n => F (Fin.cons (t + 2 * Real.pi * (m : ℝ)) y))
            = (fun y : X n => F (Fin.cons t y))
          from funext fun y => cons_head_int_period hF m t y]
    have hun : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
        Integrable (fun y => F (Fin.cons (s + a 0) y)) (volume.restrict (periodicBox n)) :=
      ae_prop_shift
        (fun t => Integrable (fun y => F (Fin.cons t y)) (volume.restrict (periodicBox n)))
        hPper (integrable_cons_slice_ae F hFint) (a 0)
    have key : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
        (∫ y, F ((Fin.cons s y : X (n + 1)) + a) ∂(volume.restrict (periodicBox n)))
          = ∫ y, F (Fin.cons (s + a 0) y) ∂(volume.restrict (periodicBox n)) := by
      filter_upwards [hsh, hun] with s hsh_s hun_s
      have hcons : (fun y : X n => F ((Fin.cons s y : X (n + 1)) + a))
          = (fun y : X n => F (Fin.cons (s + a 0) (y + Fin.tail a))) := by
        funext y; rw [cons_add s y a]
      calc (∫ y, F ((Fin.cons s y : X (n + 1)) + a) ∂(volume.restrict (periodicBox n)))
          = ∫ y, F (Fin.cons (s + a 0) (y + Fin.tail a))
              ∂(volume.restrict (periodicBox n)) := by rw [hcons]
        _ = ∫ y, F (Fin.cons (s + a 0) y) ∂(volume.restrict (periodicBox n)) := by
            have hib := ih (fun y => F (Fin.cons (s + a 0) y)) (Fin.tail a)
              (periodic_tail_slice hF (s + a 0)) hun_s (hcons ▸ hsh_s)
            simpa only [boxIntegral] using hib
    have hI_per : Function.Periodic
        (fun t => ∫ y, F (Fin.cons t y) ∂(volume.restrict (periodicBox n)))
        (2 * Real.pi) := by
      intro t
      change (∫ y, F (Fin.cons (t + 2 * Real.pi) y) ∂(volume.restrict (periodicBox n)))
          = ∫ y, F (Fin.cons t y) ∂(volume.restrict (periodicBox n))
      refine integral_congr_ae ?_
      filter_upwards with y
      exact periodic_cons_head hF y t
    calc (∫ s in Set.Icc (0 : ℝ) (2 * Real.pi),
            (∫ y, F ((Fin.cons s y : X (n + 1)) + a) ∂(volume.restrict (periodicBox n)))
            ∂volume)
        = ∫ s in Set.Icc (0 : ℝ) (2 * Real.pi),
            (∫ y, F (Fin.cons (s + a 0) y) ∂(volume.restrict (periodicBox n)))
            ∂volume := integral_congr_ae key
      _ = ∫ s in Set.Icc (0 : ℝ) (2 * Real.pi),
            (∫ y, F (Fin.cons s y) ∂(volume.restrict (periodicBox n)))
            ∂volume :=
          setIntegral_Icc_periodic_shift
            (fun t => ∫ y, F (Fin.cons t y) ∂(volume.restrict (periodicBox n)))
            hI_per (a 0)

/-- **Arbitrary-real translation invariance of the periodic box integral.** For a
lattice-`2π`-periodic `F : X d → ℂ` with `F` and the `a`-shifted `F` both integrable
over the fundamental box, `boxIntegral (fun x => F (x + a)) = boxIntegral F`. -/
theorem boxIntegral_add_realShift_eq_of_periodic {d : ℕ} {F : X d → ℂ} {a : X d}
    (hF : PeriodicX2pi F)
    (hFint : Integrable F (volume.restrict (periodicBox d)))
    (hFaint : Integrable (fun x => F (x + a)) (volume.restrict (periodicBox d))) :
    boxIntegral (fun x => F (x + a)) = boxIntegral F :=
  boxIntegral_add_realShift_aux d F a hF hFint hFaint

/-- **Subtract-shift form of the real translation invariance.** For a
lattice-`2π`-periodic `F` with `F` and the `a`-subtracted `F` both box-integrable,
`boxIntegral (fun x => F (x - a)) = boxIntegral F`.  This is the orientation the
transport consumers use (`F (x - a)` with `a = t • v`). -/
theorem periodicBoxIntegral_sub_realShift_eq {d : ℕ} {F : X d → ℂ} {a : X d}
    (hF : PeriodicX2pi F)
    (hFint : Integrable F (volume.restrict (periodicBox d)))
    (hFsub : Integrable (fun x => F (x - a)) (volume.restrict (periodicBox d))) :
    boxIntegral (fun x => F (x - a)) = boxIntegral F := by
  have hsub : (fun x : X d => F (x - a)) = (fun x => F (x + (-a))) := by
    funext x; rw [sub_eq_add_neg]
  rw [hsub]
  exact boxIntegral_add_realShift_eq_of_periodic hF hFint (hsub ▸ hFsub)

/-- **Shifted-box form of the real translation invariance.** For a
lattice-`2π`-periodic `F`, the integral over the real-translated box equals the base
box integral of `F`.  Two different boxes are involved, so all three integrability
hypotheses are carried. -/
theorem realTranslatedBoxIntegral_eq_boxIntegral_of_periodic {d : ℕ} {F : X d → ℂ}
    {a : X d} (hF : PeriodicX2pi F)
    (hFtrans : Integrable F (volume.restrict (realTranslatedPeriodicBox a)))
    (hFint : Integrable F (volume.restrict (periodicBox d)))
    (hFaint : Integrable (fun x => F (x + a)) (volume.restrict (periodicBox d))) :
    realTranslatedBoxIntegral a F = boxIntegral F := by
  rw [realTranslatedBoxIntegral_eq_boxIntegral_shift a F hFtrans]
  exact boxIntegral_add_realShift_eq_of_periodic hF hFint hFaint

/-! ### The integer-lattice surface -/

/-- The fundamental periodic box translated by the integer-lattice vector
`twoPiShift m`.  A thin `abbrev` for `realTranslatedPeriodicBox (twoPiShift m)`, so
that `mem_realTranslatedPeriodicBox`, `add_mem_realTranslatedPeriodicBox_iff`,
`preimage_realTranslatedPeriodicBox_addRight`,
`realTranslatedPeriodicBox_image_periodicBox` and
`map_addRight_restrict_periodicBox` all apply to it by unfolding, with no wrapper
lemmas. -/
noncomputable abbrev translatedPeriodicBox {d : ℕ} (m : LatticeVec d) : Set (X d) :=
  realTranslatedPeriodicBox (twoPiShift m)

/-- Integral over the integer-lattice translated box.  A thin `abbrev` for
`realTranslatedBoxIntegral (twoPiShift m)`. -/
noncomputable abbrev translatedBoxIntegral {d : ℕ} (m : LatticeVec d) (h : X d → ℂ) : ℂ :=
  realTranslatedBoxIntegral (twoPiShift m) h

/-- **Lattice translation invariance of the box integral.**  For a
lattice-`2π`-periodic `h`, the integral over the lattice-translated box is the base
box integral.  Unlike the real-shift statement
`realTranslatedBoxIntegral_eq_boxIntegral_of_periodic`, this needs **one**
integrability hypothesis and no Fubini or induction: for a lattice shift the shifted
integrand `fun y => h (y + twoPiShift m)` *is* `h`. -/
theorem translatedBoxIntegral_eq_boxIntegral_of_periodic {d : ℕ} (m : LatticeVec d)
    (h : X d → ℂ) (hper : PeriodicX2pi h)
    (hh : Integrable h (volume.restrict (translatedPeriodicBox m))) :
    translatedBoxIntegral m h = boxIntegral h := by
  change realTranslatedBoxIntegral (twoPiShift m) h = boxIntegral h
  rw [realTranslatedBoxIntegral_eq_boxIntegral_shift (twoPiShift m) h hh,
    show (fun y : X d => h (y + twoPiShift m)) = h from funext fun y => hper m y]

/-- Independence of the lattice translate: for a lattice-`2π`-periodic `h`, the
integrals over any two lattice-translated boxes agree. -/
theorem translatedBoxIntegral_eq_translatedBoxIntegral_of_periodic {d : ℕ}
    (m n : LatticeVec d) (h : X d → ℂ) (hper : PeriodicX2pi h)
    (hm : Integrable h (volume.restrict (translatedPeriodicBox m)))
    (hn : Integrable h (volume.restrict (translatedPeriodicBox n))) :
    translatedBoxIntegral m h = translatedBoxIntegral n h := by
  rw [translatedBoxIntegral_eq_boxIntegral_of_periodic m h hper hm,
    translatedBoxIntegral_eq_boxIntegral_of_periodic n h hper hn]

end PeriodicBoxIntegral
