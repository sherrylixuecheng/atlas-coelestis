import AnalysisBase.Geometry.Euclidean

/-!
# Periodic-box cover infrastructure

This module defines minimal `2π`-periodic cover infrastructure on the Euclidean
coordinate space `X d`. It intentionally avoids quotient tori, Fourier
coefficients, grids, and fundamental-domain integration.
-/

namespace PeriodicBox

open Geometry

abbrev LatticeVec (d : Nat) := Fin d -> Int

def latticeVecToX {d : Nat} (n : LatticeVec d) : X d :=
  fun i => (n i : Real)

noncomputable def twoPiShift {d : Nat} (n : LatticeVec d) : X d :=
  fun i => (2 * Real.pi) * (n i : Real)

def PeriodicX2pi {d : Nat} {α : Sort _} (g : X d -> α) : Prop :=
  forall n x, g (x + twoPiShift n) = g x

def PeriodicPhaseX2pi {d : Nat} {α : Sort _} (F : Phase d -> α) : Prop :=
  forall n t x v, F (t, x + twoPiShift n, v) = F (t, x, v)

def PeriodicInitialX2pi {d : Nat} {α : Sort _}
    (fi : X d -> X d -> α) : Prop :=
  forall n x v, fi (x + twoPiShift n) v = fi x v

theorem add_twoPiShift_sub_smul {d : Nat}
    (x v : X d) (t : Real) (n : LatticeVec d) :
    (x + twoPiShift n) - t • v =
      (x - t • v) + twoPiShift n := by
  ext i
  simp [twoPiShift]
  ring

theorem sub_smul_add_twoPiShift {d : Nat}
    (x v : X d) (t : Real) (n : LatticeVec d) :
    (x - t • v) + twoPiShift n =
      (x + twoPiShift n) - t • v :=
  (add_twoPiShift_sub_smul x v t n).symm

theorem x_ext {d : Nat} {x y : X d}
    (h : forall i, x i = y i) :
    x = y :=
  funext h

theorem fun_ext_complex {d : Nat} {f g : X d -> Complex}
    (h : forall x, f x = g x) :
    f = g :=
  funext h

theorem twoPiShift_zero {d : Nat} :
    twoPiShift (d := d) 0 = 0 := by
  ext i
  simp [twoPiShift]

theorem twoPiShift_neg {d : Nat} (m : LatticeVec d) :
    twoPiShift (-m) = -twoPiShift m := by
  ext i
  simp [twoPiShift]

theorem twoPiShift_add {d : Nat} (m n : LatticeVec d) :
    twoPiShift (m + n) = twoPiShift m + twoPiShift n := by
  ext i
  simp [twoPiShift]
  ring

theorem twoPiShift_sub {d : Nat} (m n : LatticeVec d) :
    twoPiShift (m - n) = twoPiShift m - twoPiShift n := by
  ext i
  simp [twoPiShift]
  ring

def coordinateLatticeVec {d : Nat} (j : Fin d) (q : Int) : LatticeVec d :=
  fun i => if i = j then q else 0

theorem twoPiShift_coordinateLatticeVec {d : Nat} (j : Fin d) (q : Int) :
    twoPiShift (coordinateLatticeVec j q)
      = fun i => if i = j then (2 * Real.pi) * (q : Real) else 0 := by
  ext i
  by_cases h : i = j
  · simp [twoPiShift, coordinateLatticeVec, h]
  · simp [twoPiShift, coordinateLatticeVec, h]

theorem shift_zero_apply {d : Nat} {α : Sort _}
    (f : X d -> α) (x : X d) :
    f (x + twoPiShift (0 : LatticeVec d)) = f x := by
  simp [twoPiShift_zero]

namespace PeriodicX2pi

theorem shift_eq {d : Nat} {α : Sort _}
    {f : X d -> α} (hf : PeriodicX2pi f) (m : LatticeVec d) (x : X d) :
    f (x + twoPiShift m) = f x :=
  hf m x

theorem shift_eq_source_order {d : Nat} {α : Sort _}
    {f : X d -> α} (hf : PeriodicX2pi f) (x : X d) (m : LatticeVec d) :
    f (x + twoPiShift m) = f x :=
  hf m x

theorem const_mul_complex {d : Nat}
    {f : X d -> Complex} (hf : PeriodicX2pi f) (a : Complex) :
    PeriodicX2pi (fun x => a * f x) := by
  intro m x
  change a * f (x + twoPiShift m) = a * f x
  rw [hf m x]

theorem add_complex {d : Nat}
    {f g : X d -> Complex}
    (hf : PeriodicX2pi f) (hg : PeriodicX2pi g) :
    PeriodicX2pi (fun x => f x + g x) := by
  intro m x
  change f (x + twoPiShift m) + g (x + twoPiShift m) = f x + g x
  rw [hf m x, hg m x]

theorem sub_complex {d : Nat}
    {f g : X d -> Complex}
    (hf : PeriodicX2pi f) (hg : PeriodicX2pi g) :
    PeriodicX2pi (fun x => f x - g x) := by
  intro m x
  change f (x + twoPiShift m) - g (x + twoPiShift m) = f x - g x
  rw [hf m x, hg m x]

theorem mul_complex {d : Nat}
    {f g : X d -> Complex}
    (hf : PeriodicX2pi f) (hg : PeriodicX2pi g) :
    PeriodicX2pi (fun x => f x * g x) := by
  intro m x
  change f (x + twoPiShift m) * g (x + twoPiShift m) = f x * g x
  rw [hf m x, hg m x]

theorem conj_complex {d : Nat}
    {f : X d -> Complex} (hf : PeriodicX2pi f) :
    PeriodicX2pi (fun x => star (f x)) := by
  intro m x
  change star (f (x + twoPiShift m)) = star (f x)
  rw [hf m x]

theorem fixed_lattice_translate_pointwise {d : Nat}
    {f : X d -> Complex} (hf : PeriodicX2pi f) (m0 : LatticeVec d) (x : X d) :
    f (x + twoPiShift m0) = f x :=
  hf m0 x

theorem fixed_lattice_translate_eq {d : Nat}
    {f : X d -> Complex} (hf : PeriodicX2pi f) (m0 : LatticeVec d) :
    (fun x => f (x + twoPiShift m0)) = f := by
  funext x
  exact fixed_lattice_translate_pointwise hf m0 x

theorem fixed_lattice_translate_periodic {d : Nat}
    {f : X d -> Complex} (hf : PeriodicX2pi f) (m0 : LatticeVec d) :
    PeriodicX2pi (fun x => f (x + twoPiShift m0)) := by
  rw [fixed_lattice_translate_eq hf m0]
  exact hf

theorem coordinate_int_period_complex {d : Nat}
    {f : X d -> Complex} (hf : PeriodicX2pi f)
    (j : Fin d) (q : Int) (x : X d) :
    f (x + (fun i => if i = j then (2 * Real.pi) * (q : Real) else 0)) = f x := by
  rw [← twoPiShift_coordinateLatticeVec j q]
  exact hf (coordinateLatticeVec j q) x

end PeriodicX2pi

end PeriodicBox
