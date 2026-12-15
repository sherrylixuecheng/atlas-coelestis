-- AppliedHodgeVol1.lean (Mathlib-free core Lean 4.36.0)
-- Monograph: Applied Hodge--Jacobi Computational Physics Special Series, Vol. I (v1.6-Quad-Final)
-- Reference: APPLIED-HODGE-VOL-I-SOLENOIDAL-MHD-HELICITY-DEC-2026
-- Preprint DOI: https://doi.org/10.5281/zenodo.25158842
-- Software DOI: https://doi.org/10.5281/zenodo.25190363
-- Upstream Anchors: HodgeVol1..4 (365 core theorems, 12 DOIs), Applied Purist Vol. VIII (24502793),
--                   SPDE v6.0 (23280282), Unified Purist Foundry (1,176 prior + 63 Vol. I = 1,239)
-- Discipline: Pure 7-bit ASCII | Zero Mathlib | Zero sorry | Zero native_decide | Zero Classical.choice

namespace AppliedHodgeVol1

def sum3 (f : Nat -> Int) : Int := f 0 + f 1 + f 2

def sumT3 (f : Nat -> Nat -> Nat -> Int) : Int :=
  sum3 (fun z => sum3 (fun y => sum3 (fun x => f x y z)))

def evalD0 (chi : Nat -> Nat -> Nat -> Int) (d x y z : Nat) : Int :=
  let xm := x % 3
  let ym := y % 3
  let zm := z % 3
  if d == 0 then chi ((xm + 1) % 3) ym zm - chi xm ym zm
  else if d == 1 then chi xm ((ym + 1) % 3) zm - chi xm ym zm
  else chi xm ym ((zm + 1) % 3) - chi xm ym zm

def evalD2 (B : Nat -> Nat -> Nat -> Nat -> Int) (x y z : Nat) : Int :=
  let xm := x % 3
  let ym := y % 3
  let zm := z % 3
  (B 0 ((xm + 1) % 3) ym zm - B 0 xm ym zm) +
  (B 1 xm ((ym + 1) % 3) zm - B 1 xm ym zm) +
  (B 2 xm ym ((zm + 1) % 3) - B 2 xm ym zm)

def twoHelT3 (A B : Nat -> Nat -> Nat -> Nat -> Int) : Int :=
  sumT3 (fun x y z =>
    A 0 x y z * B 0 ((x + 1) % 3) y z +
    A 1 x y z * B 1 x ((y + 1) % 3) z +
    A 2 x y z * B 2 x y ((z + 1) % 3) +
    A 0 x ((y + 1) % 3) ((z + 1) % 3) * B 0 x y z +
    A 1 ((x + 1) % 3) y ((z + 1) % 3) * B 1 x y z +
    A 2 ((x + 1) % 3) ((y + 1) % 3) z * B 2 x y z)

private theorem sum3_add (f g : Nat -> Int) :
    sum3 (fun i => f i + g i) = sum3 f + sum3 g := by
  dsimp [sum3]
  omega

private theorem sumT3_add (f g : Nat -> Nat -> Nat -> Int) :
    sumT3 (fun x y z => f x y z + g x y z) = sumT3 f + sumT3 g := by
  dsimp [sumT3, sum3]
  omega

-- 18. Universal gauge invariance on T^3(3) for ALL chi : C^0 and ALL closed B in ker(d2)
theorem t3_3_helicity_gauge_invariance_universal
    (chi : Nat -> Nat -> Nat -> Int)
    (B : Nat -> Nat -> Nat -> Nat -> Int)
    (hdiv : (x y z : Nat) -> evalD2 B x y z = 0) :
    twoHelT3 (evalD0 chi) B = 0 := by
  let fx := fun x y z => evalD0 chi 0 x y z * B 0 ((x + 1) % 3) y z
  let fy := fun x y z => evalD0 chi 1 x y z * B 1 x ((y + 1) % 3) z
  let fz := fun x y z => evalD0 chi 2 x y z * B 2 x y ((z + 1) % 3)
  let bx := fun x y z => evalD0 chi 0 x ((y + 1) % 3) ((z + 1) % 3) * B 0 x y z
  let by_ := fun x y z => evalD0 chi 1 ((x + 1) % 3) y ((z + 1) % 3) * B 1 x y z
  let bz := fun x y z => evalD0 chi 2 ((x + 1) % 3) ((y + 1) % 3) z * B 2 x y z
  have hsplit : twoHelT3 (evalD0 chi) B =
      (sumT3 fx + sumT3 fy + sumT3 fz) + (sumT3 bx + sumT3 by_ + sumT3 bz) := by
    dsimp [twoHelT3, fx, fy, fz, bx, by_, bz, sumT3, sum3]
    omega
  have hfx : sumT3 fx = -(sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        (B 0 ((x % 3 + 1) % 3) (y % 3) (z % 3) - B 0 (x % 3) (y % 3) (z % 3)))) := by
    dsimp [fx, sumT3, sum3, evalD0]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hfy : sumT3 fy = -(sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        (B 1 (x % 3) ((y % 3 + 1) % 3) (z % 3) - B 1 (x % 3) (y % 3) (z % 3)))) := by
    dsimp [fy, sumT3, sum3, evalD0]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hfz : sumT3 fz = -(sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        (B 2 (x % 3) (y % 3) ((z % 3 + 1) % 3) - B 2 (x % 3) (y % 3) (z % 3)))) := by
    dsimp [fz, sumT3, sum3, evalD0]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hfwd : sumT3 fx + sumT3 fy + sumT3 fz =
      -(sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) * evalD2 B x y z)) := by
    rw [hfx, hfy, hfz]
    have hsum :
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          (B 0 ((x % 3 + 1) % 3) (y % 3) (z % 3) - B 0 (x % 3) (y % 3) (z % 3))) +
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          (B 1 (x % 3) ((y % 3 + 1) % 3) (z % 3) - B 1 (x % 3) (y % 3) (z % 3))) +
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          (B 2 (x % 3) (y % 3) ((z % 3 + 1) % 3) - B 2 (x % 3) (y % 3) (z % 3))) =
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) * evalD2 B x y z) := by
      rw [<- sumT3_add, <- sumT3_add]
      dsimp [evalD2, sumT3, sum3]
      simp only [Int.mul_add]
    rw [<- hsum]
    omega
  have hbx : sumT3 bx = -(sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        (B 0 (x % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3) -
         B 0 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3)))) := by
    dsimp [bx, sumT3, sum3, evalD0]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hby : sumT3 by_ = -(sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        (B 1 ((x % 3 + 2) % 3) (y % 3) ((z % 3 + 2) % 3) -
         B 1 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3)))) := by
    dsimp [by_, sumT3, sum3, evalD0]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hbz : sumT3 bz = -(sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        (B 2 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) (z % 3) -
         B 2 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3)))) := by
    dsimp [bz, sumT3, sum3, evalD0]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hback : sumT3 bx + sumT3 by_ + sumT3 bz =
      -(sumT3 (fun x y z =>
        chi (x % 3) (y % 3) (z % 3) *
          evalD2 B ((x + 2) % 3) ((y + 2) % 3) ((z + 2) % 3))) := by
    rw [hbx, hby, hbz]
    have hsum :
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          (B 0 (x % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3) -
           B 0 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3))) +
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          (B 1 ((x % 3 + 2) % 3) (y % 3) ((z % 3 + 2) % 3) -
           B 1 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3))) +
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          (B 2 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) (z % 3) -
           B 2 ((x % 3 + 2) % 3) ((y % 3 + 2) % 3) ((z % 3 + 2) % 3))) =
        sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          evalD2 B ((x + 2) % 3) ((y + 2) % 3) ((z + 2) % 3)) := by
      rw [<- sumT3_add, <- sumT3_add]
      dsimp [evalD2, sumT3, sum3]
      simp only [Int.mul_add]
    rw [<- hsum]
    omega
  have hzero1 : sumT3 (fun x y z => chi (x % 3) (y % 3) (z % 3) * evalD2 B x y z) = 0 := by
    have hz : (fun x y z => chi (x % 3) (y % 3) (z % 3) * evalD2 B x y z) =
        (fun _ _ _ => 0) := by
      funext x y z
      rw [hdiv x y z, Int.mul_zero]
    rw [hz]
    decide
  have hzero2 : sumT3 (fun x y z =>
      chi (x % 3) (y % 3) (z % 3) *
        evalD2 B ((x + 2) % 3) ((y + 2) % 3) ((z + 2) % 3)) = 0 := by
    have hz : (fun x y z => chi (x % 3) (y % 3) (z % 3) *
          evalD2 B ((x + 2) % 3) ((y + 2) % 3) ((z + 2) % 3)) =
        (fun _ _ _ => 0) := by
      funext x y z
      rw [hdiv ((x + 2) % 3) ((y + 2) % 3) ((z + 2) % 3), Int.mul_zero]
    rw [hz]
    decide
  rw [hsplit, hfwd, hback, hzero1, hzero2]
  omega

end AppliedHodgeVol1
