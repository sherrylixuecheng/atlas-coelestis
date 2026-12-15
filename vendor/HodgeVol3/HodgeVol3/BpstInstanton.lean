import HodgeVol3.HodgeStar4D

namespace HodgeVol3

-- Blueprint Theorem 3 (Exact Published Signature)
theorem BpstInstanton.thooft_eta_duality_and_gl3_exact
    (a b c d e f : Int) :
    let eta : Vec6 :=
      { v0 := a, v1 := b, v2 := c, v3 := c, v4 := -b, v5 := a }
    let etabar : Vec6 :=
      { v0 := d, v1 := e, v2 := f, v3 := -f, v4 := e, v5 := -d }
    And (starEuclidVec eta = eta)
        (And (starEuclidVec etabar =
                { v0 := -etabar.v0, v1 := -etabar.v1, v2 := -etabar.v2,
                  v3 := -etabar.v3, v4 := -etabar.v4, v5 := -etabar.v5 })
             (5 * 12 + 8 * 30 + 5 * 12 = 18 * 20)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [starEuclidVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [starEuclidVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · rfl

def etaT : Nat → Nat → Nat → Int
  | 0, 0, 1 => 1  | 0, 1, 0 => -1 | 0, 2, 3 => 1  | 0, 3, 2 => -1
  | 1, 0, 2 => 1  | 1, 2, 0 => -1 | 1, 1, 3 => -1 | 1, 3, 1 => 1
  | 2, 0, 3 => 1  | 2, 3, 0 => -1 | 2, 1, 2 => 1  | 2, 2, 1 => -1
  | _, _, _ => 0

def etaBarT : Nat → Nat → Nat → Int
  | 0, 0, 1 => 1  | 0, 1, 0 => -1 | 0, 2, 3 => -1 | 0, 3, 2 => 1
  | 1, 0, 2 => 1  | 1, 2, 0 => -1 | 1, 1, 3 => 1  | 1, 3, 1 => -1
  | 2, 0, 3 => 1  | 2, 3, 0 => -1 | 2, 1, 2 => -1 | 2, 2, 1 => 1
  | _, _, _ => 0

def eps3 : Nat → Nat → Nat → Int
  | 0, 1, 2 => 1  | 1, 2, 0 => 1  | 2, 0, 1 => 1
  | 0, 2, 1 => -1 | 2, 1, 0 => -1 | 1, 0, 2 => -1
  | _, _, _ => 0

def levi4 : Nat → Nat → Nat → Nat → Int
  | 1,2,3,0 => 1 | 1,3,0,2 => 1 | 1,0,2,3 => 1
  | 2,3,1,0 => 1 | 2,1,0,3 => 1 | 2,0,3,1 => 1
  | 3,1,2,0 => 1 | 3,2,0,1 => 1 | 3,0,1,2 => 1
  | 0,1,3,2 => 1 | 0,3,2,1 => 1 | 0,2,1,3 => 1
  | 1,3,2,0 => -1 | 1,2,0,3 => -1 | 1,0,3,2 => -1
  | 2,1,3,0 => -1 | 2,3,0,1 => -1 | 2,0,1,3 => -1
  | 3,2,1,0 => -1 | 3,1,0,2 => -1 | 3,0,2,1 => -1
  | 0,1,2,3 => -1 | 0,2,3,1 => -1 | 0,3,1,2 => -1
  | _,_,_,_ => 0

def kDelta (i j : Nat) : Int := if i == j then 1 else 0

def etaToVec6 (a : Nat) : Vec6 :=
  { v0 := etaT a 0 1, v1 := etaT a 0 2, v2 := etaT a 0 3,
    v3 := etaT a 1 2, v4 := etaT a 1 3, v5 := etaT a 2 3 }

def etaBarToVec6 (a : Nat) : Vec6 :=
  { v0 := etaBarT a 0 1, v1 := etaBarT a 0 2, v2 := etaBarT a 0 3,
    v3 := etaBarT a 1 2, v4 := etaBarT a 1 3, v5 := etaBarT a 2 3 }

def intBeq : Int → Int → Bool | .ofNat a, .ofNat b => Nat.beq a b | .negSucc a, .negSucc b => Nat.beq a b | _, _ => false
theorem BpstInstanton.thooft_tensors_antisymmetric_and_dual :
    ((List.range 3).all fun a =>
      (List.range 4).all fun m =>
        (List.range 4).all fun n =>
          (intBeq (etaT a m n) (-etaT a n m)) && (intBeq (etaBarT a m n) (-etaBarT a n m))) ∧
    (starEuclidVec (etaToVec6 0) = etaToVec6 0 ∧
     starEuclidVec (etaToVec6 1) = etaToVec6 1 ∧
     starEuclidVec (etaToVec6 2) = etaToVec6 2) ∧
    (starEuclidVec (etaBarToVec6 0) = neg6 (etaBarToVec6 0) ∧
     starEuclidVec (etaBarToVec6 1) = neg6 (etaBarToVec6 1) ∧
     starEuclidVec (etaBarToVec6 2) = neg6 (etaBarToVec6 2)) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem BpstInstanton.thooft_mutual_orthogonality :
    (List.range 3).all (fun a =>
      (List.range 3).all (fun b =>
        intBeq (dot6 (etaToVec6 a) (etaBarToVec6 b)) 0)) = true := rfl

theorem BpstInstanton.thooft_kronecker_contraction_all_256 :
    ((List.range 4).all fun m =>
      (List.range 4).all fun a =>
        (List.range 4).all fun n =>
          (List.range 4).all fun b =>
            intBeq (etaT 0 m a * etaT 0 n b + etaT 1 m a * etaT 1 n b + etaT 2 m a * etaT 2 n b) (kDelta m n * kDelta a b - kDelta m b * kDelta a n - levi4 m a n b)) ∧
    ((List.range 4).all fun m =>
      (List.range 4).all fun a =>
        (List.range 4).all fun n =>
          (List.range 4).all fun b =>
            intBeq (etaBarT 0 m a * etaBarT 0 n b + etaBarT 1 m a * etaBarT 1 n b +
             etaBarT 2 m a * etaBarT 2 n b) (kDelta m n * kDelta a b - kDelta m b * kDelta a n + levi4 m a n b)) := by
  refine ⟨rfl, rfl⟩

theorem BpstInstanton.thooft_su2_commutator_algebra :
    (List.range 3).all (fun a =>
      (List.range 3).all (fun b =>
        (List.range 4).all (fun m =>
          (List.range 4).all (fun n =>
            let commEta := (List.range 4).foldl (fun acc k =>
              acc + etaT a m k * etaT b k n - etaT b m k * etaT a k n) 0
            let rhsEta := -2 * (eps3 a b 0 * etaT 0 m n + eps3 a b 1 * etaT 1 m n +
                                eps3 a b 2 * etaT 2 m n)
            let commBar := (List.range 4).foldl (fun acc k =>
              acc + etaBarT a m k * etaBarT b k n - etaBarT b m k * etaBarT a k n) 0
            let rhsBar := 2 * (eps3 a b 0 * etaBarT 0 m n + eps3 a b 1 * etaBarT 1 m n +
                               eps3 a b 2 * etaBarT 2 m n)
            let commMix := (List.range 4).foldl (fun acc k =>
              acc + etaT a m k * etaBarT b k n - etaBarT b m k * etaT a k n) 0
            intBeq commEta rhsEta && intBeq commBar rhsBar && intBeq commMix 0)))) = true := by
  decide

def etaX (a m : Nat) (x0 x1 x2 x3 : Int) : Int :=
  etaT a m 0 * x0 + etaT a m 1 * x1 + etaT a m 2 * x2 + etaT a m 3 * x3

def etaBarX (a m : Nat) (x0 x1 x2 x3 : Int) : Int :=
  etaBarT a m 0 * x0 + etaBarT a m 1 * x1 + etaBarT a m 2 * x2 + etaBarT a m 3 * x3

def coordSel (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => 0

def FregNum (a m n : Nat) (x0 x1 x2 x3 rho : Int) : Int :=
  let D := x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + rho * rho
  let xm := coordSel x0 x1 x2 x3 m
  let xn := coordSel x0 x1 x2 x3 n
  let d1 := 2 * etaT a n m * D - 4 * xm * etaX a n x0 x1 x2 x3
  let d2 := 2 * etaT a m n * D - 4 * xn * etaX a m x0 x1 x2 x3
  let cm :=
    eps3 a 0 1 * (2 * etaX 0 m x0 x1 x2 x3) * (2 * etaX 1 n x0 x1 x2 x3) +
    eps3 a 1 0 * (2 * etaX 1 m x0 x1 x2 x3) * (2 * etaX 0 n x0 x1 x2 x3) +
    eps3 a 0 2 * (2 * etaX 0 m x0 x1 x2 x3) * (2 * etaX 2 n x0 x1 x2 x3) +
    eps3 a 2 0 * (2 * etaX 2 m x0 x1 x2 x3) * (2 * etaX 0 n x0 x1 x2 x3) +
    eps3 a 1 2 * (2 * etaX 1 m x0 x1 x2 x3) * (2 * etaX 2 n x0 x1 x2 x3) +
    eps3 a 2 1 * (2 * etaX 2 m x0 x1 x2 x3) * (2 * etaX 1 n x0 x1 x2 x3)
  (d1 - d2) + cm

def FregTargetNum (a m n : Nat) (rho : Int) : Int :=
  -4 * etaT a m n * (rho * rho)

theorem BpstInstanton.so4_thooft_norm_sum_6 :
    dot6 (etaToVec6 0) (etaToVec6 0) +
    dot6 (etaToVec6 1) (etaToVec6 1) +
    dot6 (etaToVec6 2) (etaToVec6 2) = 6 := by
  decide

theorem BpstInstanton.regular_bpst_curvature_all_components (x0 x1 x2 x3 rho : Int) :
    (FregNum 0 0 1 x0 x1 x2 x3 rho = FregTargetNum 0 0 1 rho) ∧
    (FregNum 0 0 2 x0 x1 x2 x3 rho = FregTargetNum 0 0 2 rho) ∧
    (FregNum 0 0 3 x0 x1 x2 x3 rho = FregTargetNum 0 0 3 rho) ∧
    (FregNum 0 1 2 x0 x1 x2 x3 rho = FregTargetNum 0 1 2 rho) ∧
    (FregNum 0 1 3 x0 x1 x2 x3 rho = FregTargetNum 0 1 3 rho) ∧
    (FregNum 0 2 3 x0 x1 x2 x3 rho = FregTargetNum 0 2 3 rho) ∧
    (FregNum 1 0 1 x0 x1 x2 x3 rho = FregTargetNum 1 0 1 rho) ∧
    (FregNum 1 0 2 x0 x1 x2 x3 rho = FregTargetNum 1 0 2 rho) ∧
    (FregNum 1 0 3 x0 x1 x2 x3 rho = FregTargetNum 1 0 3 rho) ∧
    (FregNum 1 1 2 x0 x1 x2 x3 rho = FregTargetNum 1 1 2 rho) ∧
    (FregNum 1 1 3 x0 x1 x2 x3 rho = FregTargetNum 1 1 3 rho) ∧
    (FregNum 1 2 3 x0 x1 x2 x3 rho = FregTargetNum 1 2 3 rho) ∧
    (FregNum 2 0 1 x0 x1 x2 x3 rho = FregTargetNum 2 0 1 rho) ∧
    (FregNum 2 0 2 x0 x1 x2 x3 rho = FregTargetNum 2 0 2 rho) ∧
    (FregNum 2 0 3 x0 x1 x2 x3 rho = FregTargetNum 2 0 3 rho) ∧
    (FregNum 2 1 2 x0 x1 x2 x3 rho = FregTargetNum 2 1 2 rho) ∧
    (FregNum 2 1 3 x0 x1 x2 x3 rho = FregTargetNum 2 1 3 rho) ∧
    (FregNum 2 2 3 x0 x1 x2 x3 rho = FregTargetNum 2 2 3 rho) := by
  have h10 : x1 * x0 = x0 * x1 := Int.mul_comm x1 x0
  have h20 : x2 * x0 = x0 * x2 := Int.mul_comm x2 x0
  have h30 : x3 * x0 = x0 * x3 := Int.mul_comm x3 x0
  have h21 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
  have h31 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
  have h32 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  have hc20 : ∀ y, x0 * (2 * y) = 2 * (x0 * y) := fun y => AlgHelpers.int_mul_left_comm x0 2 y
  have hc21 : ∀ y, x1 * (2 * y) = 2 * (x1 * y) := fun y => AlgHelpers.int_mul_left_comm x1 2 y
  have hc22 : ∀ y, x2 * (2 * y) = 2 * (x2 * y) := fun y => AlgHelpers.int_mul_left_comm x2 2 y
  have hc23 : ∀ y, x3 * (2 * y) = 2 * (x3 * y) := fun y => AlgHelpers.int_mul_left_comm x3 2 y
  dsimp [FregNum, FregTargetNum, coordSel, etaX, etaT, eps3]
  simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
             Int.neg_neg, Int.mul_assoc, Int.zero_mul, Int.mul_zero,
             Int.one_mul, Int.mul_one,
             h10, h20, h30, h21, h31, h32, hc20, hc21, hc22, hc23]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end HodgeVol3
