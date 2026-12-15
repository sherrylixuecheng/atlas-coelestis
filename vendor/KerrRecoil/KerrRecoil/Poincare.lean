/-
  KerrRecoil/Poincare.lean

  Formalization of Theorem 1 (Ten-generator Poincare spin-recoil bound) for
  isolated rotating Kerr black holes over any linearly ordered commutative ring `R`:
  1. Covariant Minkowski four-momentum `FourVec R` and antisymmetric relativistic
     angular-momentum / boost tensor `AngMomTensor R`, with exact Pauli-Lubanski
     pseudovector `pauliLubanskiCov` from `W_mu = (1/2) eps_{mu nu rho sigma} J^{nu rho} P^sigma`.
  2. `recoil_mass_sq_identity`: emitting a massless quantum of energy `w` in direction
     `(s, 0, c)` (`s^2 + c^2 = 1`) from rest `P_i = (M, 0, 0, 0)` yields exact recoil
     invariant mass squared `M_f^2 = M^2 - 2 M w`.
  3. `pauli_lubanski_swave_spacelike_sq`: for `j = 0` (`J_rad = 0`, `J_f = J_i` with `J^{12} = J`),
     the spacelike Pauli-Lubanski invariant `-W_mu W^mu = M_f^2 S_f^2` equals
     `J^2 * (M^2 - 2 M w + w^2 s^2)` identically.
  4. `transverse_recoil_amplifies_spin` & `strict_off_axis_frequency_ceiling`: off-axis
     transverse recoil (`s^2 > 0`) strictly increases rest-frame spin (`S_f^2 > J^2`) and forces
     the strict frequency bound `2 M w < M^2 - J` under Kerr sub-extremality `S_f <= M_f^2`.
-/

namespace KerrRecoil

open Lean.Grind

/-- Contravariant four-vector `P^mu = (t, x, y, z)` in `(+, -, -, -)` signature. -/
structure FourVec (R : Type) where
  t : R
  x : R
  y : R
  z : R

namespace FourVec

def sub {R : Type} [CommRing R] (u v : FourVec R) : FourVec R :=
  ⟨u.t - v.t, u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Minkowski squared norm `eta_{mu nu} P^mu P^nu = t^2 - x^2 - y^2 - z^2`. -/
def minkowskiSq {R : Type} [CommRing R] (v : FourVec R) : R :=
  v.t * v.t - (v.x * v.x + v.y * v.y + v.z * v.z)

/-- Spacelike squared norm `-eta_{mu nu} W^mu W^nu = x^2 + y^2 + z^2 - t^2`. -/
def spacelikeSq {R : Type} [CommRing R] (v : FourVec R) : R :=
  (v.x * v.x + v.y * v.y + v.z * v.z) - v.t * v.t

end FourVec

/-- Six independent components of the antisymmetric Poincare generator tensor `J^{mu nu}`:
    spatial rotations `(J23, J31, J12) = (J_x, J_y, J_z)` and boosts `(K1, K2, K3)` where `K_i = J^{0i}`. -/
structure AngMomTensor (R : Type) where
  J23 : R
  J31 : R
  J12 : R
  K1  : R
  K2  : R
  K3  : R

namespace AngMomTensor

def sub {R : Type} [CommRing R] (A B : AngMomTensor R) : AngMomTensor R :=
  ⟨A.J23 - B.J23, A.J31 - B.J31, A.J12 - B.J12, A.K1 - B.K1, A.K2 - B.K2, A.K3 - B.K3⟩

def zero {R : Type} [CommRing R] : AngMomTensor R :=
  ⟨0, 0, 0, 0, 0, 0⟩

end AngMomTensor

/-- Contravariant Pauli-Lubanski four-vector `W^mu = (-J . P, P^0 J + P x K)` in `(+, -, -, -)`
    signature (`W_mu W^mu = W_0^2 - W_1^2 - W_2^2 - W_3^2`, so `spacelikeSq W = -W_mu W^mu`). -/
def pauliLubanski {R : Type} [CommRing R] (J : AngMomTensor R) (P : FourVec R) : FourVec R :=
  { t := -(J.J23 * P.x + J.J31 * P.y + J.J12 * P.z)
  , x := -(J.J23 * P.t + J.K2 * P.z - J.K3 * P.y)
  , y := -(J.J31 * P.t + J.K3 * P.x - J.K1 * P.z)
  , z := -(J.J12 * P.t + J.K1 * P.y - J.K2 * P.x) }

/-- Initial Kerr black hole at rest with mass `M` and spin `J` along the z-axis. -/
def initialBHFourMom {R : Type} [CommRing R] (M : R) : FourVec R :=
  ⟨M, 0, 0, 0⟩

def initialBHAngMom {R : Type} [CommRing R] (J : R) : AngMomTensor R :=
  ⟨0, 0, J, 0, 0, 0⟩

/-- Massless quantum of frequency `w` emitted in the `(x, z)`-plane at polar angle `theta`
    with `s = sin(theta)` and `c = cos(theta)`. -/
def emittedNullFourMom {R : Type} [CommRing R] (w s c : R) : FourVec R :=
  ⟨w, w * s, 0, w * c⟩

/-- Exact nullity of the emitted radiation four-momentum whenever `s^2 + c^2 = 1`. -/
theorem emitted_four_mom_is_null {R : Type} [CommRing R] (w s c : R) (hsc : s * s + c * c = 1) :
    FourVec.minkowskiSq (emittedNullFourMom w s c) = 0 := by
  unfold FourVec.minkowskiSq emittedNullFourMom
  grind

/-- Exact Minkowski orthogonality `eta_{mu nu} P^mu W^nu = 0` for arbitrary `J^{mu nu}` and `P^mu`. -/
theorem pauli_lubanski_orthogonal {R : Type} [CommRing R] (J : AngMomTensor R) (P : FourVec R) :
    let W := pauliLubanski J P
    P.t * W.t - (P.x * W.x + P.y * W.y + P.z * W.z) = 0 := by
  dsimp [pauliLubanski]
  grind

/-- Theorem 1 (Part A): Under four-momentum conservation `P_f = P_i - P_rad` with `s^2 + c^2 = 1`,
    the recoil invariant mass squared is identically `M_f^2 = M^2 - 2 M w`. -/
theorem recoil_mass_sq_identity {R : Type} [CommRing R] (M w s c : R) (hsc : s * s + c * c = 1) :
    FourVec.minkowskiSq (FourVec.sub (initialBHFourMom M) (emittedNullFourMom w s c))
      = M * M - 2 * M * w := by
  unfold FourVec.minkowskiSq FourVec.sub initialBHFourMom emittedNullFourMom
  grind

/-- Theorem 1 (Part B, Eq. 2a): For an s-wave emission (`J_rad = 0`), the spacelike Pauli-Lubanski
    Casimir `-W_{f mu} W_f^mu = M_f^2 S_f^2` equals `J^2 * (M^2 - 2 M w + w^2 s^2)` identically. -/
theorem pauli_lubanski_swave_spacelike_sq {R : Type} [CommRing R]
    (M J w s c : R) (hsc : s * s + c * c = 1) :
    let Pf := FourVec.sub (initialBHFourMom M) (emittedNullFourMom w s c)
    let Jf := AngMomTensor.sub (initialBHAngMom J) AngMomTensor.zero
    FourVec.spacelikeSq (pauliLubanski Jf Pf)
      = J * J * (M * M - 2 * M * w + w * w * (s * s)) := by
  dsimp [FourVec.spacelikeSq, pauliLubanski, FourVec.sub, AngMomTensor.sub,
         initialBHFourMom, emittedNullFourMom, initialBHAngMom, AngMomTensor.zero]
  grind

/-- Helper: every square `x * x` is nonnegative in any linearly ordered commutative ring. -/
theorem sq_nonneg {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (x : R) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hp : 0 ≤ (-x) * (-x) := OrderedRing.mul_nonneg hnx hnx
    grind

/-- Theorem 1 (Part C): Transverse momentum recoil (`s^2 > 0`) strictly amplifies the rest-frame
    spin invariant above `J^2 M_f^2`: `-W_{f mu} W_f^mu > J^2 M_f^2`. -/
theorem transverse_recoil_amplifies_spin
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (M J w s c : R) (hsc : s * s + c * c = 1)
    (hJ : 0 < J) (hw : 0 < w) (hs : 0 < s * s) :
    let Pf := FourVec.sub (initialBHFourMom M) (emittedNullFourMom w s c)
    let Jf := AngMomTensor.sub (initialBHAngMom J) AngMomTensor.zero
    J * J * FourVec.minkowskiSq Pf < FourVec.spacelikeSq (pauliLubanski Jf Pf) := by
  have hmass := recoil_mass_sq_identity M w s c hsc
  have hpl := pauli_lubanski_swave_spacelike_sq M J w s c hsc
  dsimp at hpl ⊢
  rw [hmass, hpl]
  have hJ2 : 0 < J * J := OrderedRing.mul_pos hJ hJ
  have hw2 : 0 < w * w := OrderedRing.mul_pos hw hw
  have hws : 0 < w * w * (s * s) := OrderedRing.mul_pos hw2 hs
  have hterm : 0 < J * J * (w * w * (s * s)) := OrderedRing.mul_pos hJ2 hws
  grind

/-- Polar emission ceiling: Kerr sub-extremality `S_f^2 <= M_f^4` expressed in polynomial form
    `-W_{f mu} W_f^mu <= (M_f^2)^3` implies `2 M w <= M^2 - J` for all `J >= 0` and `M_f^2 > 0`. -/
theorem polar_frequency_ceiling
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (M J w s c : R) (hsc : s * s + c * c = 1)
    (hJ : 0 ≤ J) (hMf : 0 < M * M - 2 * M * w)
    (hsub : FourVec.spacelikeSq (pauliLubanski
              (AngMomTensor.sub (initialBHAngMom J) AngMomTensor.zero)
              (FourVec.sub (initialBHFourMom M) (emittedNullFourMom w s c)))
            ≤ (M * M - 2 * M * w) * (M * M - 2 * M * w) * (M * M - 2 * M * w)) :
    2 * M * w ≤ M * M - J := by
  have hpl := pauli_lubanski_swave_spacelike_sq M J w s c hsc
  dsimp at hpl
  rw [hpl] at hsub
  have hw2 : 0 ≤ w * w := sq_nonneg w
  have hs2 : 0 ≤ s * s := sq_nonneg s
  have hJ2 : 0 ≤ J * J := sq_nonneg J
  have hextra : 0 ≤ J * J * (w * w * (s * s)) :=
    OrderedRing.mul_nonneg hJ2 (OrderedRing.mul_nonneg hw2 hs2)
  let X := M * M - 2 * M * w
  have hJ2X : J * J * X ≤ X * X * X := by grind
  by_cases hXJ : X < J
  · exfalso
    have hsum : 0 < J + X := by grind
    have hdiff : 0 < J - X := by grind
    have hsq : X * X < J * J := by
      have hp : 0 < (J - X) * (J + X) := OrderedRing.mul_pos hdiff hsum
      grind
    have hcube : X * X * X < J * J * X := by
      have hp : 0 < (J * J - X * X) * X := OrderedRing.mul_pos (by grind) hMf
      grind
    grind
  · grind

/-- Strict off-axis ceiling (Theorem 1 conclusion): whenever `J > 0`, `w > 0`, `M_f^2 > 0`, and
    `s^2 > 0` (`sin(theta) != 0`), Kerr sub-extremality forces the STRICT inequality `2 M w < M^2 - J`. -/
theorem strict_off_axis_frequency_ceiling
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (M J w s c : R) (hsc : s * s + c * c = 1)
    (hJ : 0 < J) (hw : 0 < w) (hMf : 0 < M * M - 2 * M * w) (hs2 : 0 < s * s)
    (hsub : FourVec.spacelikeSq (pauliLubanski
              (AngMomTensor.sub (initialBHAngMom J) AngMomTensor.zero)
              (FourVec.sub (initialBHFourMom M) (emittedNullFourMom w s c)))
            ≤ (M * M - 2 * M * w) * (M * M - 2 * M * w) * (M * M - 2 * M * w)) :
    2 * M * w < M * M - J := by
  have hle : 2 * M * w ≤ M * M - J :=
    polar_frequency_ceiling M J w s c hsc (by grind) hMf hsub
  have hpl := pauli_lubanski_swave_spacelike_sq M J w s c hsc
  dsimp at hpl
  rw [hpl] at hsub
  have hJ2 : 0 < J * J := OrderedRing.mul_pos hJ hJ
  have hw2 : 0 < w * w := OrderedRing.mul_pos hw hw
  have hws : 0 < w * w * (s * s) := OrderedRing.mul_pos hw2 hs2
  have hterm : 0 < J * J * (w * w * (s * s)) := OrderedRing.mul_pos hJ2 hws
  by_cases heq : 2 * M * w = M * M - J
  · exfalso
    have hX : M * M - 2 * M * w = J := by grind
    rw [hX] at hsub
    grind
  · grind

end KerrRecoil
