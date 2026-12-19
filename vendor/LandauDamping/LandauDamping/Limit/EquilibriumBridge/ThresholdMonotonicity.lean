import LandauDamping.Gevrey.GlobalClosure.Main

/-! # Monotonicity of the source-construction threshold

These lemmas expose only the dependence on the background constant that is needed to replace the
literal equilibrium norm by a uniform analytic upper bound.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry

noncomputable section

variable {d : ℕ}

/-- The energy constant is monotone in its background coefficient. -/
theorem KEnerAt_mono_Cstar (d : ℕ) (P : LDParameters d)
    {Cstar₁ Cstar₂ Cb1 C_R gamma : ℝ} (hstar : Cstar₁ ≤ Cstar₂)
    (hCb1 : 0 ≤ Cb1) :
    KEnerAt d P Cstar₁ Cb1 C_R gamma ≤ KEnerAt d P Cstar₂ Cb1 C_R gamma := by
  unfold KEnerAt KEner
  have hNm : (0 : ℝ) ≤ Nonlinear.Nm d (Nat.floor P.m) := by positivity
  have hKR : (0 : ℝ) ≤ Density.KRho d P C_R gamma :=
    (Density.KRho_pos d P C_R gamma).le
  gcongr

/-- Increasing the nonnegative background constant can only decrease the closure threshold.
All other arguments are held fixed at the exact `epsStarAt` formula. -/
theorem epsStarAt_antitone_Cstar (d : ℕ) (P : LDParameters d)
    {Cstar₁ Cstar₂ Csharp Cflat CT Cb1 Cb2 C_R gamma C_W CHL : ℝ}
    (hstar₁ : 0 ≤ Cstar₁) (hstar₂ : 0 ≤ Cstar₂) (hstar : Cstar₁ ≤ Cstar₂)
    (hCb1 : 0 ≤ Cb1) (hCflat : 0 < Cflat) (hCT : 0 < CT)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hCR : 0 ≤ C_R) (hg : 0 < gamma) (hCW : 0 < C_W) (hCHL : 0 ≤ CHL) :
    epsStarAt d P Cstar₂ Csharp Cflat CT Cb1 Cb2 C_R gamma C_W CHL ≤
      epsStarAt d P Cstar₁ Csharp Cflat CT Cb1 Cb2 C_R gamma C_W CHL := by
  have hKE := KEnerAt_mono_Cstar d P (C_R := C_R) (gamma := gamma) hstar hCb1
  have hKE₁ : 0 < KEnerAt d P Cstar₁ Cb1 C_R gamma :=
    lt_of_lt_of_le zero_lt_one (one_le_KEnerAt d P C_R gamma hstar₁ hCb1)
  have hKE₂ : 0 < KEnerAt d P Cstar₂ Cb1 C_R gamma :=
    lt_of_lt_of_le zero_lt_one (one_le_KEnerAt d P C_R gamma hstar₂ hCb1)
  have hlam : 0 < lam P 0 := (lamInf_pos P).trans (lamInf_lt_lam P 0)
  have haclam : 0 < P.a * P.delta := a_mul_delta_pos P
  have hCres : 0 ≤ Volterra.Resolvent.Cres P C_R gamma :=
    Volterra.Resolvent.Cres_nonneg P hCR hg
  have hCnl : 0 < Density.Cnl d (Nat.floor P.m) P C_W :=
    Density.Cnl_pos d _ P hq has hCW
  unfold epsStarAt epsStar
  gcongr

end

end LandauDamping.Limit
