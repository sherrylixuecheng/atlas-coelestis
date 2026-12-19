import Coelestis.ParticlePhysics.YangMillsBianchi

open Coelestis.ParticlePhysics

example : ymJetCurvature (R := ℤ) (fun _ => 0) (fun i _ => if i = 0 then 2 else 0) 0 1 = 2 := by
  norm_num [ymJetCurvature]

example : ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      0 1 2 +
    ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      1 2 0 +
    ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      2 0 1 = 0 :=
  ym_jet_bianchi (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3) (fun _ _ _ => rfl)
