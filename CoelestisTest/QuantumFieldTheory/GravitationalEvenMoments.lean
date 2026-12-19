import Coelestis.QuantumFieldTheory.GravitationalEvenMoments

open Coelestis.QuantumFieldTheory

open GravBootstrap

example (S : Spectrum 4) : gravEvenMoment S 0 = S.g0 :=
  (grav_even_moment_initial S).1

example (S : Spectrum 4) :
    gravEvenMoment S 3 ^ 2 ≤ gravEvenMoment S 2 * gravEvenMoment S 4 :=
  grav_even_moment_odd_logconvex S 1
