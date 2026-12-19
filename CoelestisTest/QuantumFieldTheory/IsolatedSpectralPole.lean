import Coelestis.QuantumFieldTheory.IsolatedSpectralPole

open Coelestis.QuantumFieldTheory


open MeasureTheory

example : scalarSpectralResolvent (Measure.dirac 1) 2 = 1 := by
  norm_num [scalarSpectralResolvent]
