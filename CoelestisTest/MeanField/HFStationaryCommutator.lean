import Coelestis.MeanField.HFStationaryCommutator

/-! # The zero Hamiltonian allows every infinitesimal orbital generator. -/
namespace CoelestisTest.MeanField

open Coelestis.MeanField QM.ManyBody Matrix

example (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : Kᴴ = -K) :
    (trace ((fockMat 0 0 0 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
      (K * 0 - 0 * K))).re = 0 := by
  exact (hf_rotational_stationarity_iff (P := (0 : Matrix (Fin 2) (Fin 2) ℂ))
    isHermitian_zero 0 0 isHermitian_zero isHermitian_zero).2 (by simp) K hK

end CoelestisTest.MeanField
