import Coelestis.Spectroscopy.DipoleHermitianWindowLimit
open MeasureTheory Filter Complex
open scoped Topology FourierTransform
set_option autoImplicit false
namespace Coelestis.Spectroscopy
example : dipoleLagWindow 0 0 = 1 := by simp [dipoleLagWindow]
end Coelestis.Spectroscopy
