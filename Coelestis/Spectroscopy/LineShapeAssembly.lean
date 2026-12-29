import Coelestis.Spectroscopy.KuboOrnsteinUhlenbeckLineShape
import Coelestis.Spectroscopy.KuboGaussianCovarianceContinuity
import Coelestis.Spectroscopy.StationaryWienerKhinchin
import Coelestis.Spectroscopy.QuantumDipolePropagator
import Coelestis.Spectroscopy.QuantumDipoleCosDrive

/-!
# SP-13 · Line-shape assembly

Collects the existing results for the line shape as the Fourier transform of the dipole
autocorrelation: the Kubo Gaussian line shape (exponential and general continuous-path covariance,
with the Ornstein–Uhlenbeck witness), the model-free Wiener–Khinchin limit, and the
finite-dimensional quantum dipole line shape with detailed balance, the KMS condition and the
first-order Dyson term of the driven propagator, for the rotating-wave and the Hermitian cosine drive.
The imported modules state the assumptions and contain the component arguments and tests.
-/
