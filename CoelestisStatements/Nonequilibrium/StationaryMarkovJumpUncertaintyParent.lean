import CoelestisStatements.Nonequilibrium.MarkovJumpParentAssembly
import CoelestisStatements.Nonequilibrium.MarkovJumpLongTimeUncertainty
import CoelestisStatements.Nonequilibrium.MarkovJumpCurrentParabola
import CoelestisStatements.Nonequilibrium.MarkovJumpCurrentAsymptoticParabola
import CoelestisStatements.Nonequilibrium.MarkovJumpEmpiricalCurrentLDP

/-!
# NE-16 · Thermodynamic uncertainty for finite stationary Markov jump currents

The starting law is stationary for a finite irreducible generator with reciprocal
positive rates, and the current increments are antisymmetric. Poisson uniformization
at a clock rate covering the escape rates gives the stochastic skeleton and identifies
its tilted moment generating function. The finite-time variance bound, the stationary
variance-rate bound and the finite-time exponential-moment estimates all use this current.

The probability measure for the empirical current is the Poisson mixture of the same
finite path laws, with the accumulated current divided by time. Its exponential-moment
identity identifies its scaled log moment generating function with the tilted calculation.
For a nonzero stationary mean, its Legendre transform gives the good scalar large-deviation
rate and satisfies the dissipation parabola. The statements concern finite-state jump
generators and the scalar laws at each time.

Catalogue id: NE-16.
-/
