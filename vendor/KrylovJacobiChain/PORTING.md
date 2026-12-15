# KrylovJacobiChain

https://github.com/LeoLam233/krylov-purification-comparisons/tree/3186316e940728b765d468bcd42c7137e64f8d82, v0.2.0, MIT. The original relative source path is formalization/Krylov/Qubit.lean. The only selected module depends directly on Mathlib. The port removes the obsolete explicit scalar argument from the four matrix-exponential occurrences; the same complex algebra exponential is inferred by Lean. See atlas-v4.37.patch. The actual fixer is GPT-6.1 Sol medium. Both selected targets passed the standard propext, Classical.choice and Quot.sound audit.
