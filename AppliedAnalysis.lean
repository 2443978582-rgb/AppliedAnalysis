/-
# AppliedAnalysis

A formalization library for applied analysis (a minimal closed loop of the Tau Ceti-style AI collaborative workflow).
The current sole roadmap: the Laplace method and asymptotic expansions.

This file is the library root. As roadmap modules are implemented, add the corresponding `import` statements here.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import AppliedAnalysis.LaplaceMethod.Defs
import AppliedAnalysis.LaplaceMethod.Basic
import AppliedAnalysis.LaplaceMethod.Elementary
import AppliedAnalysis.LaplaceMethod.Bound
import AppliedAnalysis.LaplaceMethod.Watson
import AppliedAnalysis.LaplaceMethod.Method
import AppliedAnalysis.LaplaceMethod.Applications
import AppliedAnalysis.LaplaceMethod.Transform
import AppliedAnalysis.LaplaceMethod.Remainder
import AppliedAnalysis.LaplaceMethod.SecondOrder