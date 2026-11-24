module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# The function `psi0`: a twisted von Mangoldt sum with its main term removed

`Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u` is `∑_{n ≤ u} Λ(n) χ(n)`, minus `u` when `χ` is the trivial
character. For the trivial character modulo `1` it is `ψ(u) - u`, with `ψ` the Chebyshev function. It is the quantity
that `TruncatedExplicitFormula` expresses as a sum over the zeros of `L(s, χ)`.

`abelian₂ n` is the von Mangoldt function `Λ(n)` as a real number; `psi0` is written with it. The file holds these two
definitions and nothing else.
-/

@[expose] public section

noncomputable section

namespace Formalism.MainNotions.GlobalTheoryTheory

abbrev abelian₂ (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ)

open Classical in

def psi0 {N : ℕ} (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (abelian₂ n : ℂ) * χ (n : ZMod N)) - (if χ = 1 then (u : ℂ) else 0)

end Formalism.MainNotions.GlobalTheoryTheory

end
