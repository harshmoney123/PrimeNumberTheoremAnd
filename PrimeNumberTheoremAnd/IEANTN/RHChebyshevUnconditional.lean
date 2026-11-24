module

public import PrimeNumberTheoremAnd.IEANTN.RHChebyshev
public import PrimeNumberTheoremAnd.ZeroWindow.ZetaCountingWindow

/-!
# Von Koch's bound without a Riemann–von Mangoldt hypothesis

`PrimeNumberTheoremAnd.IEANTN.RHChebyshev` derives von Koch's bound
`ψ x - x = O(√x * (log x) ^ 2)` and its prime-gap consequences under the Riemann Hypothesis from
two further hypotheses: a bounded form of the truncated explicit formula for `ψ`
(`PsiSymmetricExplicitFormulaBound C`) and a Riemann–von Mangoldt estimate with explicit constants
(`riemannZeta.Riemann_vonMangoldt_bound b₁ b₂ b₃`).

The Riemann–von Mangoldt estimate enters that argument only through the number of zeros with
height in a unit interval, `riemannZeta.N (T + 1) - riemannZeta.N T ≤ A * Real.log (T + 2)` for
`T ≥ 2`. That unit-window count is proved with no hypothesis in
`PrimeNumberTheoremAnd.ZeroWindow.ZetaCountingWindow` (`riemannZeta.N_add_one_sub_N_le_log`).
This file feeds it into the `_of_window_count` versions of the results of `RHChebyshev`, which
removes the Riemann–von Mangoldt hypothesis from each of them.

The price is that the constants are no longer explicit: `riemannZeta.N_add_one_sub_N_le_log` only
asserts that some constant `A > 0` exists, so the bounds on sums over zeros are stated here with
an existential constant instead of `1 + 2 * b₁ + 2 * b₂ + 2 * b₃ / Real.log 2`.

## Main results

* `riemannZeta.exists_zeroes_sum_Ico_nat_le`, `riemannZeta.exists_zeroes_sum_inv_im_le`: the
  count of zeros with height in `[k, k + 1)` and the sum of `1 / |Im ρ|` over the zeros with
  height in `[2, n)`, with no hypothesis.
* `psi_sub_self_isBigO_of_RH_of_explicit_formula_zeroes_sum`,
  `psi_sub_self_isBigO_of_RH_of_symmetric_explicit_formula`: von Koch's bound from the Riemann
  Hypothesis and an explicit-formula bound alone.
* `PsiSymmetricExplicitFormulaBound.rhPsiVonKochBound`,
  `PsiSymmetricExplicitFormulaBound.rhThetaVonKochBound`,
  `PsiSymmetricExplicitFormulaBound.exists_prime_lt_gap`: the headline statements for `ψ`, for `θ`
  and for prime gaps.

The results about `ψ`, `θ` and prime gaps still assume the Riemann Hypothesis and the
explicit-formula bound `PsiSymmetricExplicitFormulaBound C`, which is not proved in this project.
-/

@[expose] public section

open Real Filter Asymptotics
open scoped Chebyshev

blueprint_comment /--
\section{Von Koch's bound without a Riemann--von Mangoldt hypothesis}\label{rh-chebyshev-unconditional-sec}

The Riemann--von Mangoldt estimate enters the results of the previous section only through the
bound $N(T+1)-N(T) \le A\log(T+2)$ for $T \ge 2$. That bound holds with no hypothesis, for some
constant $A>0$ that is not made explicit. This section substitutes it, which removes the
Riemann--von Mangoldt hypothesis and makes the constants existential. The Riemann Hypothesis and
the bounded explicit formula for $\psi$ remain hypotheses.
-/

/-- The number of zeros of `riemannZeta` (with multiplicity) with height in `[k, k + 1)` is at
most `A * log (k + 2)` for every integer `k ≥ 2`, for some constant `A > 0`. No hypothesis is
needed; this is `riemannZeta.zeroes_sum_Ico_nat_le` with the Riemann–von Mangoldt estimate
replaced by `riemannZeta.N_add_one_sub_N_le_log`. -/
@[blueprint
  "rh-zeroes-sum-window-le-unconditional"
  (title := "Zeros with height in $[k,k+1)$, with no hypothesis")
  (statement := /-- There is a constant $A>0$ such that for every integer $k\ge2$ the number of
  zeros of $\zeta$ (with multiplicity) with $k\le\Im\rho<k+1$ is at most $A\log(k+2)$. -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-zeroes-sum-window-le-of-window-count"])
  (latexEnv := "lemma")]
theorem riemannZeta.exists_zeroes_sum_Ico_nat_le :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 2 ≤ k →
      zeroes_sum (Set.univ : Set ℝ) (Set.Ico (k : ℝ) (k + 1)) (fun _ ↦ (1 : ℝ)) ≤
        A * log (k + 2) := by
  obtain ⟨A, hA, hW⟩ := N_add_one_sub_N_le_log
  exact ⟨A, hA, fun _ hk => zeroes_sum_Ico_nat_le_of_window_count hW hk⟩

/-- The sum of `1 / |Im ρ|` over the zeros of `riemannZeta` (with multiplicity) with height in
`[2, n)` is at most `A * log (n + 2) * (1 + log n)` for every integer `n ≥ 2`, for some constant
`A > 0`. No hypothesis is needed; this is `riemannZeta.zeroes_sum_inv_im_le` with the
Riemann–von Mangoldt estimate replaced by `riemannZeta.N_add_one_sub_N_le_log`. -/
@[blueprint
  "rh-zeroes-sum-inv-im-le-unconditional"
  (title := "$\\sum_\\rho 1/|\\Im\\rho|$ over zeros of height in $[2,n)$, with no hypothesis")
  (statement := /-- There is a constant $A>0$ such that for every integer $n\ge2$ the sum over
  the zeros $\rho$ of $\zeta$ (with multiplicity) with $2\le\Im\rho<n$ satisfies
  \[ \sum_\rho \frac1{|\Im\rho|} \le A\log(n+2)(1+\log n). \] -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-zeroes-sum-inv-im-le-of-window-count"])
  (latexEnv := "lemma")]
theorem riemannZeta.exists_zeroes_sum_inv_im_le :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      zeroes_sum (Set.univ : Set ℝ) (Set.Ico (2 : ℝ) n) (fun ρ ↦ 1 / |ρ.im|) ≤
        A * log (n + 2) * (1 + log n) := by
  obtain ⟨A, hA, hW⟩ := N_add_one_sub_N_le_log
  exact ⟨A, hA, fun _ hn => zeroes_sum_inv_im_le_of_window_count hA.le hW hn⟩

/-- Von Koch's bound `ψ x - x = O(√x * (log x) ^ 2)` from the Riemann Hypothesis and an
explicit-formula bound over the zeros with height in `[2, ⌊√x⌋₊)`. This is
`psi_sub_self_isBigO_of_explicit_formula_zeroes_sum` without its Riemann–von Mangoldt
hypothesis. The explicit-formula bound `hexp` is a hypothesis, not proved here. -/
@[blueprint
  "rh-psi-von-koch-of-rh-of-explicit-formula-zeroes-sum"
  (title := "Von Koch from an explicit-formula bound, without an RvM estimate")
  (statement := /-- Assume RH. Suppose that for $x\ge16$ and $n=\lfloor\sqrt{x}\rfloor$,
  \[ |\psi(x)-x| \le 2\sum_{2\le\Im\rho<n}\Bigl|\frac{x^\rho}{\rho}\Bigr| + C\sqrt{x}\log^2 x \]
  (sum over zeros with multiplicity; the factor $2$ accounts for the conjugate zeros, and the
  zeros of height $<2$ together with the truncation tail are absorbed in $C\sqrt{x}\log^2 x$).
  Then $\psi(x)=x+O(\sqrt{x}\log^2 x)$. The explicit-formula hypothesis is \emph{not} proved
  here; no Riemann--von Mangoldt estimate is assumed. -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-psi-von-koch-of-explicit-formula-zeroes-sum-of-window-count"])
  (latexEnv := "theorem")]
theorem psi_sub_self_isBigO_of_RH_of_explicit_formula_zeroes_sum (RH : RiemannHypothesis)
    {C : ℝ}
    (hexp : ∀ x : ℝ, 16 ≤ x →
      |ψ x - x| ≤ 2 * riemannZeta.zeroes_sum (Set.univ : Set ℝ) (Set.Ico (2 : ℝ) ⌊√x⌋₊)
        (fun ρ ↦ ‖(x : ℂ) ^ ρ / ρ‖) + C * (√x * (log x) ^ 2)) :
    (fun x : ℝ ↦ ψ x - x) =O[atTop] fun x : ℝ ↦ √x * (log x) ^ 2 := by
  obtain ⟨A, hA, hW⟩ := riemannZeta.N_add_one_sub_N_le_log
  exact psi_sub_self_isBigO_of_explicit_formula_zeroes_sum_of_window_count RH hA.le hW hexp

/-- Von Koch's bound `ψ x - x = O(√x * (log x) ^ 2)` from the Riemann Hypothesis and an
explicit-formula bound over the zeros with `2 ≤ |Im ρ| < ⌊√x⌋₊`. This is
`psi_sub_self_isBigO_of_symmetric_explicit_formula` without its Riemann–von Mangoldt hypothesis.
The explicit-formula bound `hexp` is a hypothesis, not proved here. -/
@[blueprint
  "rh-psi-von-koch-of-rh-of-symmetric-explicit-formula"
  (title := "Von Koch from a symmetric explicit-formula bound, without an RvM estimate")
  (statement := /-- Assume RH. Suppose that for $x\ge16$ and $n=\lfloor\sqrt{x}\rfloor$,
  \[ |\psi(x)-x| \le \sum_{2\le|\Im\rho|<n}\Bigl|\frac{x^\rho}{\rho}\Bigr|
     + C\sqrt{x}\log^2 x \]
  (sum over all zeros of both signs of height, with multiplicity). Then
  $\psi(x)=x+O(\sqrt{x}\log^2 x)$. The explicit-formula hypothesis is \emph{not} proved here;
  no Riemann--von Mangoldt estimate is assumed. -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-psi-von-koch-of-symmetric-explicit-formula-of-window-count"])
  (latexEnv := "theorem")]
theorem psi_sub_self_isBigO_of_RH_of_symmetric_explicit_formula (RH : RiemannHypothesis)
    {C : ℝ}
    (hexp : ∀ x : ℝ, 16 ≤ x →
      |ψ x - x| ≤ riemannZeta.zeroes_sum (Set.univ : Set ℝ)
        {t : ℝ | 2 ≤ |t| ∧ |t| < (⌊√x⌋₊ : ℝ)} (fun ρ ↦ ‖(x : ℂ) ^ ρ / ρ‖) +
        C * (√x * (log x) ^ 2)) :
    (fun x : ℝ ↦ ψ x - x) =O[atTop] fun x : ℝ ↦ √x * (log x) ^ 2 := by
  obtain ⟨A, hA, hW⟩ := riemannZeta.N_add_one_sub_N_le_log
  exact psi_sub_self_isBigO_of_symmetric_explicit_formula_of_window_count RH hA.le hW hexp

/-- Von Koch's bound for `ψ` under the Riemann Hypothesis, from the bounded explicit formula
alone. This is `RHPsiVonKochBound_of_explicit_formula` without its Riemann–von Mangoldt
hypothesis. The conclusion `RHPsiVonKochBound` is itself the implication from the Riemann
Hypothesis, and `PsiSymmetricExplicitFormulaBound C` is a hypothesis, not proved here. -/
@[blueprint
  "rh-psi-von-koch-of-explicit-formula-bound"
  (title := "Von Koch's bound from the explicit-formula bound alone")
  (statement := /-- If the bounded explicit formula holds for some $C$, then von Koch's bound
  $\psi(x)=x+O(\sqrt{x}\log^2x)$ holds under RH. No Riemann--von Mangoldt estimate is assumed;
  the bounded explicit formula is \emph{not} proved here. -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-psi-von-koch-of-explicit-formula-bound-of-window-count",
    "rh-psi-explicit-formula-bound", "rh-psi-von-koch-bound"])
  (latexEnv := "theorem")]
theorem PsiSymmetricExplicitFormulaBound.rhPsiVonKochBound {C : ℝ}
    (hE : PsiSymmetricExplicitFormulaBound C) : RHPsiVonKochBound := by
  obtain ⟨A, hA, hW⟩ := riemannZeta.N_add_one_sub_N_le_log
  exact RHPsiVonKochBound_of_explicit_formula_of_window_count hA.le hW hE

/-- Von Koch's bound for `θ` under the Riemann Hypothesis, from the bounded explicit formula
alone. This is `RHThetaVonKochBound_of_explicit_formula` without its Riemann–von Mangoldt
hypothesis. The conclusion `RHThetaVonKochBound` is itself the implication from the Riemann
Hypothesis, and `PsiSymmetricExplicitFormulaBound C` is a hypothesis, not proved here. -/
@[blueprint
  "rh-theta-von-koch-of-explicit-formula-bound"
  (title := "Von Koch's bound for $\\theta$ from the explicit-formula bound alone")
  (statement := /-- If the bounded explicit formula holds for some $C$, then
  $\theta(x)=x+O(\sqrt{x}\log^2x)$ holds under RH. No Riemann--von Mangoldt estimate is assumed;
  the bounded explicit formula is \emph{not} proved here. -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-theta-von-koch-of-explicit-formula-bound-of-window-count",
    "rh-psi-explicit-formula-bound", "rh-theta-von-koch-bound"])
  (latexEnv := "theorem")]
theorem PsiSymmetricExplicitFormulaBound.rhThetaVonKochBound {C : ℝ}
    (hE : PsiSymmetricExplicitFormulaBound C) : RHThetaVonKochBound := by
  obtain ⟨A, hA, hW⟩ := riemannZeta.N_add_one_sub_N_le_log
  exact RHThetaVonKochBound_of_explicit_formula_of_window_count hA.le hW hE

/-- Under the Riemann Hypothesis and the bounded explicit formula, every sufficiently large prime
`q` has a smaller prime `p` with `q - p < K * (√q * (log q) ^ 2) + 1`. This is
`RH_prime_gap_of_explicit_formula` without its Riemann–von Mangoldt hypothesis.
`PsiSymmetricExplicitFormulaBound C` is a hypothesis, not proved here. -/
@[blueprint
  "rh-prime-gap-of-explicit-formula-bound"
  (title := "Prime gaps from the explicit-formula bound alone, under RH")
  (statement := /-- Assume the bounded explicit formula for $\psi$ holds for some $C$. Then under
  RH there is $K\ge0$ such that for every sufficiently large prime $q$ there is a prime $p<q$
  with $q-p<K\sqrt{q}\log^2q+1$. No Riemann--von Mangoldt estimate is assumed; the bounded
  explicit formula is \emph{not} proved here. -/)
  (proof := /-- Apply the unit-window version; the bound $N(T+1)-N(T)\le A\log(T+2)$ for
  $T\ge2$ holds with no hypothesis. -/)
  (uses := ["rh-prime-gap-of-explicit-formula-of-window-count",
    "rh-psi-explicit-formula-bound"])
  (latexEnv := "theorem")]
theorem PsiSymmetricExplicitFormulaBound.exists_prime_lt_gap {C : ℝ}
    (hE : PsiSymmetricExplicitFormulaBound C) (RH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
      ∃ p : ℕ, p.Prime ∧ p < q ∧ (q : ℝ) - p < K * (√q * (log q) ^ 2) + 1 := by
  obtain ⟨A, hA, hW⟩ := riemannZeta.N_add_one_sub_N_le_log
  exact RH_prime_gap_of_explicit_formula_of_window_count hA.le hW hE RH
