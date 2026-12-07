module

public import PrimeNumberTheoremAnd.ExplicitFormula.TruncatedExplicitFormula
public import PrimeNumberTheoremAnd.IEANTN.RHChebyshevUnconditional

/-!
# Von Koch's bound under the Riemann Hypothesis

`PrimeNumberTheoremAnd.IEANTN.RHChebyshevUnconditional` derives von Koch's bound
`ψ x - x = O(√x * (log x) ^ 2)`, its form for `θ` and a prime-gap consequence from the Riemann
Hypothesis and one further hypothesis, the bounded explicit formula
`PsiSymmetricExplicitFormulaBound C`. This file proves that hypothesis under the Riemann
Hypothesis, from the truncated explicit formula
`GlobalTheory.ExplicitFormula.truncated_explicit_formula`, so the three results depend on the
Riemann Hypothesis alone.

## Route

* `Formalism.MainNotions.GlobalTheoryTheory.psi0_one_modOne`: for the trivial character modulo
  `1`, `psi0 1 u` is `ψ u - u`.
* `riemannZeta.truncated_explicit_formula`: the truncated explicit formula for `ψ` and
  `riemannZeta`, which is the case of the trivial character modulo `1`.
* `riemannZeta.zeroes_sum_abs_im_eq_sum_analyticOrderNatAt`: a zero of height at least `a > 0` in
  absolute value lies in the open critical strip and is not the pole, so `riemannZeta.zeroes_sum`
  over the heights `a ≤ |t| < b` is the finite sum, over the zeros in the open critical strip with
  `a ≤ |Im ρ| < b`, weighted by `analyticOrderNatAt riemannZeta ρ`.
* `RiemannHypothesis.exists_psiSymmetricExplicitFormulaBound`: for `x ≥ 16` take `u = x` and
  `T = ⌊√x⌋₊` in the truncated explicit formula. The triangle inequality bounds `|ψ x - x|` by
  the sum of `‖x ^ ρ / ρ‖` over the zeros with `|Im ρ| < T`, plus the error term. The zeros with
  `2 ≤ |Im ρ| < T` give the `riemannZeta.zeroes_sum` of `PsiSymmetricExplicitFormulaBound`. The
  zeros with `|Im ρ| < 2` are finitely many and do not depend on `x`; under the Riemann Hypothesis
  each contributes `√x / ‖ρ‖`, so together they contribute a constant times `√x`. This is the only
  place where the Riemann Hypothesis is used. The error term is at most a constant times
  `√x * (log x) ^ 2` because `√x / 2 ≤ T ≤ √x`.

## Main results

* `rhPsiVonKochBound : RHPsiVonKochBound`: under the Riemann Hypothesis,
  `ψ x - x = O(√x * (log x) ^ 2)`.
* `rhThetaVonKochBound : RHThetaVonKochBound`: the same for `θ`.
* `RiemannHypothesis.exists_prime_lt_gap`: under the Riemann Hypothesis, every sufficiently large
  prime `q` has a smaller prime `p` with `q - p < K * (√q * (log q) ^ 2) + 1`.
-/

@[expose] public section

open Real Filter Asymptotics
open scoped Chebyshev

blueprint_comment /--
\section{Von Koch's bound under the Riemann Hypothesis}\label{rh-von-koch-sec}

The bounded explicit formula for $\psi$, the last hypothesis of the previous section, follows
under the Riemann Hypothesis from the truncated explicit formula. Von Koch's bound, its form for
$\theta$ and the prime-gap consequence then depend on the Riemann Hypothesis alone.
-/

/-- For the trivial character modulo `1`, `psi0` is `ψ u - u`, with `ψ` the Chebyshev function. -/
@[blueprint
  "psi0-one-mod-one"
  (title := "The twisted von Mangoldt sum of the trivial character modulo $1$")
  (statement := /-- For the trivial character $\chi$ modulo $1$ and real $u$,
  $\sum_{1\le n\le u}\Lambda(n)\chi(n) - u = \psi(u)-u$. -/)
  (proof := /-- $\chi(n)=1$ for every $n$, and $\psi(u)=\sum_{0<n\le u}\Lambda(n)$. -/)
  (latexEnv := "lemma")]
theorem Formalism.MainNotions.GlobalTheoryTheory.psi0_one_modOne (u : ℝ) :
    psi0 (1 : DirichletCharacter ℂ 1) u = ((ψ u - u : ℝ) : ℂ) := by
  have hψ : ψ u = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n := by
    simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]
  simp [psi0, hψ]

/-- The truncated explicit formula for the Chebyshev function `ψ` and `riemannZeta`: the case of
the trivial character modulo `1` of `GlobalTheory.ExplicitFormula.truncated_explicit_formula`.
For `2 ≤ T ≤ u` the zeros in the open critical strip with `|Im ρ| < T` are finitely many, and
`ψ u - u` plus the sum of `u ^ ρ / ρ` over them, with multiplicity, is at most
`C * (u * (log (u * T)) ^ 2 / T + log u + K)` in norm, where `K` is the sum of `1 / ‖ρ‖` over the
zeros with `|Im ρ| < 1`, with multiplicity. -/
@[blueprint
  "riemann-zeta-truncated-explicit-formula"
  (title := "Truncated explicit formula for $\\psi$")
  (statement := /-- There is a constant $C>0$ such that for all real $2\le T\le u$ the zeros
  $\rho$ of $\zeta$ with $0<\Re\rho<1$ and $|\Im\rho|<T$ are finitely many and
  \[ \Bigl|\psi(u)-u+\sum_{|\Im\rho|<T}\frac{u^\rho}{\rho}\Bigr| \le
     C\Bigl(\frac{u\log^2(uT)}{T}+\log u+\sum_{|\Im\rho|<1}\frac1{|\rho|}\Bigr), \]
  both sums running over the zeros in the open critical strip, with multiplicity. -/)
  (proof := /-- This is the truncated explicit formula for a primitive Dirichlet character, for
  the trivial character modulo $1$, whose $L$-function is $\zeta$. -/)
  (uses := ["psi0-one-mod-one"])
  (latexEnv := "theorem")]
theorem riemannZeta.truncated_explicit_formula : ∃ C : ℝ, 0 < C ∧ ∀ u T : ℝ, 2 ≤ T → T ≤ u →
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ riemannZeta ρ = 0}.Finite ∧
    ‖((ψ u - u : ℝ) : ℂ)
        + ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ riemannZeta ρ = 0},
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((u : ℂ) ^ ρ / ρ)‖
      ≤ C * (u * log (u * T) ^ 2 / T + log u
        + ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 ∧ riemannZeta ρ = 0},
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖) := by
  obtain ⟨C, hC, h⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  refine ⟨C, hC, fun u T hT hTu => ?_⟩
  have h1 := h 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    u T hT hTu
  rw [Formalism.MainNotions.GlobalTheoryTheory.psi0_one_modOne] at h1
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

/-- For `a > 0`, the sum `riemannZeta.zeroes_sum` over the zeros with `a ≤ |Im ρ| < b` is the
finite sum over the zeros in the open critical strip with `a ≤ |Im ρ| < b`, weighted by
`analyticOrderNatAt riemannZeta ρ`. A zero of non-zero height lies in the open critical strip and
is not the pole, where `riemannZeta.order` is the analytic order. -/
@[blueprint
  "rh-zeroes-sum-abs-im-eq-sum-analytic-order"
  (title := "Zeros in a symmetric height window as zeros of the critical strip")
  (statement := /-- Let $0<a$ and let $b$ be real. The sum of $f$ over the zeros of $\zeta$
  (with multiplicity) with $a\le|\Im\rho|<b$ equals the finite sum of $f(\rho)$ times the order
  of vanishing of $\zeta$ at $\rho$, over the zeros with $0<\Re\rho<1$ and $a\le|\Im\rho|<b$. -/)
  (proof := /-- A zero with $\Im\rho\ne0$ has $0<\Re\rho<1$ and is not the pole $1$, where the
  meromorphic order of $\zeta$ is its order of vanishing. -/)
  (latexEnv := "lemma")]
lemma riemannZeta.zeroes_sum_abs_im_eq_sum_analyticOrderNatAt {a b : ℝ} (ha : 0 < a) (f : ℂ → ℝ)
    (hfin : {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < b ∧ riemannZeta ρ = 0}.Finite) :
    zeroes_sum (Set.univ : Set ℝ) {t : ℝ | a ≤ |t| ∧ |t| < b} f =
      ∑ ρ ∈ hfin.toFinset with a ≤ |ρ.im|,
        f ρ * ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
  have hmem : ∀ z : ℂ, z ∈ zeroes_rect (Set.univ : Set ℝ) {t : ℝ | a ≤ |t| ∧ |t| < b} ↔
      (0 < z.re ∧ z.re < 1 ∧ |z.im| < b ∧ riemannZeta z = 0) ∧ a ≤ |z.im| := by
    intro z
    constructor
    · rintro ⟨-, ⟨h1, h2⟩, hz⟩
      have hz' : riemannZeta z = 0 := hz
      have him : z.im ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith
      refine ⟨⟨?_, ?_, h2, hz'⟩, h1⟩
      · by_contra hre
        exact Kadiri.riemannZeta_ne_zero_of_re_nonpos_im_ne_zero (not_lt.mp hre) him hz'
      · by_contra hre
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hre) hz'
    · rintro ⟨⟨-, -, h2, hz⟩, h1⟩
      exact ⟨Set.mem_univ _, ⟨h1, h2⟩, hz⟩
  have hJ : (zeroes_rect (Set.univ : Set ℝ) {t : ℝ | a ≤ |t| ∧ |t| < b}).Finite :=
    hfin.subset fun z hz => ((hmem z).mp hz).1
  have hfs : hJ.toFinset = hfin.toFinset.filter fun ρ => a ≤ |ρ.im| := by
    ext z
    rw [Set.Finite.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact hmem z
  rw [zeroes_sum_eq_finset _ _ _ hJ, hfs]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' := (Finset.mem_filter.mp hρ).1
  rw [Set.Finite.mem_toFinset] at hρ'
  have hne : ρ ≠ 1 := fun h1 => by
    have := hρ'.2.1
    rw [h1, Complex.one_re] at this
    exact lt_irrefl _ this
  rw [order_eq_analyticOrderNatAt hne, Int.cast_natCast]

/-- Under the Riemann Hypothesis the bounded explicit formula for `ψ` holds for some constant:
for all `x ≥ 16`, `|ψ x - x|` is at most the sum of `‖x ^ ρ / ρ‖` over the zeros with
`2 ≤ |Im ρ| < ⌊√x⌋₊`, with multiplicity, plus `C * (√x * (log x) ^ 2)`. The Riemann Hypothesis
is used for the zeros with `|Im ρ| < 2`, each of which contributes `√x / ‖ρ‖`. -/
@[blueprint
  "rh-psi-explicit-formula-bound-of-rh"
  (title := "The bounded explicit formula for $\\psi$ under RH")
  (statement := /-- Assume RH. Then there is a constant $C$ such that for all $x\ge16$,
  \[ |\psi(x)-x| \le \sum_{2\le|\Im\rho|<\lfloor\sqrt{x}\rfloor}\Bigl|\frac{x^\rho}{\rho}\Bigr|
     + C\sqrt{x}\log^2 x, \]
  the sum running over the zeros of $\zeta$ with multiplicity. -/)
  (proof := /-- Apply the truncated explicit formula with $u=x$ and $T=\lfloor\sqrt{x}\rfloor$,
  so that $\sqrt{x}/2\le T\le\sqrt{x}$, and the triangle inequality. The zeros with
  $2\le|\Im\rho|<T$ give the sum. The zeros with $|\Im\rho|<2$ are finitely many, independently of
  $x$, and under RH each contributes $\sqrt{x}/|\rho|$. The error term is at most
  $C_0\bigl(\tfrac92\sqrt{x}\log^2x+\log x+K\bigr)$ with $K$ independent of $x$, because
  $x/T\le2\sqrt{x}$ and $\log(xT)\le\tfrac32\log x$. -/)
  (uses := ["riemann-zeta-truncated-explicit-formula",
    "rh-zeroes-sum-abs-im-eq-sum-analytic-order", "rh-norm-cpow-div-zero",
    "rh-psi-explicit-formula-bound"])
  (latexEnv := "theorem")]
theorem RiemannHypothesis.exists_psiSymmetricExplicitFormulaBound (RH : RiemannHypothesis) :
    ∃ C : ℝ, PsiSymmetricExplicitFormulaBound C := by
  obtain ⟨C₀, hC₀, h⟩ := riemannZeta.truncated_explicit_formula
  -- the zeros of height below `2`, and the two constants that do not depend on `x`
  have hS2 : {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 2 ∧ riemannZeta ρ = 0}.Finite :=
    (h 2 2 le_rfl le_rfl).1
  set K₁ : ℝ := ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 ∧ riemannZeta ρ = 0},
    ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖
  have hK₁0 : 0 ≤ K₁ := finsum_nonneg fun ρ => finsum_nonneg fun _ => by positivity
  set K₂ : ℝ := ∑ ρ ∈ hS2.toFinset, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖ with hK₂
  have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun ρ _ => by positivity
  refine ⟨C₀ * (9 / 2 + 1 + K₁) + K₂, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  -- the height `T = ⌊√x⌋₊` satisfies `4 ≤ T`, `√x / 2 ≤ T ≤ √x ≤ x`
  have hs4 : 4 ≤ √x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hss : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hTle : (⌊√x⌋₊ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hTgt : √x - 1 < (⌊√x⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hT0 : (0 : ℝ) < ⌊√x⌋₊ := by linarith
  have hsx : √x ≤ x := by nlinarith
  obtain ⟨hfin, hbound⟩ := h x ⌊√x⌋₊ (by linarith) (by linarith)
  -- the triangle inequality, with the sum over the zeros written as a finite sum
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hbound
  have htri : |ψ x - x| ≤
      ∑ ρ ∈ hfin.toFinset,
        ‖(x : ℂ) ^ ρ / ρ‖ * ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) +
      C₀ * (x * log (x * ⌊√x⌋₊) ^ 2 / ⌊√x⌋₊ + log x + K₁) := by
    have hsum : ‖∑ ρ ∈ hfin.toFinset,
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        ∑ ρ ∈ hfin.toFinset,
          ‖(x : ℂ) ^ ρ / ρ‖ * ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
      rw [norm_mul, Complex.norm_natCast, mul_comm]
    have h0 := norm_sub_le
      (((ψ x - x : ℝ) : ℂ) + ∑ ρ ∈ hfin.toFinset,
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℂ) ^ ρ / ρ))
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℂ) ^ ρ / ρ))
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h0
    linarith
  -- the zeros with `2 ≤ |Im ρ|` give `zeroes_sum`, the others are bounded with RH
  have hsplit : ∑ ρ ∈ hfin.toFinset,
        ‖(x : ℂ) ^ ρ / ρ‖ * ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      riemannZeta.zeroes_sum (Set.univ : Set ℝ) {t : ℝ | 2 ≤ |t| ∧ |t| < (⌊√x⌋₊ : ℝ)}
        (fun ρ ↦ ‖(x : ℂ) ^ ρ / ρ‖) + √x * K₂ := by
    rw [riemannZeta.zeroes_sum_abs_im_eq_sum_analyticOrderNatAt two_pos _ hfin,
      ← Finset.sum_filter_add_sum_filter_not hfin.toFinset (fun ρ => 2 ≤ |ρ.im|)]
    gcongr
    calc ∑ ρ ∈ hfin.toFinset with ¬2 ≤ |ρ.im|,
          ‖(x : ℂ) ^ ρ / ρ‖ * ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
        ≤ ∑ ρ ∈ hS2.toFinset,
          ‖(x : ℂ) ^ ρ / ρ‖ * ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
            fun ρ _ _ => by positivity
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
          rw [Set.Finite.mem_toFinset]
          exact ⟨hρ.1.1, hρ.1.2.1, not_le.mp hρ.2, hρ.1.2.2.2⟩
      _ = √x * K₂ := by
          rw [hK₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [Set.Finite.mem_toFinset] at hρ
          have htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
            rintro ⟨n, hn⟩
            have hre := hρ.1
            rw [hn] at hre
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            simp at hre
            linarith
          have hne : ρ ≠ 1 := fun h1 => by
            have := hρ.2.1
            rw [h1, Complex.one_re] at this
            exact lt_irrefl _ this
          rw [(RH.norm_cpow_div_nontrivialZero hρ.2.2.2 htriv hne hx0).1]
          ring
  -- the error term
  have hL1 : 1 ≤ log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_three
    linarith
  have hlogT0 : 0 ≤ log (x * ⌊√x⌋₊) := Real.log_nonneg (by nlinarith)
  have hlogT : log (x * ⌊√x⌋₊) ≤ 3 / 2 * log x := by
    have h1 : log (x * ⌊√x⌋₊) ≤ log (x * √x) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hTle hx0.le)
    have h2 : log (x * √x) = log x + log x / 2 := by
      rw [Real.log_mul hx0.ne' (by positivity), Real.log_sqrt hx0.le]
    linarith
  have hsq : log (x * ⌊√x⌋₊) ^ 2 ≤ 9 / 4 * log x ^ 2 := by
    have := pow_le_pow_left₀ hlogT0 hlogT 2
    nlinarith
  have hmain : x * log (x * ⌊√x⌋₊) ^ 2 / ⌊√x⌋₊ ≤ 9 / 2 * (√x * log x ^ 2) := by
    rw [div_le_iff₀ hT0]
    have hxT : x ≤ 2 * √x * ⌊√x⌋₊ := by nlinarith
    calc x * log (x * ⌊√x⌋₊) ^ 2 ≤ (2 * √x * ⌊√x⌋₊) * (9 / 4 * log x ^ 2) :=
          mul_le_mul hxT hsq (by positivity) (by positivity)
      _ = 9 / 2 * (√x * log x ^ 2) * ⌊√x⌋₊ := by ring
  have hsqL : 1 ≤ log x ^ 2 := one_le_pow₀ hL1
  have hone : 1 ≤ √x * log x ^ 2 := by nlinarith
  have hlogx : log x ≤ √x * log x ^ 2 := by nlinarith
  have hK₁x : K₁ ≤ K₁ * (√x * log x ^ 2) := le_mul_of_one_le_right hK₁0 hone
  have hK₂x : √x * K₂ ≤ K₂ * (√x * log x ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsqL (mul_nonneg (Real.sqrt_nonneg x) hK₂0)
    nlinarith
  have herr : C₀ * (x * log (x * ⌊√x⌋₊) ^ 2 / ⌊√x⌋₊ + log x + K₁) ≤
      C₀ * (9 / 2 + 1 + K₁) * (√x * log x ^ 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    linarith
  linarith

/-- Von Koch's bound: under the Riemann Hypothesis, `ψ x - x = O(√x * (log x) ^ 2)`. There is no
other hypothesis; `RHPsiVonKochBound` is the implication from the Riemann Hypothesis. -/
@[blueprint
  "rh-psi-von-koch"
  (title := "Von Koch's bound for $\\psi$ under RH")
  (statement := /-- Assuming the Riemann Hypothesis,
  $\psi(x) = x + O(\sqrt{x}\log^2 x)$ as $x\to\infty$. -/)
  (proof := /-- Under RH the bounded explicit formula holds for some $C$; apply the theorem
  deducing von Koch's bound from it. -/)
  (uses := ["rh-psi-explicit-formula-bound-of-rh", "rh-psi-von-koch-of-explicit-formula-bound",
    "rh-psi-von-koch-bound"])
  (latexEnv := "theorem")]
theorem rhPsiVonKochBound : RHPsiVonKochBound := fun RH =>
  let ⟨_, hE⟩ := RH.exists_psiSymmetricExplicitFormulaBound
  hE.rhPsiVonKochBound RH

/-- Von Koch's bound for `θ`: under the Riemann Hypothesis, `θ x - x = O(√x * (log x) ^ 2)`.
There is no other hypothesis; `RHThetaVonKochBound` is the implication from the Riemann
Hypothesis. -/
@[blueprint
  "rh-theta-von-koch"
  (title := "Von Koch's bound for $\\theta$ under RH")
  (statement := /-- Assuming the Riemann Hypothesis,
  $\theta(x) = x + O(\sqrt{x}\log^2 x)$ as $x\to\infty$. -/)
  (proof := /-- Under RH the bounded explicit formula holds for some $C$; apply the theorem
  deducing the bound for $\theta$ from it. -/)
  (uses := ["rh-psi-explicit-formula-bound-of-rh", "rh-theta-von-koch-of-explicit-formula-bound",
    "rh-theta-von-koch-bound"])
  (latexEnv := "theorem")]
theorem rhThetaVonKochBound : RHThetaVonKochBound := fun RH =>
  let ⟨_, hE⟩ := RH.exists_psiSymmetricExplicitFormulaBound
  hE.rhThetaVonKochBound RH

/-- Under the Riemann Hypothesis, every sufficiently large prime `q` has a smaller prime `p` with
`q - p < K * (√q * (log q) ^ 2) + 1`, for some constant `K ≥ 0`. There is no other hypothesis. -/
@[blueprint
  "rh-prime-gap"
  (title := "Prime gaps under RH")
  (statement := /-- Assuming the Riemann Hypothesis, there is $K\ge0$ such that for every
  sufficiently large prime $q$ there is a prime $p<q$ with $q-p<K\sqrt{q}\log^2q+1$. -/)
  (proof := /-- Under RH the bounded explicit formula holds for some $C$; apply the theorem
  deducing the prime-gap bound from it. -/)
  (uses := ["rh-psi-explicit-formula-bound-of-rh", "rh-prime-gap-of-explicit-formula-bound"])
  (latexEnv := "theorem")]
theorem RiemannHypothesis.exists_prime_lt_gap (RH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
      ∃ p : ℕ, p.Prime ∧ p < q ∧ (q : ℝ) - p < K * (√q * (log q) ^ 2) + 1 :=
  let ⟨_, hE⟩ := RH.exists_psiSymmetricExplicitFormulaBound
  hE.exists_prime_lt_gap RH
