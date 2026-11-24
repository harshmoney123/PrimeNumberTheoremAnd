module

public import PrimeNumberTheoremAnd.IEANTN.KadiriZeroCounting
public import PrimeNumberTheoremAnd.ZeroWindow.CountZerosWindow

/-!
# An unconditional short-interval bound for the zeta zero-counting function

The headline is `riemannZeta.N_add_one_sub_N_le_log`: there is a constant `C > 0` with
`riemannZeta.N (T + 1) - riemannZeta.N T ≤ C * Real.log (T + 2)` for every `T ≥ 2`, with no
hypothesis. This is the bound that a Riemann–von Mangoldt estimate gives for the number of zeros
with height in `[T, T + 1)`, obtained here without such an estimate.

The route is a translation of `GlobalTheory.ZeroWindow.count_zeros_window` into the vocabulary of
`riemannZeta.N`.

* `riemannZeta.count_zeros_window` is the zeta case of the window theorem: the trivial character
  modulo `1` is primitive and its L-function is `riemannZeta`.
* `riemannZeta.order_eq_analyticOrderNatAt` identifies `riemannZeta.order ρ` with
  `analyticOrderNatAt riemannZeta ρ` away from the pole, so `riemannZeta.N T` is the finite sum of
  `analyticOrderNatAt riemannZeta ρ` over the zeros with `0 < Im ρ < T`
  (finiteness is `Kadiri.zeroes_rect_univ_positive_height_finite`).
* The zeros counted by `N (T + 1)` and not by `N T` have `T ≤ Im ρ < T + 1` and lie in the open
  critical strip (`Kadiri.positiveHeightZero_re_mem_Ioo`), hence in the window
  `|Im ρ - (T + 1 / 2)| ≤ 1`. The terms are non-negative, so the difference is at most the window
  count, which is at most `C * Real.log (|T + 1 / 2| + 2)`.
* Finally `T + 1 / 2 + 2 ≤ (T + 2) ^ 2`, so the logarithm is at most `2 * Real.log (T + 2)`.
-/

@[expose] public section

/-- The zeta case of `GlobalTheory.ZeroWindow.count_zeros_window`: the zeros of `riemannZeta` in
the open critical strip with `|Im ρ - t| ≤ 1` are finitely many and, counted with multiplicity,
number at most `C * Real.log (|t| + 2)`, with `C` independent of `t`. -/
theorem riemannZeta.count_zeros_window : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ riemannZeta ρ = 0}.Finite ∧
    ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ riemannZeta ρ = 0},
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, h⟩ := GlobalTheory.ZeroWindow.count_zeros_window
  refine ⟨C, hC, fun t => ?_⟩
  have h1 := h 1 (1 : DirichletCharacter ℂ 1) (DirichletCharacter.isPrimitive_one_level_one) t
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

/-- Away from the pole at `1`, `riemannZeta.order` is the analytic order of `riemannZeta` as a
natural number. Both sides are `0` at a point where `riemannZeta` does not vanish. -/
lemma riemannZeta.order_eq_analyticOrderNatAt {ρ : ℂ} (hρ : ρ ≠ 1) :
    riemannZeta.order ρ = (analyticOrderNatAt riemannZeta ρ : ℤ) := by
  have han : AnalyticAt ℂ riemannZeta ρ :=
    riemannZeta_analyticOn_compl_one ρ (by simpa [Set.mem_compl_iff] using hρ)
  unfold riemannZeta.order analyticOrderNatAt
  rw [han.meromorphicOrderAt_eq]
  cases h : analyticOrderAt riemannZeta ρ with
  | top => simp
  | coe n =>
    rw [ENat.map_natCast, ENat.toNat_natCast]
    exact WithTop.untopD_coe 0 (n : ℤ)

/-- `riemannZeta.N T` as a finite sum of analytic orders over the zeros with `0 < Im ρ < T`. -/
private lemma riemannZeta.N_eq_sum_analyticOrderNatAt (T : ℝ) :
    riemannZeta.N T =
      ∑ ρ ∈ (Kadiri.zeroes_rect_univ_positive_height_finite T).toFinset,
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
  classical
  have hfin := Kadiri.zeroes_rect_univ_positive_height_finite T
  unfold riemannZeta.N riemannZeta.zeroes_sum
  calc ∑' ρ : riemannZeta.zeroes_rect Set.univ (Set.Ioo 0 T),
          (1 : ℝ) * ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ)
      = ∑' ρ : riemannZeta.zeroes_rect Set.univ (Set.Ioo 0 T),
          (fun z : ℂ ↦ ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ)) ρ :=
        tsum_congr fun ρ ↦ by
          rw [one_mul, riemannZeta.order_eq_analyticOrderNatAt (Kadiri.positiveHeightZero_ne_one ρ),
            Int.cast_natCast]
    _ = ∑' z : ℂ, (riemannZeta.zeroes_rect Set.univ (Set.Ioo 0 T)).indicator
          (fun z : ℂ ↦ ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ)) z :=
        tsum_subtype (riemannZeta.zeroes_rect Set.univ (Set.Ioo 0 T))
          (fun z : ℂ ↦ ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ))
    _ = ∑ ρ ∈ hfin.toFinset, (riemannZeta.zeroes_rect Set.univ (Set.Ioo 0 T)).indicator
          (fun z : ℂ ↦ ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ)) ρ :=
        tsum_eq_sum fun b hb ↦
          Set.indicator_of_notMem (fun hmem ↦ hb (hfin.mem_toFinset.mpr hmem)) _
    _ = ∑ ρ ∈ hfin.toFinset, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ρ hρ ↦ by
          rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hρ)]

/-- Unconditional short-interval zero count: `N(T + 1) - N(T) ≤ C log (T + 2)` for `T ≥ 2`. -/
theorem riemannZeta.N_add_one_sub_N_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      riemannZeta.N (T + 1) - riemannZeta.N T ≤ C * Real.log (T + 2) := by
  classical
  obtain ⟨C, hC, h⟩ := riemannZeta.count_zeros_window
  refine ⟨2 * C, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨hW, hsum⟩ := h (T + 1 / 2)
  have hA := Kadiri.zeroes_rect_univ_positive_height_finite T
  have hB := Kadiri.zeroes_rect_univ_positive_height_finite (T + 1)
  -- the zeros below height `T` are among those below height `T + 1`
  have hAB : hA.toFinset ⊆ hB.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, ⟨hρ.2.1.1, by linarith [hρ.2.1.2]⟩, hρ.2.2⟩
  -- the remaining zeros lie in the window of height `2` centred at `T + 1 / 2`
  have hdiff : hB.toFinset \ hA.toFinset ⊆ hW.toFinset := by
    intro ρ hρ
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρB, hρA⟩ := hρ
    have hre := Kadiri.positiveHeightZero_re_mem_Ioo ⟨ρ, hρB⟩
    have him : T ≤ ρ.im := by
      by_contra hlt
      exact hρA ⟨hρB.1, ⟨hρB.2.1.1, lt_of_not_ge hlt⟩, hρB.2.2⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨hre.1, hre.2, ?_, hρB.2.2⟩
    rw [abs_le]
    constructor <;> linarith [hρB.2.1.2]
  have hlog : Real.log (|T + 1 / 2| + 2) ≤ 2 * Real.log (T + 2) := by
    have hpow : Real.log ((T + 2) ^ 2) = 2 * Real.log (T + 2) := by
      rw [Real.log_pow]
      norm_num
    rw [abs_of_nonneg (by linarith), ← hpow]
    exact Real.log_le_log (by linarith) (by nlinarith)
  calc riemannZeta.N (T + 1) - riemannZeta.N T
      = ∑ ρ ∈ hB.toFinset \ hA.toFinset, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
        rw [riemannZeta.N_eq_sum_analyticOrderNatAt, riemannZeta.N_eq_sum_analyticOrderNatAt,
          ← Finset.sum_sdiff hAB]
        ring
    _ ≤ ∑ ρ ∈ hW.toFinset, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hdiff fun _ _ _ ↦ Nat.cast_nonneg _
    _ = ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (T + 1 / 2)| ≤ 1 ∧ riemannZeta ρ = 0},
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
        (finsum_mem_eq_finite_toFinset_sum _ hW).symm
    _ ≤ C * Real.log (|T + 1 / 2| + 2) := hsum
    _ ≤ C * (2 * Real.log (T + 2)) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = 2 * C * Real.log (T + 2) := by ring
