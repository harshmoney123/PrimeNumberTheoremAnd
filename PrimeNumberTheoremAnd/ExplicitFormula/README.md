# ExplicitFormula: the truncated explicit formula for primitive Dirichlet characters

This folder holds a proof of the truncated explicit formula:

> **Formula** (`GlobalTheory.ExplicitFormula.truncated_explicit_formula`, in `TruncatedExplicitFormula.lean`). There
> is a constant `C` such that for every primitive Dirichlet character `χ` modulo `N` and all `2 ≤ T ≤ u`, the zeros
> `ρ` of `L(s, χ)` with `0 < Re ρ < 1` and `|Im ρ| < T` are finitely many, and
> `‖psi0 χ u + ∑ m(ρ) * u ^ ρ / ρ‖ ≤ C * (u * log (N u T) ^ 2 / T + log (N u) + ∑' m(ρ) / ‖ρ‖)`,
> where the first sum is over those zeros, `m(ρ)` is the order of the zero, and `∑'` is over the zeros with
> `0 < Re ρ < 1` and `|Im ρ| < 1`.

Here `psi0 χ u` (`Formalism.MainNotions.GlobalTheoryTheory.psi0`, in `Psi0.lean`) is `∑_{n ≤ u} Λ(n) χ(n)`, minus `u`
when `χ` is the trivial character. The trivial character modulo 1 gives the Chebyshev function and the Riemann zeta
function: `ψ(u) - u + ∑ m(ρ) * u ^ ρ / ρ` is bounded by `C * (u * log (u T) ^ 2 / T + log u + ∑' m(ρ) / ‖ρ‖)`.

The main supporting results, each the headline of its file:

- `GlobalTheory.ResRect.residue_rectangle`: the residue theorem on a rectangle, for poles of order at most two;
- `GlobalTheory.LFunction_zero_of_re_nonpos`: the zeros of a primitive `L(s, χ)` with `Re s ≤ 0` are the trivial
  ones, and they are simple;
- `GlobalTheory.ExplicitRect.residue_identity`: the integral of `-(L'/L)(s, χ) * u ^ s / s` around a rectangle, as a
  sum of residues;
- `GlobalTheory.GoodHeight.exists_height`: a height `T' ∈ [T, T + 1]` at which `L'/L` is at most `C * log (N T) ^ 2`;
- `GlobalTheory.LAtZero.logDeriv_LFunction_near_zero`: the constant term of `L'/L` at `s = 0`;
- `GlobalTheory.PerronShift.perron_shift`: the Perron integral equals the main term minus the sum over zeros, up to
  the error above;
- `GlobalTheory.ZeroBand.zeros_band`: the zeros with `T ≤ |Im ρ| < T'` contribute at most `C * u * log (N u T) ^ 2 / T`.

**Status: local work, not submitted.** Nothing here has been proposed to the PNT+ maintainers.

## Where these files came from

The eleven files are **not original work of this project**. They were copied from the Lean 4 proof of the Riemann
Hypothesis released by **Levent Alpöge** and adapted to this project's Lean and Mathlib versions. The mathematics
and the proofs are his.

| | |
|---|---|
| Author | Levent Alpöge |
| Released | 2026-11-20, at https://alpo.ge (note: https://alpo.ge/remark.pdf) |
| Original form | `lean.tar.gz` in 14 parts, sha256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` |
| Copy we ported from | the git mirror https://github.com/tamnd/riemann-lean at commit `af705e0d9a5904326eb0693310e36d9484df7f8f` (an unmodified copy of the archive, with hashes) |
| Folder in the archive | `lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/` (`G/` below), and one file under `lean/src/Formalism/` for two definitions |
| Archive toolchain | Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Ported to | Lean 4.36.0, Mathlib v4.36.0 (this project), on 2026-11-24 |

**This file is the source record.** The Lean files in this folder carry no source note of their own; where each
one came from is recorded here and only here. The release itself carries no licence statement.

### File by file

The archive's file names do not describe their contents, so most files were renamed. Declaration names and
namespaces (`GlobalTheory.…`, `Formalism.…`) are the archive's. `G/` stands for the folder
`lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/`.

| File here | File in the archive | sha256 of the archive file | Lines in the archive | Lines here |
|---|---|---|---|---|
| `RectangleResidue.lean` | `G/BdIntEqZeroOfPrimitive.lean` | `22fb944ca816b88ace38e686f3c61c957960308de5af2ef2bee3495f6dac5749` | 217 | 252 |
| `LogDerivPole.lean` | `G/LogDerivEqOrderDivAddAnalytic.lean` | `9afe1a8c86e387444382c91fdba4fca90396a510e5c0854fa688a2ff6e004661` | 41 | 66 |
| `LFunctionTrivialZeros.lean` | `G/CompletedLFunctionNeZeroOfReNonpos.lean` | `956816181d6ff0698bb3ff13359e209b311a8e7876338d77315709da71754d4b` | 148 | 176 |
| `ResidueIdentity.lean` | `G/AnalyticAtDslope.lean` | `e17451e6dd59ad6d8306cdd35afff09ca403105320f443e1193ac8bed5016368` | 298 | 333 |
| `GoodHeight.lean` | `G/ExistsBoundRight.lean` | `ce1668f274750606ec65152fe8050467582cccbddc2c35b0925775fc054d65c0` | 359 | 393 |
| `LogDerivNearZero.lean` | `G/LogDerivLFunctionNearZero.lean` | `b48cd287376268f0fc1deef2eb892af148a408921b1c1f2249fe6926b5d90d38` | 177 | 210 |
| `PerronShift.lean` | `G/PerronIntegralShiftPrimitiveLFunction.lean` | `da19e549784e415a7e910473ee68fcf1a7a3a00499d43dbda248af6f63e8d474` | 337 | 373 |
| `PerronShiftStatement.lean` | `G/PerronIntegralShiftPrimitiveLFunctionStatement.lean` | `2f3684a7800cb0d947aff95091ff17054a9a1b663913cebc110d420c90cc38d1` | 7 | 19 |
| `ZeroBand.lean` | `G/FiniteBox.lean` | `82976c4abf85d334896ed9df6a7a100ee7924a87e122ed8a58b28924eaa2860c` | 125 | 148 |
| `TruncatedExplicitFormula.lean` | `G/TruncatedExplicitFormula.lean` | `5c7af6c341e46d2d338f95ef26d9b5966f70a80d4dab035d030fc9ab41c5791a` | 73 | 100 |

The hashes are of the file contents at the commit above (`git show <commit>:<path> | shasum -a 256`).

### The two definitions in `Psi0.lean`

`TruncatedExplicitFormula.lean` in the archive imports
`lean/src/Formalism/SharpRestriction/GlobalSchurBounds/GeneralLinearActions/FiltrationCocycleLiftCriterion.lean`
(106 lines, sha256 `f547104b02cfa5b508b5d9fd489d7839de0d90c97d9634893644631224b72c67`). That file and the roughly
190 archive modules it imports are about other subjects and were **not** ported. The explicit formula uses two
definitions from it and nothing else:

| Definition | Where in the archive file | Text |
|---|---|---|
| `Formalism.MainNotions.GlobalTheoryTheory.abelian₂` | line 10 | `abbrev abelian₂ (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ)` |
| `Formalism.MainNotions.GlobalTheoryTheory.psi0` | lines 27 to 30 | `open Classical in` `def psi0 {N : ℕ} (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ := (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (abelian₂ n : ℂ) * χ (n : ZMod N)) - (if χ = 1 then (u : ℂ) else 0)` |

`Psi0.lean` (32 lines) holds these two, copied word for word, with their names, their namespace and the enclosing
`noncomputable section` of the archive file. `psi0` is written with `abelian₂`, which is why both are there. The
archive file's line `open Formalism.BasicNotions` was not copied: neither definition needs it. The archive has a
second, separate definition named `psi0` with the same meaning, `PI.psi0` in
`lean/src/Formalism/PeriodIntegrals/ExplicitFormula.lean`; it is not the one the theorem uses and is not ported.

### Dependencies

In order: `Psi0`, `RectangleResidue`, `LogDerivPole` and `LFunctionTrivialZeros` depend on Mathlib only.
`ResidueIdentity` imports `RectangleResidue` and `LFunctionTrivialZeros`. `GoodHeight` imports
`ZeroWindow/LogDerivLFunctionStrip` and `ZeroWindow/ZetaDisc`. `LogDerivNearZero` imports those two, `LogDerivPole`
and `LFunctionTrivialZeros`. `PerronShift` imports `GoodHeight`, `LogDerivNearZero` and `ResidueIdentity`;
`PerronShiftStatement` imports `PerronShift`. `ZeroBand` imports `ZeroWindow/CountZerosWindow`.
`TruncatedExplicitFormula` imports `Psi0`, `PerronShiftStatement`, `ZeroBand` and `TruncatedPerron/PerronPsi`.

Reused, not ported again: the archive files `LogDerivLFunctionStrip`, `ImportsMore`, `FinsumMemLeOfSubset` (and,
through them, the other five files of `ZeroWindow/`) and `TruncatedPerronPsi`, `TruncatedPerronKernel`, which are
this project's `ZeroWindow/` and `TruncatedPerron/` folders. Their source records are the READMEs there.

Left out:

- `lean/src/Formalism/LandauZeroFreeBounds/Statement.lean` (21 lines; the definitions `InRegion`, `IsLZero`,
  `ZFRDirichlet`). The archive's `TruncatedExplicitFormula.lean` imports it and uses nothing from it; the file
  here compiles without it.
- `G/ExplicitFormulaClosed.lean` (92 lines; the same formula with `|Im ρ| ≤ T`, `explicit_formula_closed`) and
  `G/ExplicitFormulaClosedStatement.lean` (13 lines; `GlobalTheory.T.norm_psi0_add_zsum_le`). They would need four
  more files: those two; `Proofs/IwasawaDecomposition/DirichletLZerosInWindowFiniteAndPosOrder.lean` (82 lines), for
  the finiteness of the zeros in a window; and the definitions `zerosIn`, `zmult`, `zsum`, `zsumR` of
  `Definitions/Foundations/RayPrimes.lean` (48 lines). The import lists of these files reach 315 archive modules,
  so the definitions would again have to be taken out on their own, and their `open` lines name archive namespaces
  that are not ported (`Formalism.BasicNotions`, `Formalism.MainNotions.Inhab`), so those lines would have to be
  edited. None of this was attempted.
- The archive's older statements that take `ExplZeta`, `ExplChi` or `LogDerOne` as hypotheses. Nothing here
  depends on them.

### What was changed in porting

No statement was changed. Every declaration in the ten archive files is present here with the same statement
(59 declarations; the validation script compares them), and the two definitions of `Psi0.lean` have the same text
as in the archive, body included. Five files (`LogDerivPole`, `LFunctionTrivialZeros`, `GoodHeight`,
`LogDerivNearZero`, `ZeroBand`) are unchanged below the header. One change was needed to compile (item 3); the rest
clear warnings.

1. `import Mathlib` plus the archive-internal imports became this project's module header: `module`, the specific
   Mathlib modules each file needs (as reported by Lean's `#min_imports`, plus the modules that define the
   namespaces the file opens), the sibling files as `public import`, and `@[expose] public section`. No file imports
   all of Mathlib, to keep builds light. The narrow imports are not there to dodge a name: no declaration in this
   folder has the name of a Mathlib declaration, and the validation imports all of Mathlib next to these files to
   prove it.
2. A module description was added at the top of each file.
3. `RectangleResidue.lean`, proofs of `bdInt_sum` and `residue_rectangle`: `continuousOn_finset_sum` →
   `continuousOn_finsetSum` (once in each). Mathlib renamed the lemma and the old name no longer exists.
4. `RectangleResidue.lean`, proof of `residue_rectangle`: deprecated names replaced: `if_pos` → `ite_eq_left` (1
   place), `if_neg` → `ite_eq_right` (4), `Set.diff_subset` → `Set.sdiff_subset` (1).
5. `ResidueIdentity.lean`, deprecated names replaced: `HasFPowerSeriesAt.has_fpower_series_dslope_fslope` →
   `HasFPowerSeriesAt.dslope_fslope` (proof of `analyticAt_dslope`); `if_pos` → `ite_eq_left` (proofs of
   `logDeriv_one` and `residue_identity`, once each); `if_false` → `ite_false` (proof of `logDeriv_one`).
6. `ResidueIdentity.lean`, proof of `logDeriv_pole`: the line `all_goals rfl` after `convert this using 1` was
   removed. `convert` already closes every goal, and the line triggered the unused-tactic warning.
7. `ResidueIdentity.lean`, proofs of `exists_entire` and `residue_identity`: one `show` in each that restates the
   goal in a different form became `change`, as the style linter asks.
8. `PerronShift.lean`, theorem `GlobalTheory.PerronShift.perron_shift`: the archive's
   `set_option maxHeartbeats 1000000 in` is kept, because the proof times out at this project's default of 200000.
   It now stands before the `open … in` line instead of after it, the blank line under it is gone, and a comment
   says why it is there; the style linter rejects the option otherwise. It is the only raised limit in the folder.
9. `PerronShiftStatement.lean`: the proof was a machine-written `first | … | … | …` list of three attempts; it is
   now the first of them, `exact @GlobalTheory.PerronShift.perron_shift`, which is the one that succeeds. The
   others triggered unused-tactic warnings. The archive's `set_option maxHeartbeats 1000000 in` on this theorem was
   removed: the proof does not need it.
10. `TruncatedExplicitFormula.lean`, proof of `truncated_explicit_formula`: `if_pos` → `ite_eq_left` (2 places),
    `if_neg` → `ite_eq_right` (2). Its imports of the two `Formalism` files became the import of `Psi0.lean` (see
    above).

No linter is switched off anywhere in the folder.

## Check for updates to the original

The original may change: the author may re-release or correct it, and independent replication of the full proof is
still in progress. **Check before porting anything further, and every few weeks while this code is in use.** There
are two places to look:

- https://alpo.ge and the note `remark.pdf` (a new note or new archive parts mean a new release);
- the mirror https://github.com/tamnd/riemann-lean (it records the hash of every archive file; a change to any of
  the eleven archive files named above means this port is stale).

If a source file has changed: re-port that file, redo the changes listed above, update the hashes and the commit
in this README, and re-run the validation.

## How this is validated

The checks are end-to-end scripts that run the real toolchain on these files. They are kept in `local/validate/`
on the machine that did the port, outside version control.

| Script | What it does |
|---|---|
| `ports_e2e.py --group explicit-formula` | No `sorry` or added axioms; every statement of the ten ported files identical to the archive's, and the two definitions of `Psi0.lean` identical to the archive's text; each of the eleven files elaborates from source with no warnings; the build succeeds with no warnings; only the three standard axioms are reached; an independent kernel checker accepts each file; the definition of `psi0` and the formula are restated word for word, and the formula is applied to the Riemann zeta function; all of Mathlib is imported next to the eleven files, which fails if any name here is also a Mathlib name |
| `archive_updates.py` | The update checks above, against the live site and the mirror; it holds the hashes of the eleven archive files |

## Relation to what PNT+ already has

- **Who can use it.** `IEANTN/RHChebyshev.lean` derives von Koch's bound `ψ x - x = O(√x * (log x) ^ 2)` under the
  Riemann Hypothesis from a hypothesis `PsiSymmetricExplicitFormulaBound C`, a bounded form of the truncated explicit
  formula for `ψ` that the file says is not proved in this project. `IEANTN/RHChebyshevUnconditional.lean` still
  assumes it. The theorem here, for the trivial character modulo 1 with `u = x` and `T` about `√x`, is a statement
  of that kind. The deduction has **not** been made. It needs at least: the passage from
  `∑_{n ≤ x} Λ(n)` to `Chebyshev.psi`; the passage from sets of zeros with `analyticOrderNatAt` to
  `riemannZeta.zeroes_sum`; and a treatment of the zeros with `|Im ρ| < 2`, which the hypothesis leaves out of its
  sum and the theorem here keeps (including the term `∑' m(ρ) / ‖ρ‖` over `|Im ρ| < 1`). Whether PNT+ has a
  statement that zeta has no zeros of such small height was not checked beyond a search for lemma names, which
  found none.
- **Vocabulary.** PNT+ counts and sums zeros with `riemannZeta.zeroes_rect`, `riemannZeta.order` and
  `riemannZeta.zeroes_sum` (`IEANTN/ZetaDefinitions.lean`), and writes the Chebyshev function as `Chebyshev.psi`. The
  theorem here uses sets of zeros, `analyticOrderNatAt`, `finsum`, and a finite sum over `Finset.Icc 1 ⌊u⌋₊`.
  `ZeroWindow/ZetaCountingWindow.lean` already relates `riemannZeta.order` to `analyticOrderNatAt`.
- **A different explicit formula.** `IEANTN/Kadiri.lean` states the explicit formula of Kadiri (2005, Prop. 2.1): a
  smooth compactly supported test function, `Re s > 1`, zeta only, an infinite sum over all non-trivial zeros. The formula here
  is the sharp cut-off at `u`, truncated at height `T`, with an error term, for all primitive characters. Neither
  gives the other. Only the statement of `prop_2_1` was read.
- **A different Perron formula.** As recorded in `TruncatedPerron/README.md`: `PerronFormula.lean` treats the
  smoothed kernel `x ^ s / (s (s + 1))` with no truncation.
- **Overlapping tools.** `RectangleResidue.lean` defines its own boundary integral `bdInt` and proves its own
  residue theorem. PNT+ has `RectangleIntegral` (`ResidueCalcOnRectangles.lean`), which is the same four-sided
  integral, and residue theorems for it: `ResidueTheoremOnRectangleWithSimplePole` and
  `RectangleIntegral'_eq_sumResiduesIn`, both for simple poles only (the file says so at `HasSimplePolesOn`), and
  the argument principle `rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt`
  (`RectangleArgumentPrinciple.lean`). `residue_rectangle` here allows a double pole, which the integrand
  `-(L'/L)(s) * u ^ s / s` has at `s = 0` when `L(0, χ) = 0`. `LogDerivPole.lean` and `logDeriv_pole` in
  `ResidueIdentity.lean` compute the principal part of `f'/f` at a zero; `RectangleArgumentPrinciple.lean` has
  `logDeriv_residue_eq_meromorphicOrderAt` on the same subject. `LFunctionTrivialZeros.lean` covers, for all
  primitive characters, what `riemannZeta_ne_zero_of_re_nonpos_im_ne_zero` in `IEANTN/KadiriZeroCounting.lean` says
  for zeta. A reviewer applying the project's "reuse over reinvention" rule may ask why the existing ones are not
  used. Only the statements of the PNT+ lemmas named here were read.
- `Rectangle.lean` (the sets `Rectangle`, `RectangleBorder`) is not used here; the files write rectangles as
  `Set.Icc … ×ℂ Set.Icc …` or by their four sides.

## Not yet done

- The deduction of `PsiSymmetricExplicitFormulaBound` from this theorem, described above.
- A statement of the zeta case in this project's vocabulary (`Chebyshev.psi`, `riemannZeta.zeroes_sum`), in the way
  `ZeroWindow/ZetaCountingWindow.lean` does for the zero count.
- The variant with `|Im ρ| ≤ T` (`ExplicitFormulaClosed`), listed under "Left out".

Before this can be a pull request to PNT+ (`CONTRIBUTING.md`, `PULL_REQUEST_STYLE.md`):

- raise it on the project's Zulip channel first: it is new files and about two thousand lines;
- `@[blueprint]` entries on the main results, and `private` on helpers that are only scaffolding;
- descriptive declaration names and namespaces in place of `Formalism.MainNotions.GlobalTheoryTheory.abelian₂`,
  `GlobalTheory.T.perron_integral_shift_primitive_LFunction` and the like;
- a decision, with the maintainers, on the overlapping tools above.
