# ZeroWindow: the zero count in a window of height 2

This folder holds a proof that the zeros of a Dirichlet L-function in a short window are few:

> There is a constant `C` such that for every primitive Dirichlet character `χ` of modulus `N` and every real `t`,
> the zeros `ρ` of `L(s, χ)` with `0 < Re ρ < 1` and `|Im ρ - t| ≤ 1`, counted with multiplicity, number at most
> `C * log (N * (|t| + 2))`.

The statement is `GlobalTheory.ZeroWindow.count_zeros_window` in `CountZerosWindow.lean`. The trivial character
modulo 1 gives the Riemann zeta function.

One further file, `ZetaCountingWindow.lean`, states the zeta case through this project's own zero-counting
function: `riemannZeta.N (T + 1) - riemannZeta.N T ≤ C * Real.log (T + 2)` for `T ≥ 2`, with no hypothesis
(`riemannZeta.N_add_one_sub_N_le_log`). That file is new work for this project, not ported.

**Status: local work, not submitted.** Nothing here has been proposed to the PNT+ maintainers, and the files are
not yet in the form a pull request to this project needs (see "Not yet done" below).

## Where these files came from

There are nine Lean files: eight ported, one written here. The eight ported files are **not original work of this project**. They were copied from the Lean 4 proof of the
Riemann Hypothesis released by **Levent Alpöge** and adapted to this project's Lean and Mathlib versions. The
mathematics and the proofs are his.

| | |
|---|---|
| Author | Levent Alpöge |
| Released | 2026-11-20, at https://alpo.ge (note: https://alpo.ge/remark.pdf) |
| Original form | `lean.tar.gz` in 14 parts, sha256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` |
| Copy we ported from | the git mirror https://github.com/tamnd/riemann-lean at commit `af705e0d9a5904326eb0693310e36d9484df7f8f` (an unmodified copy of the archive, with hashes) |
| Folder in the archive | `lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/` |
| Archive toolchain | Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Ported to | Lean 4.36.0, Mathlib v4.36.0 (this project), on 2026-11-24 |

**Attribution.** Each ported file opens with a comment naming its author and the archive file it came from, in
place of this project's usual copyright header. The release itself carries no licence statement.

### File by file

The archive's file names do not describe their contents, so the files were renamed. Declaration names and
namespaces (`GlobalTheory.…`) are the archive's.

| File here | File in the archive | sha256 of the archive file | Lines |
|---|---|---|---|
| `LFunctionGrowthLeft.lean` | `SummableNinePowMulInvSqSucc.lean` | `cde81e1ac84771a269a000788bef267152ad277290d81be3d0fa1a2118b64a75` | 322 |
| `LSeriesBoundsRight.lean` | `TsumOneDivRpowLe.lean` | `412131bbda87260618a8ea0fd59b7126e6b98dbe86a87c84a52c77b01d0c8038` | 92 |
| `FactorZero.lean` | `ExistsFactorOrder.lean` | `c03e695e0224ebcc9c93c71de04a41aabe24b900f0c4aed13b748269605282da` | 41 |
| `JensenDisc.lean` | `NormOneSubConjMul.lean` | `41024947de1bae8c0a9ae00715ada3d2cb441ad82485c7ee0f01cfe430b631c5` | 243 |
| `LogDerivLFunctionStrip.lean` | `LogDerivLFunctionStrip.lean` | `66f69a9ba74810bbd114e08dca4085af15d58feea81e437fe3767d1983030145` | 134 |
| `ZetaPoleBound.lean` | `NormSubOneMulRiemannZetaLe.lean` | `2446397e5837d37d31733275711083b907bf4d72ec0c2cfb77fdd1ac66d69fec` | 217 |
| `ZetaDisc.lean` | `ImportsMore.lean` | `2717beff30d4c2d746b092408dd82f6f00bdb8a61b2864e20ac42f17f8f65905` | 177 |
| `CountZerosWindow.lean` | `FinsumMemLeOfSubset.lean` | `b0650be0d2b9197c017e2434f6827a6a3117b61a5015cb0d86af3ae41e74a567` | 108 |

Each file starts with a module description of what it proves. The dependency order is the order of the table,
except that `ZetaPoleBound` and `ZetaDisc` form a second branch that joins at `CountZerosWindow`.

### The file written here

| File | What it adds | Lines |
|---|---|---|
| `ZetaCountingWindow.lean` | `riemannZeta.count_zeros_window` (the zeta case of the ported theorem), `riemannZeta.order_eq_analyticOrderNatAt` (this project's `riemannZeta.order` is the analytic order of vanishing away from the pole), and `riemannZeta.N_add_one_sub_N_le_log` | 131 |

It imports `IEANTN/KadiriZeroCounting.lean` and reuses its finiteness and critical-strip lemmas
(`Kadiri.zeroes_rect_univ_positive_height_finite`, `Kadiri.positiveHeightZero_re_mem_Ioo`,
`Kadiri.positiveHeightZero_ne_one`). It has no provenance header because none of it comes from the archive, and
no copyright header yet: that line is for whoever submits it.

### What was changed in porting

No statement was changed. Every declaration in the archive files is present here with the same statement
(44 declarations; the validation script compares them).

1. `import Mathlib` plus archive-internal imports became this project's module header: `module`, the specific
   Mathlib modules each file needs (as reported by Lean's `#min_imports`, plus the modules that define the
   namespaces the file opens), and `@[expose] public section`. No file imports all of Mathlib, to keep builds
   light. The narrow imports are not there to dodge a name: no declaration in this folder has the name of a Mathlib
   declaration, and the validation imports all of Mathlib next to these files to prove it.
2. A provenance comment and a module description were added at the top of each file.
3. `JensenDisc.lean`, proof of `main`: `logDeriv_mul` → `logDeriv_fun_mul` and `logDeriv_prod` →
   `logDeriv_fun_prod`. Mathlib now states the unsuffixed lemmas for a product of functions and the `_fun_` ones for
   `fun z => f z * g z`, which is the form the proof has.
4. `JensenDisc.lean`, proof of `exists_factor_one`: a machine-written `first | … | …` list of six attempts was
   replaced by the one that succeeds (`apply … <;> assumption`). The others triggered unused-tactic warnings.
5. `FactorZero.lean`: the deprecated `if_false` → `ite_false` (twice).
6. `ZetaPoleBound.lean`: `(15/8 : ℝ)` → `(15 / 8 : ℝ)` (spacing only; the style linter asks for it).

## Check for updates to the original

The original may change: the author may re-release, correct, or license it, and independent replication of the
full proof is still in progress. **Check before porting anything further, and every few weeks while this code is
in use.** There are two places to look:

- https://alpo.ge and the note `remark.pdf` (a new note or new archive parts mean a new release);
- the mirror https://github.com/tamnd/riemann-lean (it records the hash of every archive file; a change to any of
  the eight files in the table above means this port is stale).

If a source file has changed: re-port that file, redo the changes listed above, update the hashes and the commit
in this README, and re-run the validation.

## How this is validated

The checks are end-to-end scripts that run the real toolchain on these files. They are kept in `local/validate/`
on the machine that did the port, outside version control.

| Script | What it does |
|---|---|
| `ports_e2e.py --group zero-window` | No `sorry` or added axioms; every ported statement identical to the archive's; each of the nine files elaborates from source; the build succeeds with no warnings; only the three standard axioms are reached; an independent kernel checker accepts each file; the `riemannZeta.N` statement is restated word for word and must still hold; all of Mathlib is imported next to the nine files, which fails if any name here is also a Mathlib name |
| `archive_updates.py` | The update checks above, against the live site and the mirror |
| `zero_window_explore.py` | Counts real zeta zeros window by window, to look at what the statement says on data |

## Relation to what PNT+ already has

- **Vocabulary.** PNT+ counts zeros with `riemannZeta.zeroes_rect`, `riemannZeta.order`, `riemannZeta.zeroes_sum`
  and `riemannZeta.N` (`IEANTN/ZetaDefinitions.lean`). The ported theorem uses sets of zeros and
  `analyticOrderNatAt` instead. `ZetaCountingWindow.lean` restates it through `riemannZeta.N`, which is the form
  the rest of the project can use.
- **Who can use it.** The von Koch work on the branch `lib/pnt-gw-schoenfeld` of the fork
  (`IEANTN/RHChebyshev.lean`, lemma `riemannZeta.N_add_one_sub_N_le`) assumes a Riemann–von Mangoldt estimate only
  to bound the zeros in a unit interval of heights. It can take `riemannZeta.N_add_one_sub_N_le_log` instead and
  lose that assumption, at the price of a constant that is not explicit. Whether the lemmas in
  `IEANTN/KadiriZeroCounting.lean` that assume the estimate could do the same has not been checked.
- **Not a duplicate.** `Backlund.zetaCounting_crude_majorant` bounds the whole count, `N(T) ≤ A * T ^ (3/2)`. The
  Riemann–von Mangoldt estimate exists as the predicate `riemannZeta.Riemann_vonMangoldt_bound`, and its headline
  instance `HSW.main_theorem` is not yet proved. A window bound of size `log T` is neither of these.
- **Overlapping tools.** `JensenDisc.lean` counts zeros in a disc from the growth of the function; PNT+ already
  has a tool of that kind, `Complex.Hadamard.divisorMassClosedBall₀_le_of_growth`. `ZetaDisc.lean` uses
  `(s - 1) ζ(s)` patched at `1`; PNT+ has the same object as `Backlund.zetaSurrogate`. A reviewer applying the
  project's "reuse over reinvention" rule will ask why the existing ones are not used.

## Not yet done

Before this can be a pull request to PNT+ (`CONTRIBUTING.md`, `PULL_REQUEST_STYLE.md`):

- raise it on the project's Zulip channel first: it is new files and well over a few hundred lines;
- `@[blueprint]` entries on the main results, and `private` on helpers that are only scaffolding;
- descriptive declaration names in place of `GlobalTheory.ZetaWide.main` and the like;
- a decision, with the maintainers, on the overlapping tools above.
