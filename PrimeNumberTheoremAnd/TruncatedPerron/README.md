# TruncatedPerron: the truncated Perron formula for prime-counting sums

This folder holds two results.

> **Kernel** (`GlobalTheory.PerronKernel.truncated_perron_kernel`, in `PerronKernel.lean`). For `y > 0`, `y ≠ 1`,
> `c > 0` and `T ≥ 1`, the integral `(1 / 2π) ∫_{-T}^{T} y ^ (c + i t) / (c + i t) dt` differs from `1` (if `y > 1`)
> or `0` (if `y < 1`) by at most `C * y ^ c * min 1 (1 / (T * |log y|))`.

> **Formula** (`GlobalTheory.PerronPsi.truncated_perron_psi`, in `PerronPsi.lean`). For a Dirichlet character `χ`
> modulo `q`, `2 ≤ T ≤ 2u` and `u ≥ 2`, the sum `∑_{n ≤ u} Λ(n) χ(n)` differs from
> `(1 / 2π) ∫_{-T}^{T} -(L'/L)(c + i t, χ) * u ^ (c + i t) / (c + i t) dt`, with `c = 1 + 1 / log u`, by at most
> `C * (u * (log u) ^ 2 / T + log u)`.

The trivial character modulo 1 gives the Chebyshev function `ψ(u)` and the Riemann zeta function.

**Status: local work, not submitted.** Nothing here has been proposed to the PNT+ maintainers.

## Where these files came from

Both files are **not original work of this project**. They were copied from the Lean 4 proof of the Riemann
Hypothesis released by **Levent Alpöge** and adapted to this project's Lean and Mathlib versions. The mathematics
and the proofs are his.

| | |
|---|---|
| Author | Levent Alpöge |
| Released | 2026-11-20, at https://alpo.ge (note: https://alpo.ge/remark.pdf) |
| Original form | `lean.tar.gz` in 14 parts, sha256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` |
| Copy we ported from | the git mirror https://github.com/tamnd/riemann-lean at commit `af705e0d9a5904326eb0693310e36d9484df7f8f` (an unmodified copy of the archive, with hashes) |
| Folder in the archive | `lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/` |
| Archive toolchain | Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Ported to | Lean 4.36.0, Mathlib v4.36.0 (this project), on 2026-11-24 |

**Attribution.** Each file opens with a comment naming its author and the archive file it came from, in place of
this project's usual copyright header. The release itself carries no licence statement.

### File by file

| File here | File in the archive | sha256 of the archive file | Lines |
|---|---|---|---|
| `PerronKernel.lean` | `TruncatedPerronKernel.lean` | `cf54efb1f92798b693c214c95a1eca839e8446f94fb91bb528d1199c4a286dcc` | 404 |
| `PerronPsi.lean` | `TruncatedPerronPsi.lean` | `f8b6a9b506f27c549e5a0db6dfd6ac43f31af95fc58704973e63e8f108e4bd44` | 608 |

`PerronPsi` imports `PerronKernel`. Neither depends on anything else in the archive, or on anything in this
project. Declaration names and namespaces (`GlobalTheory.…`) are the archive's.

### What was changed in porting

No statement was changed. Every declaration in the archive files is present here with the same statement
(29 declarations; the validation script compares them). Both files compiled on this project's Lean as copied; the
changes below only clear warnings.

1. `import Mathlib` plus the archive-internal import became this project's module header: `module`, the specific
   Mathlib modules each file needs (as reported by Lean's `#min_imports`, plus the modules that define the
   namespaces the file opens), and `@[expose] public section`. No file imports all of Mathlib, to keep builds light.
   No declaration here has the name of a Mathlib declaration; the validation imports all of Mathlib next to these
   files to prove it.
2. A provenance comment and a module description were added at the top of each file.
3. `PerronPsi.lean`: deprecated names replaced in proofs: `if_pos` → `ite_eq_left` (5 places), `if_neg` →
   `ite_eq_right` (6), `if_true` → `ite_true` (1).
4. `PerronPsi.lean`, proof of `truncated_perron_psi`: one `show` that restates the goal in a different form became
   `change`, as the style linter asks.
5. `PerronKernel.lean`, lemma `le_of_forall_large`: its statement has two hypotheses the proof does not use. They are
   kept, so that the statement stays word for word the archive's, and the unused-variable warning is switched off
   for that one lemma with a comment saying why.

## Check for updates to the original

The original may change: the author may re-release or correct it, and independent replication of the full proof is
still in progress. **Check before porting anything further, and every few weeks while this code is in use.** There
are two places to look:

- https://alpo.ge and the note `remark.pdf` (a new note or new archive parts mean a new release);
- the mirror https://github.com/tamnd/riemann-lean (it records the hash of every archive file; a change to either
  file in the table above means this port is stale).

If a source file has changed: re-port that file, redo the changes listed above, update the hashes and the commit
in this README, and re-run the validation.

## How this is validated

The checks are end-to-end scripts that run the real toolchain on these files. They are kept in `local/validate/`
on the machine that did the port, outside version control.

| Script | What it does |
|---|---|
| `ports_e2e.py --group perron` | No `sorry` or added axioms; every statement identical to the archive's; each file elaborates from source with no warnings; the build succeeds; only the three standard axioms are reached; an independent kernel checker accepts each file; the kernel bound is restated word for word and the formula is applied to the zeta function; all of Mathlib is imported next to the two files, which fails if any name here is also a Mathlib name |
| `archive_updates.py` | The update checks above, against the live site and the mirror |

## Relation to what PNT+ already has

- **A different Perron formula.** `PrimeNumberTheoremAnd/PerronFormula.lean` proves the formula for the smoothed
  kernel `x ^ s / (s (s + 1))`, with no truncation; `IEANTN/KadiriEq15.lean` uses it. This folder has the
  sharp kernel `x ^ s / s` truncated at height `T`, which is the one the explicit formula for `ψ` is derived from.
  The two do not replace each other.
- **Vocabulary.** The statement writes the von Mangoldt sum as a finite sum over `Finset.Icc 1 ⌊u⌋₊`. A statement
  through `Chebyshev.psi` is not here yet.
- **Overlapping tools.** `PerronKernel.lean` integrates around rectangles with its own helper lemmas; PNT+ has
  rectangle-integral machinery of its own (`Rectangle.lean`, `ResidueCalcOnRectangles.lean`). A reviewer applying
  the project's "reuse over reinvention" rule may ask why it is not used.

## Not yet done

Before this can be a pull request to PNT+ (`CONTRIBUTING.md`, `PULL_REQUEST_STYLE.md`):

- raise it on the project's Zulip channel first: it is new files and about a thousand lines;
- `@[blueprint]` entries on the two main results, and `private` on helpers that are only scaffolding;
- a decision, with the maintainers, on the overlapping tools above.
