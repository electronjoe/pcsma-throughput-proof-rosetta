# Proof Atlas Lessons Learned — `pcsma-throughput-proof-atlas` Pilot

Empirical friction points, bugs, and improvement ideas encountered while formalizing Section V of **Tarzjani & Krishnamachari (2025)**, *Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network* (`arXiv:2503.09869v1`) using Proof Atlas `v0.12.0` (`leanprover/lean4:v4.33.1`).

---

## 1. Unlabeled `\begin{theorem}` Environments (`source_mappings`)

- **Observed friction:** In `manuscript/tex/new_main.tex:296`, Theorem 1 is written as `\begin{theorem}` with no `\label{...}` immediately following it (the authors placed `\label{eqn:stat_dist}` inside the `align` environment on line 298 instead). Running `import_arxiv.py` aborted with:
  ```text
  manuscript/tex/new_main.tex:296: assign a stable source mapping for this unlabeled claim
  ```
  Although the error message and `SKILL.md` (lines 65, 83) anticipate a stable source mapping, neither `atlas.py` nor `import_arxiv.py` implemented a `source_mappings` field in `project.json` or a `--source-map` CLI flag.
- **Root cause:** `atlas.py:inventory()` unconditionally raised `ValueError` whenever `\label{...}` was absent right after `\begin{<env>}`.
- **Fix implemented (branch `source-mappings-and-extra-claims` in `~/proof-atlas`):**
  - Added optional `source_mappings` in `project.json` (mapping `"path:line"` to either `"claim-id"` or `{"id": "...", "title": "..."}`), strictly validated so any unmatched/stale key fails closed.
  - Added repeatable `--source-map PATH:LINE=CLAIM_ID` to `atlas.py init` and `import_arxiv.py`.
- **Further improvement for `proof-atlas`:** When `import_arxiv.py` hits an unlabeled theorem environment, emit an actionable hint showing the exact `--source-map <path>:<line>=<suggested-id>` invocation (and inspect any inner `\label{...}` inside the environment body as a suggested slug).

## 2. Unnumbered Prose, Equation, Algorithm, and Worked-Example Claims (`extra_claims`)

- **Observed friction:** Engineering papers (especially IEEE conference papers) frequently state major technical results outside `\newtheorem` blocks—here Section V contained only two theorem environments (Lemma 1 and Theorem 1), while the Markov property of $\{S(t)\}$ (L268–294), the throughput formula Eq. (17) (L354–361), Algorithm 1 (L363–416), and the 3-node worked example Eq. (18) (L484–552) were prose/equations/algorithms.
- **Fix implemented (branch `source-mappings-and-extra-claims` in `~/proof-atlas`):**
  - Added optional `extra_claims` in `project.json`: explicit verbatim line-range records (`id`, `kind`, `title`, `file`, `start_line`, `end_line`, optional `adjacent_proof`) validated against SHA-256-bound `tex` sources and fed through the exact same `manuscript_claims()` / `build()` / `review-inputs` / `manifest` pipeline without editing the pinned arXiv TeX.
- **Further improvement for `proof-atlas`:** Document `source_mappings` and `extra_claims` in `SKILL.md` and `references/author-guide.md`, and consider an opt-in helper to scan `\begin{algorithm}` blocks as candidate claims during `import_arxiv.py`.

## 3. Nested `\begin{proof}...\end{proof}` Inside Theorem Environments

- **Observed friction:** Both Lemma 1 (L255–266) and Theorem 1 (L296–352) nest `\begin{proof}...\end{proof}` *inside* `\begin{lemma}...\end{lemma}` / `\begin{theorem}...\end{theorem}` (a common `IEEEtran` / `amsthm` pattern). Previously `atlas.py:inventory()` only scanned *after* `\end{<env>}` for proofs, setting `adjacent_proof: false` even though the proof was inside the captured excerpt.
- **Fix implemented:** Also check for `\begin{proof}...\end{proof}` inside `clean[start.end():end]` when computing `adjacent_proof`.

## 4. IEEEtran PDF Heading Matching (`0/2 unique PDF headings`)

- **Observed friction:** Even with `pdftotext`, `pdftoppm`, `PyMuPDF` (`fitz`), and `Pillow` installed, `import_arxiv.py` reported `0/2 unique PDF headings` for `Lemma 1` and `Theorem 1` on the IEEEtran two-column PDF (`manuscript/paper.pdf`), leaving both in `unmatched_pages` for manual page entry.
- **Suggested fix for `proof-atlas`:** Inspect `import_arxiv.identify()`'s regex against IEEEtran formatting (where `Lemma 1.` / `Theorem 1.` may be rendered with italic/bold kerning, leading indentation, or `Lemma 1:` / `Theorem 1.` followed immediately by body text on the same line rather than a standalone heading).

## 5. `audit_lean.py --batch` Reflection Latency and Zero Progress Output

- **Observed friction:** While `audit_batch` runs a single batched `lake --no-cache build`, it still launches one separate `lake env lean` reflection subprocess per claim. When `Prelude.lean` imports `Mathlib.Probability.Independence.Basic`, each reflection subprocess spends ~20–25s loading Mathlib `.olean`s, so a 6-claim package spends ~2+ minutes in reflection with zero stderr progress output (making long audits look hung).
- **Suggested fixes for `proof-atlas`:**
  1. Print a brief per-claim progress heartbeat to stderr (`[k/N] Auditing <expected> ...`) inside `audit_batch`.
  2. Better yet, evaluate all claims in a package inside a **single** combined Lean reflection script (importing the union of contracts once), cutting `N × 22s` down to `~1 × 25s`!

## 6. Derived Witness Type Placement for `Prop`-Valued Typeclasses

- **Observed friction:** Adding `[Countable S]` and `[Countable U]` to `Statements/Lemma1.lean` caused `audit_lean.py`'s derived witness proposition to move `Countable S` and `Countable U` out of the `∃` binder prefix and into the `∧` body (since `Countable` is a `Prop` rather than a `Type`, just like `IsProbabilityMeasure` and `DiscreteMeasurableSpace`). The error message printed the exact expected type immediately, which made fixing it easy, but a one-line note in `SKILL.md` ("`Prop`-valued typeclass binders land in the `∧` body, `Type`-valued ones in `∃`") or running `--print-witness-type` before writing `Examples/` avoids the round-trip.

## 7. High Value of `manuscript-edits.json` + Statement-Locked Correspondence on Real Papers

- **What worked exceptionally well:**
  - Separating `Statements/`, `Routine/`, `Proofs/`, `Examples/`, and generated `Assembly.lean` caught real mathematical subtleties early:
    - For $T \ge 3$, states with adjacent nodes at mismatched nonzero counters (e.g., $(2, 1)$ on an edge $0-1$ with $T = 3$) are *transient*, not recurrent—catching this before locking `Statements/CsmaMarkov.lean` led to the cleaner, exact Doeblin minorization theorem (`Routine/Doeblin.lean`) that holds for all $T \ge 1$.
    - On uncountable discrete spaces, `{X_n = x_n}` suffers from product $\sigma$-algebra non-measurability (Nedoma's pathology), confirming why "discrete random variables" in Lemma 1 requires `[Countable S] [Countable U]`.
  - Formalizing Section V against verbatim `new_main.tex` surfaced three concrete manuscript discrepancies—Theorem 1 Eq. (7) `"neighbour of j"`, Algorithm 1 line 396 missing neighbor-silence guard, and Algorithm 1 line 408 missing factor of $T$—all cleanly captured in `manuscript-edits.json` without modifying the pinned arXiv snapshot.

## 8. Correspondence Review & Hosting Workflow Notes

- **Skeptical-referee blind review caught real subtleties:** Running completely isolated Blind Paper Reader, Blind Lean Reader, and Skeptical Referee subagents surfaced genuine boundary/scope issues that the proof-writing agent had glossed over:
  - Upper boundary $p_i = 1$ genuinely breaks uniqueness and steady-state convergence in the manuscript (`T = 2, n = 1, p_0 = 1` is period-2; 3-node path with `p = (1, 1, 1)` splits into two disjoint period-2 cycles).
  - Lower boundary $p_i = 0$ was unnecessarily excluded by Lean's `0 < p i ∧ p i < 1` guard (Doeblin minorization at $\mathbf{0}$ still holds on $[0, 1)^n$).
  - `claim:throughput_eq17` proved single-slot stationary occupancy under $S(0) \sim \pi$ (`t ≥ T - 1`) rather than asymptotic Birkhoff / Cesàro time-average convergence from arbitrary $S(0)$.
  - Three witness conjuncts (`witness_lemma1`, conjunct 3 of `witness_csmaMarkov`, conjuncts 2–3 of `witness_throughputEq17`) used degenerate `Measure.dirac ()` / `T = 1` probability spaces.
- **`paper_refs` / `lean_refs` type constraint:** `author_review.py:save_comparison` requires `paper_refs` and `lean_refs` to be nonempty **strings** (not lists of strings), whereas `correspondence.md` says "corresponding `paper_refs` and `lean_refs`" without explicitly stating the JSON type. Mentioning `"paper_refs" (string)` and `"lean_refs" (string)` in `correspondence.md` would prevent schema mismatches.
- **Bash quoting hazard with LaTeX `$tx_i$` in `manuscript-edits.json`:** Writing LaTeX snippets via unquoted shell heredocs expands `$tx_i` / `$succP`; Proof Atlas could provide a small `atlas.py add-edit` helper that validates `original` is an exact substring of the pinned `manuscript/tex/...` file!
- **Bundled `tools/proof-atlas/` snapshot:** Because this pilot used new `source_mappings` / `extra_claims` features from the `source-mappings-and-extra-claims` branch of `~/proof-atlas`, bundling `tools/proof-atlas/` into the repo (as required by `github-pages.yml`) automatically ensures GitHub Pages rebuilds cleanly even before those changes merge upstream into `proof-atlas`.
- **GitHub Pages deployment outcome (`hosting.py --publish`):**
  - `hosting.py --publish` smoothly created the public repository, pushed `main`, configured Pages workflow mode, and deployed live to `https://electronjoe.github.io/pcsma-throughput-proof-atlas/` (HTTP 200 verified across `index.html`, `proofs/index.html`, `progress.html`, `manuscript.pdf`, `VERIFICATION.md`, `edits.html`, and `review.html`).
  - Minor cleanups for `proof-atlas`: (1) `references/github-pages.yml` still pins `actions/checkout@v4`, `actions/upload-pages-artifact@v3`, and `actions/deploy-pages@v4`, which emit GitHub Actions `Node.js 20 is deprecated` annotations; updating to current Node 24-compatible action majors will keep runs warning-free. (2) On initial publish, pushing `main` and explicitly dispatching `pages.yml` triggered two back-to-back runs (`push` + `workflow_dispatch`); `hosting.py --publish` could skip `workflow_dispatch` if a `push` run for `HEAD` is already queued/in-progress.
