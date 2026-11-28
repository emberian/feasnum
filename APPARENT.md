# Occurrence-Based Identification, Literal Condition II, and Bounded Search

This report documents two standalone modules:
- [apparent.rs](kernel/src/apparent.rs): an occurrence-based natural-deduction verifier with **no hash-consing in the trusted kernel**, timely part-by-part identity derivations (`1961` p. 212, `1981` p. 277, `1995` p. 31), and Esenin-Volpin's literal `1961` p. 211 arrow-product recurrence ($F_p, G_p, H_p$) alongside `1981` p. 280 slot-identified arrow closure.
- [search.rs](kernel/src/search.rs): a branch-and-bound skeleton search for shortest refutations of $T_1[S^n 0]$ in the six-rule implication/universal calculus (`Ax, Hyp, Lam, Gen, Mp, Inst`).

Run `cargo run --release --manifest-path kernel/Cargo.toml --bin apparent_check -- --teeth` to verify the negative-control suite, `--bin apparent_check` for the occurrence and Condition II replays, and `--bin apparent_check -- --search [METRIC N [BUDGET]]` for the bounded searches. ([CLI driver](kernel/src/bin/apparent_check.rs)) Every number below is in a file under [`replay/`](replay/): `apparent_check.txt`, `apparent_check-teeth.txt`, `search-*.txt`.

---

## 1. Is the 124-Line Contradiction Real or Apparent? (`apparent.rs`)

In `apparent.rs`, every written token in a proof allocates a fresh `OccId(u32)` with a strictly increasing arrival tick $\tau(o)$. Structural or pointer equality in Rust never licenses inference. Instead, `Store` issues an explicit `IdCert` (`id(o_1, o_2)`) at tick $T$ only when:
1. **Timeliness (`1981` p. 277):** both $o_1$ and $o_2$ have already arrived ($\tau(o_1) < T$ and $\tau(o_2) < T$).
2. **Parts before composite (`1961` p. 212):** `id_parts(a, b, [c_1..c_k])` checks matching head constructors (with locally resolved de Bruijn indices for bound variables) and already-arrived certificates $c_i : \mathrm{id}(\mathrm{arg}_i(a), \mathrm{arg}_i(b))$ ($\tau(c_i) < T$), charging $+1$ tick per node; `sym` and `trans` are explicit $+1$-tick acts.
3. **Gated detachment and contradiction:** `mp(fact, imp, cert)` and `contradict(fact, neg, cert)` require a valid `IdCert` pairing `fact` with the antecedent occurrence inside `imp` / `neg`.

`--teeth` verifies rejection of untimely identifications ($\tau(o) \ge T$), composite identifications missing prior part certificates, implicit symmetry/transitivity without `sym`/`trans`, and mismatched bound-variable scopes ($\forall x\forall y\,F(y)$ vs. $\forall x\forall y\,F(x)$).

### Measured Occurrence & Collation Verdict Across Classical Refutations

Here `writes` counts concrete postorder syntax tokens written, `ids` counts total `IdCert` acts across the entire derivation, and `id_ticks` counts the part-by-part identification ticks spent at the final `Contradict` step pairing $F(\theta)$ with $\neg F(\theta)$:

| Derivation | Target $\theta$ | DAG lines | Token `writes` | Total `ids` | Final `id_ticks` | Write + id ticks |
|---|---|---:|---:|---:|---:|---:|
| `direct(8)` | $S^8 0$ | 20 | 214 | 54 | **10** | 268 |
| `lemma_s8` | $S^8 0$ | 19 | 166 | 34 | **10** | 200 |
| `direct(64)` | $S^{64} 0$ | 132 | 8,782 | 2,210 | **66** | 10,992 |
| `direct(1024)` | $S^{1024} 0$ | 2,052 | 2,106,382 | 526,850 | **1,026** | 2,633,232 |
| `boolos(10)` | $S^{1024} 0$ | 106 | 25,247 | 4,277 | **1,026** | 29,524 |
| **`cuts(2, 10)` (Solovay 2-cut)** | $2^{2^{S^{10} 0}}$ | **124** | **2,988** | **618** | **14** | **3,606** |
| **`cuts(2, 10)` (unfolded tree)** | $2^{2^{S^{10} 0}}$ | **525** | **11,948** | **1,949** | **14** | **13,897** |
| `ferrante_rackoff(2, 10)` | $2^{2^{S^{10} 0}}$ | 513 | 17,132 | 4,767 | **14** | 21,899 |
| `solovay_graph(2, 10)` | $2^{2^{S^{10} 0}}$ | 1,223 | 120,698 | 37,593 | **14** | 158,291 |

**Verdict (answering `7c`):**
- On **unary numerals** ($S^{1024} 0$), even Boolos's 106-line higher-order compression must construct and collate the explicit 1,025-symbol unary numeral at the end (`id_ticks = 1,026`, `29,524` total ticks).
- On **exponential terms** ($\theta = 2^{2^{S^{10} 0}}$, 13 symbols, so $F(\theta)$ has 14), **syntactic occurrence identification is cheap and the contradiction is real, not apparent**: the entire 124-line DAG refutation writes 2,988 tokens, performs 618 timely part-by-part identifications, and identifies the final $F(2^{2^{S^{10} 0}})$ against $\neg F(2^{2^{S^{10} 0}})$ in **14 ticks** (`3,606` ticks total on the DAG; `13,897` unfolded to a tree). Because `ExpStep` and `SuccExp0` rewrite abbreviated termoids in place without unrolling unary strokes, syntactic collation alone cannot block $T_1[2^{1024}]$ once total $2^x$ is admitted.

---

## 2. Literal 1961 Condition II ($F_p, G_p, H_p$) vs. Normalisation

Wave 1's `clos0` counter in `kernel.rs` evaluated higher-order proof closures (`Lam`/`Gen`) and counted $16, 256, 4096$ `Step0` hits. `apparent.rs` instead implements Esenin-Volpin's **printed first-order arrow-product recurrence** from `1961` p. 211 directly on the arrow poset (`extend` at lines 376–390: $(t \to x) \times (s(x) \to y) = s(t) \to y$, forming $G_p = \{f_p\} \cup (F_p^* \times f_p)$ and $H_p = G_p \times F_p^*$) under three port-linking regimes: `Local` (binder ports linked within subformulas), `Detach` (`1981` p. 280 slot links propagated across `ImpE` detachments), and `Sealed` (closed universal lemmas sealed at `AllI`).

| Proof & Layout | Mode | Lines | Basic seeds | $\lvert\widetilde{F}\rvert$ | Max arrow tokens | Max ground value in $\widetilde{F}$ | Total ticks (incl. products) |
|---|---|---:|---:|---:|---:|---|---:|
| `cuts(1, 4)` ($2^4$) DAG | `Detach` | 54 | 19 | **38** | 13 | $16$ | 1,167 |
| `cuts(1, 4)` ($2^4$) Tree | `Detach` | 114 | 37 | **56** | 13 | $16$ | 2,302 |
| `cuts(1, 8)` ($2^8$) DAG | `Detach` | 62 | 23 | **58** | 21 | $256$ | 1,883 |
| `cuts(1, 8)` ($2^8$) Tree | `Detach` | 198 | 65 | **100** | 21 | $256$ | 4,478 |
| **`cuts(2, 10)` ($2^{1024}$) DAG** | `Local` | 124 | 46 | **152** | **28** | **$2^{1024}$** | 6,880 |
| **`cuts(2, 10)` ($2^{1024}$) DAG** | `Detach` | 124 | 46 | **151** | **28** | **$2^{1024}$** | 6,880 |
| **`cuts(2, 10)` ($2^{1024}$) DAG** | `Sealed` | 124 | 46 | **46** | **12** | $1,024$ | 3,696 |
| **`cuts(2, 10)` ($2^{1024}$) Tree** | `Detach` | 525 | 166 | **300** | **28** | **$2^{1024}$** | 19,114 |
| **`cuts(2, 10)` ($2^{1024}$) Tree** | `Sealed` | 525 | 166 | **166** | **12** | $1,024$ | 14,391 |

**Exact mechanism:**
1. **Syntactic cardinality stays polynomial:** Unlike higher-order cut elimination, literal first-order arrow multiplication on `cuts(2, 10)` generates **151** distinct arrow texts on the DAG (**300** on the unfolded tree), with maximum token length **28** and total cost **6,880** ticks. It composes exponential subterms symbolically and never unrolls `ExpStep` into $2^{1024}$ unary strokes.
2. **Semantic ground value hits $2^{1024}$:** When detachment links propagate across `ImpE` (`Detach`/`Local`), those 151 arrows assemble a 28-symbol closed subterm whose ground value is **$2^{1024}$** (whereas sealing closed lemmas caps ground subterms at $2^{10} = 1,024$). Thus Condition II blocks `cuts(2, 10)` **not** by blowing up syntactic arrow count $|\widetilde{F}|$, but only when paired with **Condition I/II partial-term designation** ([MSPT.md](MSPT.md)): the composed 28-token termoid fails to designate in any short series $K$ with $M_K < 2^{1024}$.

---

## 3. Shortest-Contradiction Search (`search.rs`, `Q2a`)

**What is searched.** Proofs built from six rules: axiom, hypothesis, $\to$I (`Lam`), $\forall$I (`Gen`), $\to$E (`Mp`),
$\forall$E (`Inst`), over formulas in $\bot, F, =, \to, \forall$. The kernel also has $\land, \lor, \leftrightarrow, \exists$,
$\bot_E$ and $\bot_c$; those rules are not in the search space, and nothing here shows they cannot shorten a
refutation. Every minimum below is a minimum over six-rule proofs.

**What kind of result.** Each line is the output of a computation by `search.rs` that reports `0` unresolved
skeletons under a budget one below a witness. The search is trusted code. Its completeness rests on the following
reductions, argued in comments in the source and not machine-checked:

- for every metric: shape unification of skeletons (`Types`), and `bound`, a lower bound on the cost of every
  completion of a partial skeleton;
- `symbols`: Robinson unification on elimination-only skeletons (`concrete_filter`, which keeps every skeleton that
  contains a hypothesis, `Gen` or `Lam`), then bounded term-stock completion (`Stock`);
- `bytes`: `concrete_filter` only; `Stock` is not called. `bound` charges 2 bytes per axiom or hypothesis record and
  3 per other record, the least lengths `encode_stream` writes for them (`--teeth` checks the accountant against the
  encoder on 22 witness proofs), and `mandatory_bytes` charges the header and the formulas of `Zero0`, `NotTheta`
  and, for $n > 0$, `Step0`, which every refutation uses;
- `dag` and `tree` below the direct bound: the claim that such a proof needs a hypothesis, a discharge, a
  generalisation and two instantiations (the `b-4` split), the normal-spine trace on the propositional skeleton
  (`trace`), and re-insertion of quantifier chains (`decorations`), each candidate checked by `trace` and by
  `fo_complete` with the depth equations of `depths_possible`. `trace` panics on an axiom outside
  $\{Zero0, Step0, NotTheta\}$ instead of keeping the skeleton (`--teeth`).

**Results, six-rule calculus, all 8 axioms of $T_1[S^n 0]$** (`SuccExp0`, `ExpStep`, `ZeroAdd`, `ExpCong`, `Cong0` included):

| Metric | $n = 0$ | $n = 1$ |
|---|---|---|
| `sym_lines` (sum of conclusion tree sizes over DAG lines) | **7** (budget 6: `0` states) | **24** (budget 23: `351` states, `0` unresolved) |
| length of `encode_stream` (`FNP1`) | **23** bytes (budget 22: `0` states) | **60** bytes (budget 59: `64` states, `0` unresolved) |

The byte row is about the canonical encoder, which writes every conclusion and hypothesis formula. It is not the
length of the shortest stream the verifier accepts: `verify_stream` rebuilds the axioms itself, and a hand-written
12-byte stream (header, two axiom records, one detachment) is an accepted closed refutation of $T_1[0]$
(`--teeth`).

**Results, six-rule calculus, axioms $\{Zero0, Step0, NotTheta\}$:**

| Metric | Minimum | Range searched | Largest run |
|---|---|---|---|
| `dag_lines` | $3$ at $n = 0$; $2n + 4$ ($6, 8, \dots, 18$) | $0 \le n \le 7$ | $n = 7$, budget 17: `60,180,083` states, `0` unresolved |
| `tree_lines` | $3$ at $n = 0$; $3n + 3$ ($6, 9, 12, 15$) | $0 \le n \le 4$ | $n = 4$, budget 14: `130` states, `0` unresolved |
| `prop-dag` (`Step0` body schematic, quantifier rules erased) | $n + 4$ ($6, \dots, 12$) | $2 \le n \le 8$ | $n = 8$, budget 11: `425,738` states, `0` unresolved |
| `prop-tree` | $2n + 3$ ($7, \dots, 15$) | $2 \le n \le 6$ | $n = 6$, budget 14: `6,822` states, `0` unresolved |

For `dag_lines` with $n \le 4$ and `tree_lines` with $n \le 3$ the budget is excluded by `bound` at the root (`0`
states): the mandatory axioms, joins and quantifier steps already exceed it. At $n = 8$ the two-step lemma `L_2`
gives a 19-line refutation, below $2 \cdot 8 + 4 = 20$ (`replay/search-dag-8-upper.txt`; no lower bound was run at
$n = 8$).
