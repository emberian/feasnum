# HORSESHIT

What is broken, circular, smuggled in by fiat, or overclaimed—in the published literature, in the ultrafinitist
programme itself, and in our own earlier notes—now that a real multi-measure proof kernel (`kernel/`) and primary-scan
checks are in hand.

---

## 1. Every formalisation smuggles "feasible" in somewhere else

Each of the five designs in [`DESIGNS.md`](DESIGNS.md) has a clean mathematical core, and every single one of them
performs a quiet bait-and-switch if offered as a *foundation* for "feasible numbers do not reach $10^{12}$ or $2^{1000}$":

1. **Design 1 (`ZF_N`, byte budget on a proof stream) does not protect $2^{1000}$ or even $2_{16}$.**
   With DAG sharing, $T_1[2^{1024}]$ is refuted in ~1.5 KB; even if formulas are forced to be written out in full as
   unshared trees (`sym_lines_tree`) and $\leftrightarrow$ is banned, Solovay's 2-argument truth-value graph
   (`refute_solovay_graph` in `kernel/src/derivations.rs`) refutes $T_1[2_h]$ in **$O(h)$ lines and $O(h^2)$ symbols**.
   Under a proof-length cap $N$, "large numbers behave like $\infty$" only begins at **towers of height $\Omega(N)$**
   ($2_{200}$, not $2^{1000}$). If your intuition is cryptography's "$2^{128}$ steps cannot be executed", proof-length
   budgets in first-order logic with cut refute you in a few kilobytes.

2. **Design 2 (Sazonov's `FEAS`: normal proofs + term size) bans lemmas by fiat and uses a bignum in the metatheory.**
   - Sazonov does not derive "$2^{1000}$ is infeasible" from proof resources; he **writes $\neg F(2^{1000})$ into the
     Main Axiom** and **bans Modus Ponens (`cut`)** specifically so Solovay's shortening cannot fire. As Walter Dean
     (`sources/44-dean-2018.md`) points out, banning cut has no independent motivation outside the conclusion it was
     chosen to protect: ordinary mathematicians prove lemmas (`A` and `A -> B`) and detach them every thirty seconds.
   - Worse, bounding only *term size* on normal proofs while leaving *proof length* unbounded admits normal derivations
     whose height is a **tower of exponentials** (`Orevkov 1982 Thm 1`: a theorem with a $(41k + 7)$-line cut proof has
     no cut-free proof of height below $2 \cdot 2_k + 1$). Nobody can write or check a $2_{10}$-line proof, even if every
     term in it has $\le 20$ symbols.
   - And when we mechanise `feas_metatheorem : Normal FEAS ⊥ → termSize d ≥ 2^1024` in Lean 4, the right-hand side
     `2^1024` is literally evaluated by GMP bignum arithmetic inside Lean's C++ kernel: **the metatheory computes the
     exact number the object theory denies exists.**

3. **Design 3 (Esenin-Volpin's 1961 Condition II arrow closure vs. 1981 `wdc`) splits into two halves—one is
   cut-elimination in disguise, and the other breaks as soon as $+, 2^x$ exist.**
   - When `kernel/` computes Esenin-Volpin's 1961 Condition II arrow closure (`clos0`: ground instances of `Step0`
     produced by closing substitution arrows under cut reduction) on `one cut level` ($2^4, 2^8, 2^{12}$), the counts are
     **`16`, `256`, `4096`**—matching `unfolded normal` (`16`, `256`, `4096`) to the exact integer, and overflowing on
     the 124-line refutation of $2^{1024}$ (`2^2^3 = 256` at `exp^2(3)`, `2^1024` at `exp^2(10)`). Paying per term in
     the arrow closure means **lemmas save zero asymptotic work over writing out the normal form**. It is Design 2 with
     call-by-name closure bookkeeping.
   - Conversely, Esenin-Volpin's 1981 `wdc` condition (static acyclicity of variable-occurrence arrows $y \to t(x)$
     without cut-unfolding) catches reusing a quantified lemma node twice in a DAG (`wdcD = CYC` on `one cut level`),
     and on unary-only `boolos tree chain` ($S^{1024} 0$) depth-weighted variable ranges force $w(x_0) = 1023$—**but on
     the unfolded tree of `refute_cuts(2, 10)` ($\theta = 2^{1024}$), `wdc` holds with zero C-cycles and variable weight
     $O(n + h) \approx 14$!** Why? Because `wdc` only bounds syntactic constructor depth, so feasibility was smuggled in
     by restricting primitive constructors to operations that grow Semantic Rank by $+1$ ($Sx$, $\{x, y\}$) and banning
     $2^x$ from the signature.

4. **Design 4 (bounded linear exponentials `!_p`) smuggles feasibility into the resource-index algebra.**
   Restrict $p$ to polynomials and $2^n$ is blocked; allow $2^x$ in indices (elementary linear logic) and $2^n$ returns
   immediately. The index grammar *is* the postulate.

5. **Design 5 (Kreisel–Ehrenfeucht finite pseudo-models) abandons deductive consequence and hits Gödel II.**
   Having a finite model $M_1$ of a proof of $A$ and a finite model $M_2$ of a proof of $A \to B$ gives no model of $B$
   unless $(M_1, v_1)$ and $(M_2, v_2)$ agree on the shared symbols (collation in semantic dress). And by Ville's
   observation, "every `ZF` derivation of $\le l$ lines has a finite pseudo-model" is equivalent over `PRA` to
   $\mathrm{Con}(\mathrm{ZF})$, so no finitary metatheory proves $\forall l$ without smuggling in a reflection principle.

---

## 2. Parikh 1971 §2 as printed has four separate mathematical bugs

Checking the JSTOR page scans of Parikh 1971 pp. 499–501 (`sources/10-parikh-1971.md`) plus executable derivations in
`artifact/feas.py` and `kernel/` showed that Theorem 2.2a/2.2b does **not** merely have a harmless $k = 0$ typo:

1. **$k = 0$ edge case:** $n \cdot e^*(0, 0) = 0$ (and $e^*(2, 0) = 2$ in 2.2b, independent of $n$), falsified by
   `refute_direct(3)` ($n = 3, k = 0, r = 0$).
2. **Off-by-one rank in Definition 2.3 ($k > 0, r_0 = 0$):** Definition 2.3 defines $r(P)$ as the max quantifiers in $A$
   across axioms $A(t) \to \exists x A(x)$ containing $F$, omitting the outer $\exists x$. For quantifier-free $A(x)$,
   $r_0 = 0$, yet $\varepsilon_x A(x)$ has Hilbert–Bernays $\varepsilon$-rank $1$. `refute_boolos_chain` refutes
   $T_1[S^{1024} 0]$ in tree form with $n = 1, k = 21, r_0 = 0$, where $1 \cdot e^*(0, 231) = 231 < 1024$ (and with
   addition + $2^{\bar{j}}$, already at $2^7 = 128 > H(15) = 120$).
3. **False single-exponential bound even at genuine $\varepsilon$-rank $R = 1$ (Sylvester's sequence + actual rank-1
   counterexample):** On p. 501, eliminating $e_1$ ($b_1$ critical formulas) inflates $e_2$'s critical formulas to
   $(b_1 + 1)b_2$, so total branch multiplication satisfies $D_0 = 1, D_i = D_{i-1}(1 + b_i D_{i-1})$: for
   $b_1 = \dots = b_b = 1$, $D_b = 2, 6, 42, \mathbf{1806}, 3\,263\,442$ (Sylvester's sequence minus $1$), already
   exceeding Parikh's $2^{H(4)} = 1024$ at $b = 4$ and growing doubly exponentially $\approx c^{2^b}$. Worse, this is
   **not** merely a loose proof of a true single-exponential theorem: spending uncharged propositional width on a
   quantifier-free first-drop partition $V_j$ (`0 <= j < 2^{2^{20}}`) yields an actual tree-form $T_1[\bar{M}]$
   refutation with $n = 1$, genuine critical $\varepsilon$-rank $R = 1$, and $k \le 102$, where
   $M = 2^{2^{20}} > 2^{H(102)} = 2^{5253}$! Across $R$ occupied ranks, the valid majorant $W_R(k)$ requires a tower of
   height **$2R$**, not $R$.
4. **Missing $0, 1$ in Theorem 2.2b (p. 501):** Defining $A_j = [2^{2^j}, 2^{2^{j+1}})$ starts at $A_0 = [2, 4)$ (or
   $A_1 = [4, 16)$ as indexed on the scan), omitting $0$ and $1$, so interpreting $F(x)$ as $\exists j < i (x \in A_j)$
   falsifies $F(0)$! Replacing the union by the initial segment $x < 2^{2^i}$ ($0 \le i \le N$) fixes it.

---

## 3. Unpriced computational compression inside "true $\Pi_1$ axioms of $PA^+$"

Both Parikh's §2 setup and our `T1[theta]` / `T2[theta]` theories treat true universal arithmetic equations (`SuccExp0`,
`ExpStep`, `ZeroAdd`, `ExpCong`, or arbitrary primitive recursive defining equations in $PA^+$) as **1-line unit-cost
axioms**, and treat $\theta$'s semantic value $\mathrm{val}(\theta)$ as an external oracle promise:

- **Uniform polynomial conservation (`Q3e`) is false:** Let $g(e, j)$ be the primitive recursive indicator returning $0$
  iff the instance $\mathrm{inst}(e, e, j)$ has a $PA^+$ proof of $\le 2^j$ symbols, and $1$ otherwise. Diagonalising at
  $e_0 = \ulcorner g(u, v) \neq 0 \urcorner$ gives $\theta_j := g(\bar{e}_0, \bar{j})$ of standard value $1$. In
  $T_1[\theta_j]$, assuming $\theta_j = 0$ gives $F(\theta_j)$ from $F(0)$ and `Cong0`, contradicting $\neg F(\theta_j)$
  to prove $\theta_j \neq 0$ in **$O(j)$ symbols with $n = k = R = 0$**, whereas *every* $F$-free $PA^+$ proof of
  $\theta_j \neq 0$ requires $> 2^j$ symbols!
- Moral (familiar from `plonky3-recursion` `52e1fab` in `breadstuffs`): **any unpriced parameter or ambient theory promise
  absorbs arbitrary computation.**

---

## 4. Esenin-Volpin's `ZF` consistency sketch breaks at Extensionality vs. Reflection

Reading Esenin-Volpin 1961 (pp. 201–223 from page scans), 1970 (pp. 3–45), 1981 (pp. 274–313), and 1995 (pp. 29–32)
pinpoints where the claimed finitary `ZF` consistency proof comes apart:

1. **Static finite HF truncations $D_l$ falsify Pair, Power Set, Infinity, and Replacement at the top rank.** Union and
   every Separation instance hold in $D_l$, and coextensive empty atoms model failure of Extensionality on urelements,
   but any constructor (`{x, y}`, $\mathcal{P}(x)$, successor) applied at the cutoff rank exits $D_l$, and a constant
   Replacement map from a nonempty set to a top-rank object already refutes full Replacement.
2. **Shifting variable ranges (`1981` `wdc`: $\mathrm{rg}\, x = \{f \le m + w(x)\}$) save the constructors locally by
   breaking `(Ext)` at the border (`1981` p. 306).** If $x$ ranges over $\{0, 1\}$ and $y$ ranges over $\{0, 1, 2\}$,
   $\forall x \exists y (y = Sx)$ holds, **but** two variables of different weights no longer range over the same
   domain, so substituting coextensive sets across different quantifier depths fails at the boundary element $2$.
3. **The proposed 1981 patch ("Carnap extendability / r.s.t.", pp. 298–305) quietly assumes branch compatibility.**
   Showing that local finite range assignments extend compatibly across an r.s.t. without colliding is left open on
   p. 305—and proving that compatibility uniformly for all `ZF` proofs of length $l$ is where $\omega$-consistency /
   reflection enters through the back door, just as Kreisel (1967) and Esenin-Volpin's own 1995 Obninsk retrospective
   ("before 1979 I worked out several 'prototheories'") indicate.
4. **Even the 1961 stroke-count arithmetic was loose:** under the printed 1961 arrow-composition clauses, a derivation of
   $l$ steps reaches stroke count $2^l - 1$ (`1, 3, 7, 15, 31`), whereas 1970 p. 36 states $2^{2^l}$ without derivation.

---

## 5. Horseshit we caught in our own work today (and fixed)

1. **Minimal-logic overclaim in the first draft of `STEP.md` §2:** After proving Theorem 2.1 (no single-occurrence
   *unary* formula $\Phi(P, x)$ over $\{\to, \land, \lor, \forall, \exists, \bot\}$ expresses $\forall y(P(y) \to P(y +
   2^x))$), we initially claimed minimal logic $\{\to, \forall, \bot\}$ without $\bot_c$ forces $\Omega(2^h)$ symbols to
   refute $T_1[2_h]$. **False:** because a refutation ends in $\bot$, Gödel–Gentzen double-negation at the base
   ($\neg\neg F(x)$) makes Solovay's 2-argument truth-value graph $\Psi_k(x, v)$ $\neg\neg$-stable in *pure 6-rule
   minimal logic*, yielding polynomial-symbol, $O(h)$-rank refutations without $\bot_c$ or $\leftrightarrow$. Fixed in
   [`STEP.md`](STEP.md).
2. **Open-node DAG sharing in the first draft of `STEP.md` §3 (`Q1c`):** We initially argued that $F$-free quantifiers
   could not multiply open `Step0` instances in a DAG. **False in Parikh's $\exists$-calculus:** sharing one open
   $F(x) \to F(Sx)$ across $m$ $F$-free existential eigenrule steps $(\exists x\, x = t_i) \to (F(t_i) \to F(St_i))$
   refutes $T_1[S^m 0]$ with $n_{\text{dag}} = 1, k_{\text{dag}} = 0, r = 0$ for every $m \ge 2$! Sound DAG sharing in
   Parikh's theorem applies only to *closed* subderivations. Fixed in [`STEP.md`](STEP.md).
3. **Dropped $n$ factor in `artifact/feas.py`'s `parikh()` helper:** At $r \ge 1$, `parikh()` previously tested
   `e*(r, K) >= val(theta)` instead of `n * e*(r, K) >= val(theta)`, which falsely printed `VIOLATED` on small valid
   derivations like $n = 3, k = 1, r = 1, m = 3$ ($3 \cdot 2^1 = 6 \ge 3$, but $2^1 < 3$). Fixed in
   [`artifact/feas.py`](artifact/feas.py).
4. **"Global shortest line-count proof" without a symbol/skeleton bound is undecidable:** By Buss 1991 (`36` Thm 4.3.5),
   line-bounded first-order provability with function symbols is undecidable because `AllE` can plug in unbounded terms
   at cost $1$ line. Any honest minimality search must either bound bytes/symbols (`Design 1`) or unify over proof
   skeletons (`Orevkov 1982 Lemma 4`).
