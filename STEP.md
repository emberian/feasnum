# What Is a Step?

Resolution of `START.md` problem 1 (`QUESTIONS.md` Q1, Q1a–Q1c, Q3c).

Primary texts and attribution for the claims below:
- **Read directly from page scans by Gemini:** Parikh 1971 (`10`, printed pp. 498–501 at 150 dpi); Esenin-Volpin 1961
  (`03`, printed pp. 202–212 at 150 dpi); Esenin-Volpin 1981 (`06`, printed pp. 274–283 at 140 dpi).
- **Read directly in full text / partial text by Gemini:** Haniková 2026 (`50`, `arXiv:2603.02859`, all 16 pp.); Eberl
  2022 (`50`, `arXiv:2208.13732`, all 16 pp., used together with Mycielski's 1986 abstract for Mycielski's `FIN(T)`
  since JSTOR's Mycielski 1981/1986 PDFs were unavailable); Parikh 1971 (`10`, §§1–4 text); Sazonov 1995 (`11`, §§3–4,
  author text lines 350–800); Pudlák 1998 (`36`, §§3.2–4.2, pp. 555–569); Dragalin 1985 (`23`, pp. 58–59); Orevkov 1990
  (`24`, pp. 242–243, including Theorem 1); and all 34 repository notes under `sources/` (through which Esenin-Volpin
  1959, 1960, 1964, 1970, and 1995 were read).
- **Independent primary-scan audits and proofs by cross-family models (preserved in [`reviews/`](reviews/)):**
  **GPT-6.2 Astra** read Parikh 1971 pp. 499–502 from scans ([`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md),
  contributing the `W_R(k)` majorant, the rank-1 propositional-width construction, the minimal-logic `¬¬`-translation
  argument, the `Q1c` open-node `∃`-eigenrule counterexample, and the `Q3e` diagonal proof) and read all 23 pages of
  Esenin-Volpin 1961 pp. 201–223 from scans ([`reviews/astra-zf-1961-1981.md`](reviews/astra-zf-1961-1981.md)); **Grok**
  pinned `FEAS_0` and normal derivations of Sazonov's Facts 3–5 ([`reviews/grok-sazonov-1995.md`](reviews/grok-sazonov-1995.md));
  **Kimi** built the `Q2a`/`Q8a` upper-bound and threshold suites ([`reviews/kimi-q2-q8.md`](reviews/kimi-q2-q8.md)).

> **Scope note:** Sections 1–3 below analyse the **classical one-sorted theory `T_1[θ]`** (where `2^x` is a total
> function symbol and true `Π_1` equations are unit-cost axioms). For the positive multi-series partial-term and
> collation calculi where Esenin-Volpin's own rejection of total `+, ·, 2^x` and free formula identity is enforced, see
> [`CALCULUS.md`](CALCULUS.md).

---

## 1. Why the theorems disagree by towers

Classically, $T_1[\theta] = \{F(0),\; \forall x(F(x) \to F(Sx)),\; \forall a\forall b(a=b \to F(a) \to F(b)),\; \neg F(\theta)\}$
over true $\Pi_1$ equations for $\{0, S, +, 2^x\}$ is inconsistent for every closed term $\theta$. Across the eighteen
definitions of "step" in `QUESTIONS.md` Q1, the cost $L_\mu(\theta)$ of the shortest refutation takes four distinct
asymptotic shapes as $m = \mathrm{val}(\theta) = 2_h$ grows. The rows collect bounds stated in different measures;
where a row gives an upper bound in one measure and a lower bound in another, it says so, and no $\Theta$ is claimed
across measures:

| Regime | Cost of refuting $\neg F(\theta)$ | What forces or permits it |
|---|---|---|
| **Linear in $\mathrm{val}(\theta)$** | at least $m$ (uses of the successor axiom, or symbols of the largest term) | Cut-free / Prawitz-normal proofs (`11`, `33` Thm 1b, `36` Thm 5.2.3, `42` App. II); Parikh's count with **no** quantifier axiom on an $F$-formula ($k = 0$, where the repaired 2.2a gives $n \ge m$); unary-only terms with Sazonov's term-size bound (`11` Metatheorem). Parikh's *printed* rank $r = 0$ is not in this row: the Boolos chain has printed $r = 0$, $n = 1$, $k = 21$ and refutes $\neg F(S^{1024} 0)$ (§3 item 2). |
| **Logarithmic or below in $\mathrm{val}(\theta)$** | upper bounds: $O(\log m)$ lines, $O((\log m)^2)$ symbols | Cut limited to rank $r = 1$ ($F$ under one quantifier, no $2^x$: Boolos doubling `44` fn. 29; $6\lceil\log_2 m\rceil + 6$ lines); binary numerals over $Q$ with fixed-rank Solovay cuts $F^3$ (`30` Thm 5.1, `36` Lemma 6.3.3). The lower bound cited for this regime is in another calculus and measure: acyclic flow graphs with $+, \cdot$ need $\Omega(\log\log m)$ sequents (`34` Thm 5.1). No matching lower bound in lines or symbols for the first two constructions is established here. |
| **Linear/quadratic in tower height $h = \log^* m$** | upper bounds: $O(h)$ lines, $O(h^2)$ tree-formula symbols | Unrestricted cut on quantified $F$-formulas over $\{0, S, +, 2^x\}$ (`32` Lemma 2.2, `36` Thm 3.4.1, §2 below; measured through $h = 16$). The $\Omega(\log^* m)$ lower bounds of Dragalin (`23`, in $v(\pi)$) and Orevkov (`24` Thm 1, in $l_F$) are in their own measures. |
| **Bounded ($O(1)$ or $O(|\theta|)$)** | $1$ use of `Step0`; $|\theta| = 3h + 1$ max term symbols | Counting only $n$ (closure-axiom occurrences) without $(k, r)$, or counting only `term_max` without normality (`artifact/feas.py`: $n = 1$, $\text{term} = 17$ at $\theta = 2^{1024}$). |

Every disagreement in the literature comes from choosing different coordinates along **four independent compression axes**:

1. **Inference sharing:** proof as a *tree* of formula occurrences (`tree`: Esenin-Volpin 1961 $l_0$, Parikh 1971,
   Dragalin 1985 $v(\pi)$, Buss 1998, Carbone 2000) vs. proof as a *DAG / sequence* (`lines`: Nelson 1986 $\eta$,
   Pudlák 1986/1998, Dean 2018, Orevkov 1990 $l_F[D]$).
2. **Cut & contraction on $F$-formulas:** normal / cut-free (Sazonov 1995, Magidor 2012) vs. acyclic flow-graph cuts
   (Carbone 2000 Thm 5.1) vs. quantifier-rank-bounded cuts (Parikh $r$, Nelson $\tau$, Buss $d$) vs. unrestricted cuts.
3. **Formula sharing:** each line's conclusion written out in full as a *syntax tree* (`sym_tree`: Esenin-Volpin 1959
   $l$, Pudlák 1986 string size without definitions) vs. formulas represented in a shared *hash-consed DAG* or with
   explicit abbreviations (`sym_dag` / `bytes`: Design 1, Sazonov's clause 1).
4. **Term notation & implicit substitution closure:** unary stroke terms $S^m 0$ vs. binary numerals $I_m$ (`31`, `32`)
   vs. exponential terms $2^x$; syntactic `term_max` (`11`) vs. closing substitution arrows $x \to t$ along the proof
   tree (`03` Condition II, `06` `wdc`, `21` $\Gamma_\Sigma$).

A single scalar "step count" collapses three of these axes to zero cost and is immediately gamed along whichever axis
was left unpriced:
- Counting **lines** alone (`dag_lines` or `tree_lines`) ignores term and formula width, making $\neg F(S^{1024} 0)$
  refutable in $106$ DAG lines (`116` tree nodes) via `refute_boolos_chain` even with no arithmetic axioms—because one
  line carries a $1549$-symbol formula (`fmax` in the kernel report). Furthermore, "is $\Gamma \vdash \phi$ provable in $\le k$
  lines?" is **undecidable** when function symbols are present (Buss 1991; `36` Thm 4.3.5), because unbounded terms can
  appear in $\forall$-eliminations at unit line cost.
- Counting **term size** alone (`term_max`) makes $\neg F(2^{1024})$ refutable with maximum term size $17$ (the term
  $2^{2^{S^{10} 0}}$ itself).
- Counting **uses of `Step0`** alone ($n$) makes $\neg F(2_h)$ refutable at $n = 1$ for every $h$.
- Counting **tree-written symbols** (`sym_tree`) makes `vdash_{<= N}` finite and decidable, and stops `refute_boolos_chain`
  on unary numerals, **but does not stop tower-height refutations** once classical logic and $\{+, 2^x\}$ are available.
  Proving that fact settles Q1b and Q3c.

---

## 2. Settling Q1b and Q3c: Single-Occurrence Cut Shortening and Polarity

In `artifact/feas.py`, the Solovay relativisation
$$I_0(x) := F(x), \qquad I_{k+1}(x) := \forall y_k \big(I_k(y_k) \to I_k(y_k + 2^x)\big)$$
mentions $I_k$ **twice**: once negatively and once positively. Unfolded as a formula tree without abbreviations, $|I_h|$
and its quantifier count $r(I_h)$ grow as $\Theta(2^h)$ ($688\,121$ symbols and $r = 98\,303$ at $h = 16$). Q1b asks
whether $L_{\text{sym\_tree}}(2_h)$ is exponential in $h$ for *every* refutation or only for this two-occurrence formula;
Q3c asks whether Parikh's $F$-rank $r$ can be reduced from $\Theta(2^h)$ to $O(h)$.

The answer depends sharply on whether the logic is **minimal/intuitionistic without $\leftrightarrow$** or **classical
(or has primitive $\leftrightarrow$)**.

### Theorem 2.1 (Polarity obstruction without $\leftrightarrow$ or boolean graphs)

Let $\mathcal{L}$ be first-order logic over $\{\top, \bot, \land, \lor, \to, \forall, \exists, =, 0, S, +, 2^x\}$ with
$\neg A := A \to \bot$ and **no** primitive biconditional $\leftrightarrow$ (nor $\oplus$). Let $\Phi(P, \vec{x})$ be any
$\mathcal{L}$-formula in which the unary predicate symbol $P$ occurs **at most once**. Then in every classical structure
$\mathcal{M}$, the operator $S \mapsto \{ \vec{a} \in M^k \mid (\mathcal{M}, S) \models \Phi(P, \vec{a}) \}$ is either
**monotone** in $S \subseteq M$ ($S_1 \subseteq S_2 \implies \Phi(S_1) \subseteq \Phi(S_2)$) or **antitone** in $S$
($S_1 \subseteq S_2 \implies \Phi(S_2) \subseteq \Phi(S_1)$).

*Proof.* By structural induction on $\Phi$. If $P$ does not occur in $\Phi$, $\Phi(S)$ is constant in $S$, hence both
monotone and antitone. If $\Phi = P(t)$, $\Phi(S)$ is monotone. Negation/implication-left $A \to B$ flips monotonicity
to antitonicity when $P$ occurs in $A$ (since $P$ cannot also occur in $B$) and preserves polarity when $P$ occurs in
$B$; $\land, \lor, \forall, \exists$ preserve polarity on whichever single immediate subformula contains $P$. $\square$

**Corollary 2.2 (No direct single-occurrence step $I_k \mapsto I_{k+1}$ without $\leftrightarrow$).** No formula
$\Phi(P, x)$ over $\{\top, \bot, \land, \lor, \to, \forall, \exists, =, 0, S, +, 2^x\}$ with at most one occurrence of
$P$ is equivalent in $\mathbb{N}$ to $\forall y (P(y) \to P(y + 2^x))$, even at $x = 0$.

*Proof.* Set $\psi(S) := \forall y \in \mathbb{N}\, (y \in S \to y + 1 \in S)$. For $S_0 = \emptyset \subset S_1 = \{0\}
\subset S_2 = \mathbb{N}$ we have $\psi(S_0) = \text{true}$, $\psi(S_1) = \text{false}$, $\psi(S_2) = \text{true}$,
which is neither monotone nor antitone along $S_0 \subset S_1 \subset S_2$. By Theorem 2.1, no single-occurrence
$\Phi(P, 0)$ agrees with $\psi$ on all three subsets. $\square$

In particular, in `artifact/feas.py`'s minimal calculus $\{\to, \forall, \bot, =\}$, no *direct uniform unary operator*
$I_{k+1}(x) := \Phi(I_k, x)$ over an arbitrary unstable predicate can use $I_k$ only once. **However, for a refutation
ending in $\bot$ (`¬¬bot -> bot`), Gödel–Gentzen double-negation translation lifts Solovay's 2-argument truth-value
graph into pure minimal logic as well!** Specifically, replacing $F(x)$ at the base $k = 0$ by $\neg\neg F(x)$ makes
$\Psi_0^{\neg\neg}(x, v) := \neg\big((v=0 \to \neg\neg F(x)) \to \neg(v=S0 \to \neg F(x))\big)$ and every recursive
level $\Psi_{k+1}(x, v) = \forall y\, \neg\forall y'\,\dots$ **$\neg\neg$-stable in minimal logic** without classical
$\bot_c$ (`¬¬(A -> bot) -> (A -> bot)` and `¬¬∀y ¬G(y) -> ∀y ¬G(y)` are minimal-logic theorems), while $F(0) \vdash
\neg\neg F(0)$, `Step0` lifts to $\neg\neg F(x) \to \neg\neg F(Sx)$, and $\neg F(\theta)$ refutes $\neg\neg F(\theta)$.
Thus **even in pure minimal $\{\to, \forall, \bot\}$ without $\leftrightarrow$, $T_1[2_h]$ has polynomial-symbol,
$O(h)$-rank refutations**, even though no *unary* single-occurrence definition $I_{k+1} = \Phi(I_k)$ exists. (Attribution
& verification status: `kernel/` Suite B machine-checks the classical `BotC` derivations for Ferrante–Rackoff and
Solovay's signed graph up to $h = 16$; the minimal-logic $\neg\neg$-translation extension is a proof-theoretic argument
due to **GPT-6.2 Astra** in [`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md) §6, not yet built as a
separate object derivation in `kernel/`.)

### Theorem 2.3 (Positive resolution of Q1b and Q3c in classical logic and with $\leftrightarrow$)

In **classical** first-order logic (Parikh's setting in `10` §2), both the tree-formula symbol blow-up and the
exponential rank blow-up disappear completely—even **without** primitive $\leftrightarrow$:

1. **With primitive $\leftrightarrow$ (Ferrante–Rackoff, `36` Thm 3.2.1):** Add the true $\Pi_1$ axiom $0 \neq S0$ (i.e.
   $0 = S0 \to \bot$). Since $(A \to B) \equiv (\neg A \lor B)$ classically, define for $k \ge 0$:
   $$I_{k+1}^{\leftrightarrow}(x) \;:=\; \forall y_k\, \exists b_k\, \exists w_k\; \Big(
     \big((b_k = 0 \land w_k = y_k) \lor (b_k = S0 \land w_k = y_k + 2^x)\big)
     \;\land\; \big(I_k^{\leftrightarrow}(w_k) \leftrightarrow b_k = S0\big) \Big).$$
   - If $I_k^{\leftrightarrow}(y_k)$ is false, $b_k = 0, w_k = y_k$ makes both conjuncts true ($I_k^{\leftrightarrow}(y_k)
     \leftrightarrow 0 = S0$, i.e. $\bot \leftrightarrow \bot$).
   - If $I_k^{\leftrightarrow}(y_k)$ is true and $I_k^{\leftrightarrow}(y_k + 2^x)$ is true, $b_k = S0, w_k = y_k + 2^x$
     makes both conjuncts true ($I_k^{\leftrightarrow}(y_k + 2^x) \leftrightarrow S0 = S0$).
   - Conversely, any witness $(b_k, w_k)$ forces either $b_k = 0 \land \neg I_k^{\leftrightarrow}(y_k)$ or
     $b_k = S0 \land I_k^{\leftrightarrow}(y_k + 2^x)$, hence $I_k^{\leftrightarrow}(y_k) \to I_k^{\leftrightarrow}(y_k + 2^x)$.
   - **Counts:** $I_k^{\leftrightarrow}$ occurs **once** in $I_{k+1}^{\leftrightarrow}$. Thus $|I_h^{\leftrightarrow}| =
     \Theta(h)$ symbols as an unshared syntax tree, $F$ occurs **once** in $I_h^{\leftrightarrow}$, and $I_h^{\leftrightarrow}$
     contains **$3h$ quantifiers**. Proving the equivalence $I_{k+1}^{\leftrightarrow}(x) \leftrightarrow \forall y_k
     (I_k^{\leftrightarrow}(y_k) \to I_k^{\leftrightarrow}(y_k + 2^x))$ takes $O(1)$ lines of formula size $O(k)$ at
     level $k$, so refuting $T_1[2_h]$ takes **$O(h)$ DAG lines, $r = 3h + O(1)$ quantifiers, and $O(h^2)$ total
     tree-formula symbols**.

2. **Without primitive $\leftrightarrow$, in pure $\{\to, \bot, \forall\}$ + classical $\bot_c$ (Solovay's truth-value
   graph, `36` Thm 3.2.3):** Theorem 2.1 is bypassed by putting the **single polarity split at the leaf $k = 0$** and
   making every subsequent operator $\Psi_k \mapsto \Psi_{k+1}$ **strictly positive** (monotone) in $\Psi_k$!
   Encode $A \land B := (A \to (B \to \bot)) \to \bot$, $A \lor B := (A \to \bot) \to B$, and $\exists z\, A :=
   (\forall z(A \to \bot)) \to \bot$—note that **each macro uses each argument once**, so tree size never doubles!
   Represent truth by $0$ and falsehood by $S0$ ($0 = S0 \to \bot$):
   $$\Psi_0(x, v) \;:=\; (v = 0 \to F(x)) \land (v = S0 \to \neg F(x))$$
   ($F$ occurs **twice** in $\Psi_0$, once positively and once negatively). For $k \ge 0$, we want $\Psi_{k+1}(x, 0)
   \equiv \forall y(I_k(y) \to I_k(y + 2^x))$ and $\Psi_{k+1}(x, S0) \equiv \exists y(I_k(y) \land \neg I_k(y + 2^x))$.
   The target is, writing $\Phi(R, x, v)$ for
   $$\big(v = 0 \to \forall y(R(y) \to R(y + 2^x))\big) \;\land\; \big(v = S0 \to \exists y(R(y) \land \neg R(y + 2^x))\big),$$
   a formula with the same meaning in which $\Psi_k$ occurs once. Merging the two calls $\Psi_k(y, u_1)$ and
   $\Psi_k(y + 2^x, u_2)$ under one universal premise,
   $$\forall y_1\, \exists y_2\, \forall u_1\, \forall u_2\; \Big(
     \big[\forall w\,\forall u\, \big(((w = y_1 \land u = u_1) \lor \dots) \to \Psi_k(w, u)\big)\big]
     \to \Delta(u_1, u_2, v) \Big),$$
   does **not** do it: the bracket is the antecedent of the outer implication, so $\Psi_k$ occurs there negatively
   and the recursion is not strictly positive. That form is discarded. The construction used instead (the one in
   `refute_solovay_graph`, `kernel/src/derivations.rs`) relies on $\Psi_k$ being total and functional on $\{0, S0\}$
   ($\forall z (\Psi_k(z, 0) \leftrightarrow \neg \Psi_k(z, S0))$) and puts the single call in the consequent of a
   guard under existentially chosen truth values; its one-occurrence `and` / `ex` macros place $\Psi_k$ under an even
   number of implications, hence **strictly positively**:
     $$\Psi_{k+1}(x, v) \;:=\;
       \forall y\, \exists y'\, \exists u_1 \in \{0, S0\}\, \exists u_2 \in \{0, S0\}\; \Big(
         H(v, u_1, u_2) \;\land\;
         \forall w\,\forall u\, \big(G(x, v, y, y', u_1, u_2, w, u) \to \Psi_k(w, u)\big) \Big),$$
     where:
     - $G(x, v, y, y', u_1, u_2, w, u)$ selects $(w, u) \in \{(y, u_1),\, (y + 2^x, u_2)\}$ when $v = 0$ and
       $(w, u) \in \{(y', u_1),\, (y' + 2^x, u_2)\}$ when $v = S0$ (using $v, y, y'$ only in atomic equations, zero
       occurrences of $\Psi_k$);
     - $H(v, u_1, u_2)$ asserts $(v = 0 \to (u_1 = 0 \to u_2 = 0)) \land (v = S0 \to (u_1 = 0 \land u_2 = S0))$.
   - **Counts:** $\Psi_k$ occurs **once** in $\Psi_{k+1}$! Therefore, in pure $\{\to, \bot, \forall\}$ + $\bot_c$ with
     formulas written out in full as **trees**:
     - $|\Psi_h(x, v)| = c_1 h + c_0 = \Theta(h)$ symbols (and $F$ occurs **at most twice** in $\Psi_h$ for *every* $h$!),
     - Quantifier count $r(\Psi_h) = 6h + O(1) = \Theta(h)$ (**settling Q3c**: $r = O(h)$ suffices to refute $T_1[2_h]$!),
     - Lemma 3.2.5 (`36` p. 558) proves $\forall x (\Psi_k(x, 0) \leftrightarrow \neg \Psi_k(x, S0))$ and
       $\Psi_{k+1}(x, 0) \leftrightarrow \forall y (\Psi_k(y, 0) \to \Psi_k(y + 2^x, 0))$ in $O(1)$ DAG lines of formula
       size $O(k)$ per level, yielding a complete refutation of $T_1[2_h]$ in **$O(h)$ DAG lines and $O(h^2)$
       tree-formula symbols** (**settling Q1b**).

**Consequence for Q1:** Requiring formulas to be written out as unshared trees (`sym_tree`) stops `refute_boolos_chain`
on unary numerals (its unfolded formulas carry the numeral: $21\,004$ symbols at $m = 1024$). Corollary 2.2 excludes
one thing only: a uniform one-occurrence unary operator $I_k \mapsto I_{k+1}$ with the semantics of the Solovay step.
It is not a size lower bound. No $\Omega(2^h)$ bound on unary cut predicates, or on refutations without
$\leftrightarrow$, is proved here; what is measured is that the two-occurrence family $I_h$ has $\Theta(2^h)$ symbols
($688\,121$ at $h = 16$). With 2-argument signed predicates, `sym_tree` refutes $T_1[2_h]$ in polynomially many symbols
in classical logic (machine-checked through $h = 16$: $704\,423$ symbols for Ferrante–Rackoff, $6\,395\,675$ for the
Solovay graph), and in minimal logic by the $\neg\neg$-translation argument above (not built in `kernel/`). Thus
`sym_tree` separates unary stroke numerals $S^m 0$ from $2^n$, **but does not make $T_1[2^{1024}]$ or $T_1[2_{16}]$
feasibly consistent**.

---

## 3. Settling Q1c and Auditing Parikh 1971 §2

Checking Parikh 1971 pp. 499–501 from the JSTOR page scans (`sources/10-parikh-1971.md`) revealed three distinct issues
in Theorem 2.2a before Q1c can even be posed cleanly:

1. **$k = 0$ edge case:** $n \cdot e^*(0, 0) = 0$, falsified by `refute_direct` ($k = 0, r = 0, n = m$). Fix: replace
   $\frac{1}{2}k(k+1)$ at $k = 0$ by $1$.
2. **Off-by-one rank in Definition 2.3 ($k > 0, r_0 = 0$):** Definition 2.3 sets $r(P) = \max \mathrm{nq}(A)$ over axioms
   $A(t) \to \exists x A(x)$ where $F$ occurs in $A$. When $A(x)$ is quantifier-free ($\mathrm{nq}(A) = 0$), $r(P) = 0$,
   yet $(\exists x A(x))^+ = A(\varepsilon_x A(x))$ has a critical $\varepsilon$-term of Hilbert–Bernays rank **1**
   requiring one round of $\varepsilon$-elimination. `refute_boolos_chain` in `artifact/feas.py` is an explicit valid
   tree-form refutation of $T_1[S^{1024} 0]$ with $n = 1, k = 21, r_0 = 0$, where $1 \cdot e^*(0, 231) = 231 < 1024$!
   Fix: define $r(P)$ as the maximum Hilbert–Bernays $\varepsilon$-rank of critical $F$-terms (bounded above by
   $\max (1 + \mathrm{nq}(A))$, i.e. counting the bound variable $x$ of $\exists x A(x)$ / $\forall x A(x)$).
3. **Sylvester recurrence and multi-rank composition on p. 501:** Let $e_1, \dots, e_p$ be the critical $F$-terms of
   maximal $\varepsilon$-rank $r$ in descending grade, with $b_i \ge 1$ critical formulas ($\sum_{i=1}^p b_i = b \le k$).
   Eliminating $e_1$ creates $b_1 + 1$ proof branches, multiplying each remaining $e_i$'s critical formulas to at most
   $b_i^{(1)} = (b_1 + 1)b_i$ (p. 501 line 4). Eliminating $e_2$ therefore splits each branch into $b_2^{(1)} + 1$
   sub-branches, so total branch multiplication $P_i$ satisfies
   $$P_0 = 1, \qquad P_i = P_{i-1} \cdot (P_{i-1} b_i + 1).$$
   At $b_1 = \dots = b_b = 1$, $P_b$ is $2, 6, 42, \mathbf{1806}, 3\,263\,442, \dots$ (Sylvester's sequence minus $1$),
   which already exceeds Parikh's $e(2, \frac{1}{2}b(b+1)) = 2^{10} = 1024$ at **$b = 4$**, growing like $c^{2^b} \le
   2^{2^b}$ (two exponentials in $b$). Moreover, for $R \ge 2$ occupied critical ranks, round 2 starts with
   $k_1 = (k - b) P_p$ critical formulas of rank $\le R - 1$. Defining $W_1(k) = P_k$ and $W_{j+1}(k) = \max_{1 \le b \le k}
   P_b\, W_j((k - b)P_b)$ (**GPT-6.2 Astra**, [`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md) §3) gives a
   **valid sufficient upper bound** $m \le n \cdot W_R(k) \le n \cdot e^*(2R, k + 1)$ of tower height $2R$ (matching
   Buss 1998 Theorem 2.4.2's $2^{||P||}_{2d+2}$ and Nelson 1986 Assertion 18.1's $2\tau$). At *actual* critical rank
   $R = 1$, Astra (§4, prose construction) exhibits a tree refutation spending uncharged propositional width to reach
   $m = 2^{2^{20}} > 2^{H(102)}$ with $n = 1, k \le 102$; whether a single tower indexed by the larger syntactic bound
   $r = 1 + \max \mathrm{nq}(A)$ might still hold remains **open**.

### Answer to Q1c (DAG proofs vs. tree proofs in Parikh's theorem)

Suppose a proof $P$ in $\{\to, \forall, \bot\}$ (or Hilbert calculus with $\forall$-elim / $\exists$-intro axioms and
generalisation) is represented as a **DAG** rather than a tree, and let:
- $n_{\text{dag}}$ be the number of distinct DAG instantiations of `Step0` ($F(t) \to F(St)$),
- $k_{\text{dag}}$ be the number of distinct DAG non-axiom quantifier eliminations on $F$-formulas,
- $r$ be the repaired $\varepsilon$-rank ($\ge 1$ whenever $k_{\text{dag}} \ge 1$).

What changes between $(n_{\text{dag}}, k_{\text{dag}})$ and $(n_{\text{tree}}, k_{\text{tree}})$?
Trace the $\varepsilon$-translation $A \mapsto A^+$ directly on the **DAG** without unfolding closed lemmas:
1. **Sharing of closed subderivations costs zero new critical formulas.** If a DAG node $v$ derives a closed sequent
   $\emptyset \vdash C$ and is reused $M$ times as a premise of `impE` or `allE`, the $\varepsilon$-translation $C^+$
   has **no free variables**. Propositional tautological consequence depends only on the *set* (not multiset) of
   critical formulas, so reusing $v$ $M$ times adds **zero** copies of $v$'s internal critical formulas or `Step0`
   instances! Each distinct `allE(v, t_j)` ($j = 1, \dots, M$) adds only its own single critical formula
   $C^+ \equiv B^+(\varepsilon_x \neg B^+(x)) \to B^+(t_j^+)$, which is already counted in $k_{\text{dag}}$.
   - In `artifact/feas.py`'s `one cut level` ($2^{1000}$), `Step_1` ($\emptyset \vdash \forall u(I_1(u) \to I_1(Su))$)
     is **closed**! Hence in the $\varepsilon$-translation `Step_1`'s internal critical formulas are needed **once**,
     not $1000$ times: the effective critical-formula count in $P^+$ is $k_{\text{dag}} = 1004$, **not** $k_{\text{tree}} = 3002$
     (columns `k_dag` and `k` of the kernel report, `replay/feasnum-kernel.txt`)!
2. **Open DAG sharing breaks $(n_{\text{dag}}, k_{\text{dag}})$ completely at $k_{\text{dag}} = 0, r = 0$ in Parikh's
   $\exists$-system!** Suppose a single open node `s_open` derives $F(x) \to F(Sx)$ ($n_{\text{dag}} = 1$). For each
   closed term $t \in \{0, S0, \dots, S^{m-1} 0\}$, atomic equality and congruence from `s_open` give the open
   implication $x = t \to (F(t) \to F(St))$ with no undischarged assumption containing $x$. Applying the existential
   eigenrule ($\exists$-elimination, which is **uncharged** in Parikh's Definition 2.3) yields
   $$(\exists x\, x = t) \to (F(t) \to F(St)),$$
   and the premise $\exists x\, (x = t)$ is proved from $t = t$ by an **$F$-free** quantifier axiom $A(t) \to \exists x A(x)$
   with $A(x) \equiv (x = t)$ (`has_f == false`, so **$k_{\text{dag}} = 0$ and $r = 0$**!). Chaining $t = 0, \dots, m - 1$
   from $F(0)$ against $\neg F(S^m 0)$ refutes $T_1[S^m 0]$ for **arbitrary $m \ge 2$** with
   $$n_{\text{dag}} = 1, \qquad k_{\text{dag}} = 0, \qquad r = 0,$$
   falsifying *every* bound of the form $\mathrm{val}(\theta) \le n_{\text{dag}} \cdot L(k_{\text{dag}}, r)$ with
   $L(0, 0) = 1$! Why? Because in the $\varepsilon$-translation, the $m$ outgoing edges from the single open node
   `s_open` substitute $m$ distinct old-language $\varepsilon$-terms $\varepsilon_x(x = 0), \dots, \varepsilon_x(x = m-1)$
   for $x$. Sound DAG sharing in Parikh's theorem therefore **requires sharing only closed subderivations** (or charging
   open re-groundings across distinct eigenrule binders). In a pure $\{\to, \forall, \bot\}$ calculus without primitive
   $\exists$, encoding $\exists x(x = t)$ as $\neg\forall x\neg(x = t)$ forces `allI` to wrap $(x = t) \to \neg(F(t) \to
   F(St))$, which *does* contain $F$ and therefore charges $k_{\text{dag}} \ge m$.

---

## 4. Concrete Kernel Decision: Data Structures, Costs, and Failure Modes

Because no single scalar captures all four axes, a counting kernel should **separate syntactic well-formedness from a
multi-dimensional cost vector**, while also supporting the **syntactically normal sub-calculus** (Design 2) as an exact
structural restriction:

### Judgement

$$T \;\vdash_{\vec{\mu}}\; A, \qquad
\vec{\mu} = \big(\text{bytes},\; \text{lines},\; \text{tree},\; l_F,\; (n, k, r),\; \text{sym\_tree},\; \text{sym\_dag},\; \text{term\_max},\; \text{detours},\; \text{collate},\; \text{wdc}\big)$$

Any single-budget theory in the literature is a projection of $\vec{\mu}$:
- **Kreisel / Pudlák $ZF_N$ (`Design 1`):** $\text{bytes} \le N$ (or $\text{sym\_tree} \le N$).
- **Sazonov $\vdash^n_f$ (`Design 2`):** no maximal segment and $\text{term\_max} \le s$. In `kernel/`,
  `Measures::is_normal` is: no elimination whose major premise is, directly or through a chain of $\exists$E / $\lor$E
  minor premises, the conclusion of an introduction (`detours`) or of $\bot_E$ / $\bot_c$ (`absurd_majors`), and
  $\bot_c$ on atoms only. That is a diagnostic on the Rust proof DAG. The normality the Sazonov results rest on is
  checked by `reviews/sazonov/feaslib.py`, and the Lean lower bound is for a cut-free sequent calculus.
- **Esenin-Volpin 1961/1981 (`Design 3`):** $\text{wdc} = \text{true}$ (no dangerous C-cycle in the substitution-arrow
  graph) and $\text{collate} + \text{arrow\_stroke\_max} \le B$.
- **Parikh / Dragalin / Orevkov:** $(n, k, r)$, $\text{tree} = v(\pi)$, and $l_F$ respectively.

### Concrete Data Structures (`kernel/`)

1. **Hash-consed expression arena (`Arena`):**
   - `ExprId(u32)` indexing a contiguous `Vec<ExprNode>`.
   - Each `ExprNode` stores its `Tag` (`Var`, `Fn`, `PredF`, `Eq`, `Le`, `Bot`, `Imp`, `And`, `Or`, `Iff`, `All`, `Ex`),
     symbol/binder `SymId(u16)`, child slice `(u32, u8)` into a flat `Vec<ExprId>` child buffer, and precomputed
     monotone metadata:
     - `tree_size: u64` (saturating `u64::MAX` so deep DAG-shared formulas never wrap around on integer overflow!),
     - `term_max: u32` (max `tree_size` of any term node at or below this node),
     - `quant_count: u32` (total quantifiers $\forall, \exists$),
     - `has_f: bool`,
     - `free_vars: BitSet / SmallVec<[SymId; 4]>`.
   - Interning table: open-addressed `HashMap<NodeKey, ExprId>` (or FxHash bucket table). Structural equality of two
     arbitrary formulas is `a == b` on `ExprId` in **$O(1)$ time**, while `collate` explicitly charges `arena[a].tree_size`
     ticks to record what symbol-by-symbol structural identification (`05` p. 8, `08` p. 96) would spend.
2. **Flat DAG derivation stream & checked table (`ProofDag` / binary stream):**
   - Each `StepNode` in `Vec<StepNode>` has `rule: Rule`, `premises: [StepId; 2]`, `arg_expr: ExprId`, `hyps: HypSet`
     (sorted deduplicated `SmallVec<[ExprId; 4]>`), and `concl: ExprId`.
   - Binary serialization (`Design 1` proof stream): 1-byte opcode + LEB128 varint indices into the expression/step
     tables. `bytes` is the exact byte length of this stream.
3. **Substitution-arrow & C-cycle graph (`ArrowGraph`, `06` pp. 280–291, `21` Def. 4–6):**
   - Vertices: bound-variable occurrences (coalesced by union-find when hypotheses/formulas are identified in `impE`,
     `impI`, `orE`, `exE`).
   - Directed edges: `u --(strict: bool)--> v` added at `allE` / `exI` (`strict = true` when instantiated with a term
     containing a function symbol $S, +, 2^x$ over $v$; `strict = false` for bare variable renaming $v$).
   - Cycle check (`wdc`): Tarjan's strongly connected components in **$O(|V| + |E|)$** time; a dangerous C-cycle exists
     iff some SCC contains at least one `strict = true` edge. When `wdc` holds, longest strict-path DP assigns minimal
     Esenin-Volpin 1981 variable weights $w(\bar{x})$ in $O(|V| + |E|)$ time.

### Algorithmic Costs

- **Verification pass:** $O(N \cdot |\text{hyps}|)$ time and $O(N)$ memory for a stream of $N$ bytes / DAG steps, using
  strictly **iterative** post-order traversals (explicit heap work-stack, zero call-stack recursion).
- **Capture-avoiding substitution `subst(body, x, t)`:** memoized by `(ExprId, SymId, ExprId) -> Result<ExprId, Capture>`;
  returns immediately in $O(1)$ whenever `x` is not in `body.free_vars`.

### Failure Modes and Defences

| Failure mode | How a naive checker breaks | Kernel defence |
|---|---|---|
| **64-bit integer overflow on `tree` or `sym_tree`** | A $70$-line diamond DAG of formulas or inferences wraps `u64` modulo $2^{64}$ and passes a small budget check! | Saturating arithmetic (`saturating_add`) or `u128` in every measure counter, so a count never wraps. A saturated counter equals the type maximum and would pass the test `count <= u64::MAX`; `kernel::fits(count, budget)` therefore refuses a saturated counter at every budget, and `Measures::overflow` marks a record whose counts are only lower bounds (`--teeth` cases 9 and 12). |
| **Call-stack overflow on unary numerals $S^n 0$** | Recursive AST/proof walks segfault at $n \approx 10^4$–$10^5$ (`feas.py` had to call `sys.setrecursionlimit(1000000)`). | Term builders and DAG measure passes are iterative loops over arena indices. |
| **Variable capture under shared DAG nodes** | Renaming bound variables silently changes formula `ExprId`s or captures free variables of $t$ in `allE`. | Explicit free-variable sets on every `ExprNode`; `subst` rejects capture with `Err(Capture)` rather than silently $\alpha$-renaming behind the user's back. |
| **Undecidability of line-bounded search** | Enumerating proofs of $\le L$ lines diverges over infinite term algebras (`36` Thm 4.3.5). | Not solved in general, and it cannot be. `kernel/src/search.rs` searches by lines only in a fragment where the problem is decidable: the six rules $\to$I, $\to$E, $\forall$I, $\forall$E, axiom, hypothesis, over the axioms `Zero0`, `Step0`, `NotTheta`, whose terms are $S^k$ of a name, so that skeleton unification leaves linear equations between successor depths (`depths_possible`). Under a symbol or byte budget the budget itself bounds the terms. |
| **Hidden equality congruence / $\bot_c$ detours** | Built-in rewriting hides $\Omega(\mathrm{val}(\theta))$ evaluation steps in $0$ lines; $\bot_c$ on $\forall / \to$ formulas hides cuts inside "normal" proofs (`11` fn. 11); an introduction carried through a vacuous $\exists$E and then eliminated has no immediate I-then-E pair. | Equality is axiomatic only; `is_normal` follows segments through $\exists$E / $\lor$E, counts $\bot_E$ / $\bot_c$ conclusions used as major premises, and requires $\bot_c$ on atoms (`--teeth` cases 8 and 11). |
