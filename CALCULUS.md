# CALCULUS: Many-Series Partial Terms, Arrows, and Collation

Specification of a positive ultra-intuitionist kernel faithful to Esenin-Volpin 1961 (pp. 202–212, read from scans) and
1981 (pp. 274–283, read from scans), combined with Beeson's Logic of Partial Terms (`LPT`) and Mycielski/Esenin-Volpin
graded finite-range semantics (`sources/50-hanikova-2026-eberl-mycielski.md`).

---

## 1. What `T_1[θ]` assumed that Esenin-Volpin explicitly rejected

On p. 202 of his 1961 Warsaw paper, Esenin-Volpin rejects four premises of traditional arithmetic:
- **(a) Categoricity** of a single natural number series $0, 0', 0'', \dots$;
- **(b) Everywhere-defined $+, \cdot, a^b$** on a concrete natural series (analysing Landau on p. 204: superposing
  $\lambda n(n+b)$ into a total binary $a + b$ on a short series is a *petitio principii*; $+, \cdot, a^b$ are **partial**);
- **(c) Mathematical induction** from $n$ to $n + 1$;
- **(d) Uncosted external detachment** ($\vdash A$ and $\vdash A \supset B \implies \vdash B$ without joining and
  identifying their occurrences, pp. 204–205, 212).

Parikh's $T_1[\theta]$ (`artifact/THEORY.md`) grants (a), (b), and (d) for free—putting $2^x$ in the one-sorted signature
as a total function symbol with unit-cost $\Pi_1$ equations `SuccExp0`, `ExpStep`, `ZeroAdd`, `ExpCong` and $O(1)$
hash-consed formula identity. The calculus `MSPT` below removes all four assumptions at the syntactic and semantic root.

---

## 2. Syntax and Judgements of `MSPT` (Many-Series Partial-Term & Arrow Calculus)

### 2.1 Sorts (Concrete Natural Series) and Partial Operations
- **Sorts:** A finite poset $(\mathcal{S}, \preceq)$ of series, minimally $K \prec N$ ($K$ feasible, $N$ traditional/longer;
  extendable to $K \prec N_0 \prec N_1 \prec \dots \prec N_k$).
- **Termoids (`Termoid`):** Each expression carries a unique syntactic sort $\sigma(t) \in \mathcal{S}$:
  - Variables $\bar{x}^S$ of sort $S$; constants $0_S : S$; unary successor $S_S(t) : S$ for $\sigma(t) = S$;
  - Intra-series operations $+_S(t_1, t_2), \cdot_S(t_1, t_2) : S$ (**partial** on $K$, total on $N$ under `Trad`);
  - Cross-series / fast-growing operations $\mathrm{exp}_{K \to N}(t) : N$ for $\sigma(t) = K$ and $\mathrm{exp}_N(t) : N$
    for $\sigma(t) = N$ (**never** $\mathrm{exp}_K : K \to K$!);
  - Coercion $\iota_{S_1, S_2}(t) : S_2$ for $S_1 \prec S_2$ (**partial step-by-step process** unless explicitly
    postulated total; see §3).
- **Atomic formulas:**
  - Definedness / termhood **`E_S(t)`** ("the termoid $t$ of sort $S$ designates an arrived event of $S$", `1961` p. 207);
  - Strict equality $t_1 =_S t_2$ (implies $E_S(t_1) \land E_S(t_2)$) and Kleene equivalence $t_1 \simeq_S t_2 :=
    (E_S(t_1) \lor E_S(t_2)) \to t_1 =_S t_2$;
  - Feasibility-in-$N$ (when comparing against $T_1[\theta]$): for $y : N$, $F_K(y) := \exists x : K\, (\iota_{K,N}(x) =_N y)$,
    with "K explicitly shorter than $\theta : N$" written $\neg \exists x : K\, (\iota_{K,N}(x) =_N \theta)$.

### 2.2 Arrow-Decorated Sequents and Beeson `LPT` Quantifier Rules
A judgement has the form
$$\mathcal{A} \;;\; \Gamma \;\vdash\; \varphi$$
where $\Gamma$ is a finite set/list of open assumption formulas and $\mathcal{A}$ is a **multiset of substitution arrows**
$\bar{x}^S \to t$ (`1981` pp. 276, 278, 280; no contraction on $\mathcal{A}$):

1. **Strictness of atoms:** $t_1 =_S t_2 \vdash E_S(t_1)$ and $t_1 =_S t_2 \vdash E_S(t_2)$; $S_S(t)$ strict:
   $E_S(S_S(t)) \vdash E_S(t)$; $+_S$ strict: $E_S(t_1 +_S t_2) \vdash E_S(t_1) \land E_S(t_2)$.
2. **Guarded Universal Elimination (`LPT-AllE` + Arrow, `1981` p. 276):**
   $$\frac{\mathcal{A}_1 ; \Gamma_1 \vdash \forall \bar{x}^S\, A(\bar{x}) \qquad \mathcal{A}_2 ; \Gamma_2 \vdash E_S(t)}{\{\bar{x}^S \to t\} \uplus \mathcal{A}_1 \uplus \mathcal{A}_2 \;;\; \Gamma_1 \cup \Gamma_2 \;\vdash\; A(t)}$$
   **Crucial gate:** You *cannot* instantiate $\forall \bar{x}^S A(\bar{x})$ at a termoid $t$ without a derivation of
   $E_S(t)$, AND doing so records the arrow $\bar{x}^S \to t$!
3. **Guarded Existential Introduction (`LPT-ExI` + Arrow):**
   $$\frac{\mathcal{A}_1 ; \Gamma_1 \vdash A(t) \qquad \mathcal{A}_2 ; \Gamma_2 \vdash E_S(t)}{\{\bar{x}^S \to t\} \uplus \mathcal{A}_1 \uplus \mathcal{A}_2 \;;\; \Gamma_1 \cup \Gamma_2 \;\vdash\; \exists \bar{x}^S\, A(\bar{x})}$$
4. **Modus Ponens (`MP`, `1981` p. 278):** concatenates arrow multisets $\mathcal{A}_1 \uplus \mathcal{A}_2$ and enforces
   **compositional closure (`1981` p. 280)**: whenever $\bar{x} \to t(\bar{y})$ and $\bar{y} \to s$ share an identified
   variable slot $\bar{y}$, $\bar{x} \to t(s)$ is adjoined to $\mathcal{A}$.
5. **Root Discharge (`MP->`, `1981` p. 278 & `wdc` p. 282):** Arrows are discharged *only at the root* once two checks pass:
   - **Degree bound:** every function symbol $\phi$ occurring in an arrow on a finite/feasible sort $K$ has semantic
     step growth $\le 1$ ($f(\phi(u)) \le f(u) + 1$, `1981` p. 287);
   - **No dangerous C-cycle (`wdc`, `1981` p. 282) & closed-term floor (`1981` pp. 287–288):** the variable-slot
     dependency graph has no cycle containing a positive-growth function edge, yielding finite weights
     $w(\bar{x}^K) \in \mathbb{N}$ such that every arrow $\bar{x}^K \to t$ maps the entire input range into the
     destination range: $w(\bar{x}^K) \ge w(\bar{y}^K) + d_{\bar{y}}(t)$ for every variable $\bar{y}^K$ in $t$, **and**
     $m_K + w(\bar{x}^K) \ge \mathrm{val}(t)$ on closed/constant arrows (`groundEscape` in
     [`lean/Feasnum/RangeAudit.lean`](lean/Feasnum/RangeAudit.lean) and [`MSPT.md`](MSPT.md)). (Note: `1961` writes
     arrows `t → x̄`, whereas `1981` writes `x̄ → t`; Carnap's rule `(Ca)` on `1981` p. 277 presents a uniform method $M$,
     represented in finite cuts by exhaustive case coverage over the final solved range.)

### 2.3 Two Successor Regimes on $K$ (Testing the Three-Way Prediction)
In `MSPT` we distinguish and test both candidate axioms for $K$:
- **`MSPT-Strict` (Fixed-horizon partial $S_K$):** $\vdash E_K(0_K)$, $+_K$ partial, $\mathrm{exp} : K \to N$, and
  successor on $K$ is **not** globally total ($\forall x^K \exists y^K (y = S_K x)$ holds only in its arrow-graded form).
- **`MSPT-Graded` (Esenin-Volpin 1981 semi-closedness / Mycielski locally finite `FIN`):** Every bound variable $\bar{x}^K$
  ranges over $K_{w(\bar{x})} = \{0, \dots, m_K + w(\bar{x})\}$. Then **graded successor totality**
  $\vdash \forall \bar{x}^K\, \exists \bar{y}^K\, (\bar{y} =_K S_K(\bar{x}))$ (with strict arrow $\bar{y} \to S_K(\bar{x})$,
  so $w(\bar{y}) \ge w(\bar{x}) + 1$) **holds in every finite model** $K_W = \{0, \dots, m_K + W\}$ (`W` the max weight
  of the proof, choosing $m_K + W < \mathrm{val}(\theta)$)!

---

## 3. Finite-Stage Semantics (`7b`)

A **finite-stage `MSPT` structure** $\mathcal{M} = \big((K_r)_{0 \le r \le R},\; (N_v)_{0 \le v \le V},\; \theta^*\big)$ consists of:
- Nested finite initial segments $K_0 \subseteq K_1 \subseteq \dots \subseteq K_R = \{0, 1, \dots, M_K\}$ and
  $N_0 \subseteq \dots \subseteq N_V = \{0, 1, \dots, M_N\}$ with $M_K < \theta^* \le M_N$;
- Partial operations $S_K(a) = a + 1$ if $a < M_K$ (undefined at $M_K$), $a +_K b = a + b$ if $a + b \le M_K$ (undefined
  otherwise), $\iota_{K,N}(a) = a$, and $\mathrm{exp}_{K \to N}(a) = 2^a$ if $2^a \le M_N$;
- Given a `wdc` weight assignment $w$ with $m_K + \max w \le M_K$, a variable $\bar{x}^K$ ranges over $K_{m_K + w(\bar{x})}$,
  and $E_K(t)$ holds under valuation $\rho$ iff $\llbracket t \rrbracket_\rho$ is defined and lies in $K_{M_K}$.

**Soundness & Ground-Completeness (`lean/Feasnum/MsptSemantics.lean`):** Every `wdc`-admissible `MSPT-Graded` derivation is
sound in all finite-stage structures whose horizon covers $m_K + \max w$ (`mspt_graded_sound`); closed quantifier-free
instantiated sequents enjoy constructive truth-table completeness over finite stage diagrams (`lpt_completeness`, while
general first-order finite completeness fails by pigeonhole on injective total unary functions); and `¬∃x : K (ι(x) = θ)`
together with graded successor closure on $K$ is **consistent** (`t1_analogue_consistent`, satisfied by
$M_K = 64 < 2^{1024} = \theta^* = M_N$). In the occurrence calculus below (which makes explicit the `id(o_A, o_{A'})`
premise also studied in Geiser's reconstruction), [`APPARENT.md`](APPARENT.md) tests whether syntactic collation alone
blocks `T_1[2^1024]`.

---

## 4. Occurrence-Based Collation Calculus (`7c`: Real vs. Apparent Contradictions)

To test Esenin-Volpin's claim about **apparent contradictions** (`1961` pp. 205, 212–215; `1981` p. 277; `1995` p. 31)
without hash-consing in the trusted path:
- Every token written in a derivation creates a fresh **occurrence node** `OccId(u32)` stamped with its **arrival tick**
  $\tau(o) \in \mathbb{N}$ (monotone along the construction of the proof).
- `id(o_1, o_2)` is a **derived judgement**, never pointer equality:
  1. **Timeliness (`1981` p. 277):** `id(o_1, o_2)` may be formed at tick $T$ only if $\tau(o_1) < T$ and $\tau(o_2) < T$
     (both occurrences have already arrived!).
  2. **Parts-first (`1961` p. 212):** If $o_1 = c(u_1, \dots, u_k)$ and $o_2 = c(v_1, \dots, v_k)$ are composite
     formuloids/termoids with the same head constructor $c$, `id(o_1, o_2)` requires prior derivations of
     `id(u_1, v_1), ..., id(u_k, v_k)` and advances the clock by $+1$ tick.
  3. **Explicit symmetry & transitivity (`1961` p. 212–213):** `sym(id(o_1, o_2))` and `trans(id(o_1, o_2), id(o_2, o_3))`
     each cost $+1$ tick; neither holds implicitly.
- `MP` on $\Gamma \vdash o_A$ and $\Delta \vdash o_{A'} \supset o_B$ requires an explicit `id(o_A, o_{A'})` premise; a
  contradiction $o_A \land \neg o_{A'}$ is **real within budget $B$** iff total construction + arrow-product (`1961`
  p. 211 $F_p, G_p, H_p$) + `id` ticks $\le B$, and **apparent at budget $B$** otherwise.
