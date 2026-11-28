> **Attribution:** Upper-bound schema optimization on `T_1[S^n 0]` and `T_1[2^(S^n 0)]` (`Q2a`–`Q2b`) and truncated-provability conformance witnesses (`Q8a`–`Q8b`) by **Kimi**, Wave 1 (2026-11-28). Companion scripts: [`kimi_explore.py`](kimi_explore.py), [`kimi_conformance.py`](kimi_conformance.py), [`kimi_checked_results.json`](kimi_checked_results.json).

# Q2a/Q2b and Q8a/Q8b: checked refutations and truncated provability

## Scope and verification

I used the six rules and the measures in `artifact/feas.py` unchanged. The constructors are in `explore.py`; the Q8 constructions are in `conformance.py`. Running

```
python3 check_derivations.py
```

imports `feas.py`, checks `not root.hyps` and `root.concl is feas.BOT` for every refutation, and checks all numerical results below. It also checks that the auxiliary Q8 conclusions are closed and are the claimed formulas. All checks pass. `python3 artifact/feas.py --teeth` passes as well.

There is an important qualification about “minimal.” A line-bounded derivation can contain a formula of arbitrary size, so bounding only DAG lines does not give a finite exhaustive search space. The tables below are **best-found values**, and the stated crossovers are **exact for the optimized normal and cut schemas searched here**. They are not claims of unrestricted global minima. The genuine global lower bounds I can prove are listed separately. In particular, the unrestricted global first crossing for numerals remains unproved, although the explicit 19-line refutation at `n=8` proves that the direct formula is no longer minimal then.

## 1. Numerals: `theta = S^n 0`

### A shorter cut construction

Write

```
L := forall x. (F(x) -> F(SSx)).
```

Prove `L` once from `Step0`, using one assumption `F(x)`, two instantiations and detachments of `Step0`, followed by `->I` and `forall I`. Including the `Step0` axiom node, this lemma costs 8 DAG lines. `Zero0` and `NotTheta` add two nodes, every use of `L` costs two nodes (`forall E`, `->E`), and the final detachment through `NotTheta` costs one.

- For even `n`, use `L` `n/2` times: `n+11` lines.
- For odd `n`, use `L` `(n-1)/2` times and finish with one ordinary successor step: `n+12` lines.

For even `n`, `n+11 < 2n+4` first holds at `n=8`. For odd `n`, `n+12 < 2n+4` first holds at `n=9`. Thus the first strict line-count win found is **exactly `n=8`** in this search: 19 lines instead of 20. The same cut already wins earlier in two other measures: `sym_dag` at `n=6`, and `collate` at `n=4`.

### Best measured values

`D` is the direct derivation and `C` is the reusable-two-successor cut. Each cell gives the best value and its source. For `term`, both constructions attain the same value.

| n | lines | tree | sym_dag | term | collate |
|---:|---:|---:|---:|---:|---:|
| 0 | 3 D | 3 D | 7 D | 1 | 2 D |
| 1 | 6 D | 6 D | 24 D | 2 | 5 D |
| 2 | 8 D | 9 D | 37 D | 3 | 9 D |
| 3 | 10 D | 12 D | 53 D | 4 | 14 D |
| 4 | 12 D | 15 D | 72 D | 5 | **17 C** |
| 5 | 14 D | 18 D | 94 D | 6 | **24 C** |
| 6 | 16 D | 21 D | **109 C** | 7 | **25 C** |
| 7 | 18 D | 24 D | **137 C** | 8 | **34 C** |
| 8 | **19 C** | 27 D | **140 C** | 9 | **35 C** |
| 9 | **21 C** | 30 D | **174 C** | 10 | **46 C** |
| 10 | **21 C** | 33 D | **177 C** | 11 | **47 C** |
| 11 | **23 C** | 36 D | **217 C** | 12 | **60 C** |
| 12 | **23 C** | 39 D | **220 C** | 13 | **61 C** |

The schema-exact first strict non-normal wins are therefore:

| measure | first n | direct -> cut |
|---|---:|---:|
| `lines` | **8** | 20 -> 19 |
| `tree` | none through 12 | direct stays smaller |
| `sym_dag` | **6** | 119 -> 109 |
| `term` | none | both equal `n+1` |
| `collate` | **4** | 20 -> 17 |

For reference, direct has `tree = 3n+3`,

```
sym_dag = (3n^2 + 17n + 28)/2,
collate = (n+1)(n+4)/2                 (n >= 1).
```

For even `n`, the pair-cut has

```
lines   = n+11,
sym_dag = 3n^2/4 + 5n + 52,
collate = n^2/4 + 3n/2 + 7.
```

### Proved lower bounds

- **`n=0` is globally exact:** `[lines, tree, sym_dag, term, collate] = [3,3,7,1,2]`. The other axioms have a model with `F = {positive integers}`, so `Zero0` is necessary; without `NotTheta`, `F = Nat` is a model. Hence `Zero0`, `NotTheta`, and the final `->E` are all necessary, and their conclusions already give seven symbols and one collated formula of size two.
- **Largest term is globally exact:** `L_term(S^n 0) = n+1`. `NotTheta` is indispensable by the same model argument, and its conclusion contains `S^n 0`. Direct attains `n+1`.
- **Among `r=0` refutations**, Parikh's repaired bound forces at least `n` tree occurrences of `Step0`. The direct derivation is the minimal realization in this fragment: `2n+4` DAG lines and `3n+3` tree nodes for `n>=1`.
- No unrestricted global lower bound matching the best-found DAG/symbol/collate entries is claimed for `1<=n<=12`.

## 2. One exponential: `theta = 2^(S^n 0)`

### Optimizing the cut structure

Let

```
I(t) := forall y. (F(y) -> F(y + 2^t)).
```

The generic `refute_cuts(T,1,n)` constructs material that a one-level refutation does not need. The optimized variants are:

1. Prove `Zero1 : I(0)` once.
2. For `n>=2`, prove only the generalized `Step1 : forall u. I(u)->I(Su)`, share its hypotheses with the other lemmas, and apply it `n` times. Do not construct `Cong1`; it has no use at height one.
3. For the line-optimized derivation, skip generalized `Down0`. Directly instantiate the closed theorem `I(n)` at zero, detach with `Zero0`, and rewrite with `ZeroAdd`. For `n=1`, construct `I(1)` directly from the closed `I(0)` instead of generalizing and immediately instantiating `Step1`.
4. For `n=5,6`, generalized `Down0` is retained in the symbol/collate winners: it costs more lines, but avoids repeating a large instantiated cut formula.

The resulting line counts are

```
24                         n=0,
37                         n=1,
40 + 2n                    n>=2,
```

against `13*2^n+7` normal lines for `n>=1`, and `2n+46` for the original one-cut schema at `n>=1`. At `n=6`, this is 52 lines instead of 58 generic-cut lines or 839 unfolded lines.

### Normal schema

| n | lines | tree | sym_dag | term | collate |
|---:|---:|---:|---:|---:|---:|
| 0 | 19 | 20 | 151 | 4 | 27 |
| 1 | 33 | 38 | 378 | 7 | 76 |
| 2 | 59 | 74 | 929 | 11 | 207 |
| 3 | 111 | 146 | 2347 | 16 | 551 |
| 4 | 215 | 290 | 5931 | 22 | 1433 |
| 5 | 423 | 578 | 14819 | 29 | 3643 |
| 6 | 839 | 1154 | 36475 | 37 | 9069 |

### Best measured values over normal and optimized cuts

`N` denotes the normal/unfolded proof and `C` a non-normal cut proof.

| n | lines | tree | sym_dag | term | collate |
|---:|---:|---:|---:|---:|---:|
| 0 | 19 N | 20 N | 151 N | 4 | 27 N |
| 1 | 33 N | 38 N | **365 C** | 7 (tie) | **61 C** |
| 2 | **44 C** | **67 C** | **492 C** | **7 C** | **84 C** |
| 3 | **46 C** | **88 C** | **542 C** | **7 C** | **99 C** |
| 4 | **48 C** | **109 C** | **595 C** | **8 C** | **115 C** |
| 5 | **50 C** | **130 C** | **644 C** | **9 C** | **131 C** |
| 6 | **52 C** | **151 C** | **693 C** | **10 C** | **147 C** |

The schema-exact first strict non-normal crossovers are:

| measure | first n | normal -> cut |
|---|---:|---:|
| `lines` | **2** | 59 -> 44 |
| `tree` | **2** | 74 -> 67 |
| `sym_dag` | **1** | 378 -> 365 |
| `term` | **2** | 11 -> 7 (ties at `n=0,1`) |
| `collate` | **1** | 76 -> 61 |

All normal rows have `detours=0` and `r=0`. The optimized cut at `n=0,1` has `r=1`; for `n>=2` it has `r=3`. Thus these are genuine non-normal wins, not a miscount of a normal proof.

For the line-optimized cut at `n>=2`, the measured formulas are

```
lines = 40+2n,
tree  = 21n+25.
```

The best `sym_dag` and `collate` entries at `n=5,6` come from the generalized-`Down0` variant, as noted above; this is why one derivation cannot be used for every column.

## 3. Q8a: three concrete failures

For Q8, a theory must be specified; otherwise “least budget” is not well-defined. The finite theories below use only the existing six-rule kernel, with closed axioms. `sym_dag` is the symbol budget. Each negative example is also wrapped as a refutation using a fresh `NotTarget : target -> bot` axiom, so its final root is closed and ends in `BOT`.

### (i) Failure of transitivity

Use three closed constants `t=0`, `s=c`, `u=d`, and the axioms

```
E_ts : 0=c,
E_su : c=d,
Trans : forall a b c. a=b -> b=c -> a=c.
```

At **one DAG line**, `0=c` and `c=d` are provable but `0=d` is not. The same failure occurs at **3 symbols**, the size of each input equality. These budgets are minimal: with no lines there are no proofs; below three symbols neither input equality is available. At the threshold a one-line closed atomic theorem must be an axiom, and `0=d` is not one. `Trans` itself costs 14 symbols and cannot fit.

The explicit equality proof is

```
mp(inst(Trans,0,c,d), E_ts, E_su),
```

with **8 lines and 66 symbols**, including the two equality axioms. Its `BOT` wrapper is closed and kernel-checked.

### (ii) Failure of detachment

For any `s>=3`, put

```
A   := F(0),                    |A| = 2,
B_s := F(S^(s-2) 0),            |B_s| = s,
```

and use the axioms `A` and `A -> B_s`. At **one DAG line**, both premises are provable but `B_s` is not. In symbols, both fit at **`N=s+3`**, since `|A->B_s|=s+3`, but `B_s` does not. The smallest detachment proof is

```
mp(AB, A),
```

using **3 lines and `2s+5` symbols**. For the smallest concrete example, `s=3`, the failed symbol budget is 6 and the detached proof costs 11.

The combined theorem is built from assumptions `hA:A` and `hAB:A->B` by

```
impI(impI(mp(hAB,hA), A->B), A).
```

It proves

```
A -> ((A -> B_s) -> B_s)
```

in **`N0=5` DAG lines** and **`6s+16` symbols**. For `s=3`, `N0=34` symbols. The assumptions are discharged, and the checker accepts the closed result.

### (iii) Failure of extensionality on finite HF encodings

Extend the term signature with uninterpreted function symbols `empty`, `union`, and `mem`, and encode

```
x in s   by   mem(x,s)=0.
```

Take the finite HF terms

```
s := empty,
u := union(empty,empty).
```

Both denote `emptyset`, so they have exactly the same members. Let

```
E1 := forall x. mem(x,empty)=0 -> mem(x,u)=0,
E2 := forall x. mem(x,u)=0 -> mem(x,empty)=0,
```

and add the universal extensionality axiom

```
Ext := forall s u.
  (forall x. mem(x,s)=0 -> mem(x,u)=0) ->
  (forall x. mem(x,u)=0 -> mem(x,s)=0) ->
  s=u.
```

`E1` and `E2` are each one-line, 14-symbol axioms. Consequently extensionality fails at **one DAG line** and at **14 symbols**: both extension premises are available, while `empty=u` is not. These are the least budgets at which both premises are available. Without `Ext` (31 symbols), the six rules cannot derive the atomic equality from `E1`, `E2`, and `NotTarget`.

The explicit equality proof is

```
mp(inst(Ext,empty,u), E1, E2),
```

with **7 lines and 149 symbols**. Its final `BOT` wrapper is also closed and checked.

## 4. Q8b: exact detachment-closure function

A theory-independent `f(s)` for every theory expressible in this calculus does **not** exist. For any proposed line budget `N`, two independent chains of length about `N` can prove `A` and `A->B`, while their detachment needs about `2N` lines; fresh atoms prevent a shorter route. Symbol budgets admit the same construction. Thus an eventual-closure assertion must name a theory (and, for symbol search, its finite formula stock).

For the explicit conformance family used above, the function is exact. Let `K_s` contain `A`, the implications `A->B_j` for `3<=j<=s`, and the optional `NotTarget` wrappers, with no other axioms. Atomic conclusions cannot be produced by an introduction rule, and there are no universal axioms to eliminate. Hence the only nontrivial detached conclusions are the `B_j`, with the exact minima given above.

For conclusions of size at most `s`, detachment is closed exactly at these budgets:

```
f_lines(s)   = 0          if s < 3,
               3          if s >= 3,

f_symbols(s) = 0          if s < 3,
               2s+5       if s >= 3.
```

Indeed, at lines 1 or 2 the premises of `B_3` fit but its three-line proof does not; at three lines every `B_j` is available. In symbols, `B_s` has a proof at `2s+5`. At `2s+4`, its premises still fit because `s+3 <= 2s+4`, while its minimum proof does not; smaller `B_j` only have smaller thresholds. The `0` entries denote vacuous closure because this family has no nontrivial detachment conclusion of size below three.

So the requested exact function for the stated finite conformance suite is **`f(s)=2s+5` in symbols (and constant 3 in DAG lines), for `s>=3`**. No universal theory-independent extension of that formula is valid.

## Files

- `explore.py`: numeral and one-exponential constructors.
- `conformance.py`: equality, detachment, and HF-extensionality witnesses.
- `check_derivations.py`: direct `feas.py` checks and exact measure assertions.
- `checked_results.json`: machine-readable checked measurements.
