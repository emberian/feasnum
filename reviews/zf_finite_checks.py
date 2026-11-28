"""Direct finite calculations for the accompanying report. Python 3, standard library."""
from itertools import combinations, permutations, product


def product_1961(left, right):
    # (source variable, number of p's, target variable) in the 1961 orientation.
    x, a, y = left
    z, b, t = right
    return (x, a + b, t) if y == z else right


def extend(previous, arrow):
    # On a chain, F* is the entire preceding result.
    middle = {arrow} | {product_1961(a, arrow) for a in previous}
    return previous | middle | {product_1961(g, b) for g in middle for b in previous}


def arrow_checks():
    alphabet = [(x, k, 1 - x) for x in range(2) for k in range(2)]
    states = {frozenset()}
    results = []
    for length in range(1, 6):
        states = {frozenset(extend(state, edge)) for state in states for edge in alphabet}
        maximum = max(k for state in states for _, k, _ in state)
        chain = [(0, 1, 1)] + [(1, 1, 0)] * (length - 1)
        built = set()
        for edge in chain:
            built = extend(built, edge)
        assert maximum == 2**length - 1 == max(k for _, k, _ in built)
        results.append(maximum)
    print("1961 unary strokes (lengths 1..5):", results)


def weights(edges):
    # (input, output, cost) means cap[output] >= cap[input] + cost.
    nodes = {v for a, b, _ in edges for v in (a, b)}
    cap = dict.fromkeys(nodes, 0)
    for _ in nodes:
        updated = cap.copy()
        for a, b, cost in edges:
            updated[b] = max(updated[b], cap[a] + cost)
        if updated == cap:
            return cap
        cap = updated
    return None  # a positive-weight cycle


def subsets(elements):
    items = tuple(sorted(elements))
    for k in range(len(items) + 1):
        for group in combinations(items, k):
            yield frozenset(group)


def range_checks():
    e4 = [('x', 'y', 1), ('y', 'w', 0), ('w', 'v', 1)]
    e5 = [('y', 'w', 0), ('w', 'x', 0), ('x', 'y', 1)]
    d1 = [('b', 'u', 1), ('u', 'b', 0)]
    levels = weights(e4)
    assert levels == dict(x=0, y=1, w=1, v=2)
    assert weights(e5[:2]) is not None and weights(e5[2:]) is not None
    assert weights(e5) is None and weights(d1) is None
    assert weights([('a', 'b', 0), ('b', 'a', 0)]) == {'a': 0, 'b': 0}
    rg = {name: range(2 + w) for name, w in levels.items()}
    two_steps = all(any(y == x + 1 and any(v == y + 1 for v in rg['v'])
                        for y in rg['y']) for x in rg['x'])
    assert two_steps
    # Strong Bernays instance for EVERY unary predicate on the chosen carrier.
    for pred in subsets(rg['y']):
        assert all((not all(x in pred for x in rg['y'])) or z + 1 in pred
                   for z in rg['x'])
    small, large = range(2), range(3)
    B = lambda x: any(y == x + 1 for y in large)
    small_all, large_all = all(map(B, small)), all(map(B, large))
    assert small_all and not large_all
    # Compose two ordinary universal deductions. First instantiate at s(y),
    # then rename the bound variable back to the original slot x.
    successor_step = [('y', 'x', 1)]
    rename_step = [('x', 'y', 0)]
    assert weights(successor_step) is not None and weights(rename_step) is not None
    assert weights(successor_step + rename_step) is None
    for pred in subsets(range(4)):
        # Each implication is checked in a range assignment that meets its edges.
        first = (not all(n in pred for n in large)
                 or all(n + 1 in pred for n in small))
        second = (not all(n + 1 in pred for n in large)
                  or all(n + 1 in pred for n in small))
        assert first and second
    # Requiring the original x slot in the composed conclusion loses truth.
    pred = set(large)
    assert all(n in pred for n in large) and not all(n + 1 in pred for n in large)
    print("Isles E4 weights:", sorted(levels.items()), "two-successor conclusion:", two_steps)
    print("Isles E5 / D1 positive cycles:", weights(e5) is None, weights(d1) is None)
    print("Res / Ext at caps 1,2:", not large_all or small_all, not small_all or large_all)
    print("Successor instantiation plus return renaming: both locally valid, joint weights absent")


class Cut:
    """K are negative integers; a D object is interned by its nonempty kernel set."""
    def __init__(self, m, j, rho):
        assert 0 <= j <= m and rho >= 0
        self.numbers = set(range(-j, 0))
        self.members = {n: frozenset() for n in self.numbers}
        # Kernel tags 0..m are seeds; tags m+1+d are brackets [d].
        objects = {}
        last = set()
        for degree in range(rho + 1):
            previous = last.copy()
            tags = set(range(m + 1)) | {m + 1 + d for d in previous}
            for kernels in subsets(tags):
                if not kernels or kernels in objects:
                    continue
                d = len(objects)
                objects[kernels] = d
                self.members[d] = frozenset(
                    [-i for i in kernels if 1 <= i <= j] +
                    [i - m - 1 for i in kernels if i > m])
                last.add(d)
        self.objects = last
        self.host = self.numbers | previous
        self.universe = self.numbers | last
        self.named = set(self.members.values())
        self.signatures = {u: (self.members[u],
                               frozenset(v for v in self.universe if u in self.members[v]))
                           for u in self.universe}
        assert self.named == set(subsets(self.host))
        # m+1 seeds, including a_0. No empty kernel word is admitted.

    def axioms(self):
        group = self.universe
        mem = self.members
        pair = all(frozenset((x, y)) in self.named for x in group for y in group)
        union = all(frozenset().union(*(mem[v] for v in mem[x])) in self.named for x in group)
        powers = {x: frozenset(u for u in group if mem[u] <= mem[x]) for x in group}
        power = all(s in self.named for s in powers.values())
        separation = all(s in self.named for x in group for s in subsets(mem[x]))
        # If the domain has a member, every singleton is a possible constant image.
        # Otherwise only the empty image occurs. This decides the entire schema.
        replacement = all(not mem[x] or all(frozenset((p,)) in self.named for p in group)
                          for x in group)
        # On a finite s, each injection s -> s is a permutation. Enumerate
        # these self-maps and ask whether any of their images is proper.
        def dedekind_infinite(s):
            return any(len(set(values)) == len(s) and set(values) < s
                       for values in permutations(s))
        infinity = any(dedekind_infinite(s) for s in self.named)
        assert all((s in self.named) == (s <= self.host) for s in powers.values())
        top = next(iter(self.objects - self.host))
        assert frozenset((top,)) not in self.named and powers[top] not in self.named
        assert all((s in self.named) == (x in self.host and bool(self.host - self.numbers))
                   for x, s in powers.items())
        # Independent image enumeration including multivalued relations whose
        # outputs for a fixed input are equivalent in BOTH incidence directions.
        if len(group) <= 15:
            max_domain = max(map(len, self.named))
            all_images = (s for s in subsets(group)
                          if len({self.signatures[v] for v in s}) <= max_domain)
            assert replacement == all(s in self.named for s in all_images)
        return pair, union, power, separation, replacement, infinity


def model_checks():
    print("(m,j,rho)  |K+D|  pair union power sep repl inf")
    for m, rho in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)]:
        for j in range(m + 1):
            cut = Cut(m, j, rho)
            vals = cut.axioms()
            assert vals == (False, True, False, True, rho == 0 and j == 0, False)
            print((m, j, rho), len(cut.universe), *map(int, vals))
    base, higher = Cut(1, 1, 0), Cut(1, 1, 1)
    # A fixed range of output candidates z and one spare degree for the
    # collecting witness y. Even every possible subimage is representable.
    candidates = base.universe
    assert candidates == higher.host
    assert all(s in higher.named for s in subsets(candidates))
    assert any(frozenset((p,)) not in base.named for p in candidates)
    print("Replacement with output candidates at degree 0 and collector at 1:",
          len(list(subsets(candidates))), "possible image sets represented")


def list_proof(n):
    # Actual constructor certificate; a leaf introduces a singleton, a node
    # applies closure under union. Check disjoint provenance and the result.
    lines = []
    def build(lo, hi):
        if hi == lo + 1:
            lines.append(('singleton', lo))
        else:
            mid = (lo + hi) // 2
            left = build(lo, mid)
            right = build(mid, hi)
            lines.append(('union', left, right))
        return len(lines) - 1
    build(0, n)
    values, depths = [], []
    for i, (rule, *args) in enumerate(lines):
        if rule == 'singleton':
            values.append({args[0]})
            depths.append(0)
        else:
            a, b = args
            assert a < i and b < i and values[a].isdisjoint(values[b])
            values.append(values[a] | values[b])
            depths.append(1 + max(depths[a], depths[b]))
    assert values[-1] == set(range(n))
    return len(lines), depths[-1]


def conditional_proof(n):
    # Expand the p. 202 formula and build the four lines added to a fixed
    # proof of universal finiteness. Constants c and a_i are parameters.
    alternatives = ('=', 'z', 'a1')
    for i in range(2, n + 1):
        alternatives = ('or', alternatives, ('=', 'z', f'a{i}'))
    definition = ('all', 'z', ('iff', ('in', 'z', 'c'), alternatives))
    general = ('all', 'x', ('Fin', 'x'))
    instance = ('Fin', 'c')
    target = ('imp', definition, instance)
    proof = [general, ('imp', general, instance), instance,
             ('imp', instance, target), target]
    for ax, premise, result in [(1, 0, 2), (3, 2, 4)]:
        assert proof[ax] == ('imp', proof[premise], proof[result])
    assert proof[1][2] == (general[2][0], 'c')
    assert proof[3] == ('imp', instance, ('imp', definition, instance))
    def leaves(formula):
        if formula[0] == '=':
            return [formula[2]]
        return leaves(formula[1]) + leaves(formula[2])
    entries = leaves(alternatives)
    assert entries == [f'a{i}' for i in range(1, n + 1)]
    return len(proof) - 1, len(set(entries))


def shared_list_proof(n):
    # A line describes a proved balanced block up to simultaneous renaming of
    # arbitrary element parameters. Joining fresh instances costs one macro.
    steps = [1]
    for bit in bin(n)[3:]:
        old = steps[-1]
        steps.append(2 * old)
        if bit == '1':
            steps.append(steps[-1] + 1)
    assert steps[-1] == n
    for i, size in enumerate(steps[1:], 1):
        assert any(a + b == size for a in steps[:i] for b in steps[:i])
    return len(steps)


if __name__ == '__main__':
    arrow_checks()
    range_checks()
    model_checks()
    for n in (1, 2, 3, 4, 5, 8, 16, 31):
        lines, height = list_proof(n)
        assert lines == 2*n - 1 and height == (n-1).bit_length()
        overhead, parameters = conditional_proof(n)
        assert overhead == 4 and parameters == n
        print("list length, tree lines, union height, shared lines:",
              n, lines, height, shared_list_proof(n))
    print("Universal finiteness -> p. 202 conditional: 4 extra Hilbert lines at all 8 lengths")

