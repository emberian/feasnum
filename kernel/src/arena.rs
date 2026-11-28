//! Hash-consed expression arena for terms and first-order formulas.
//!
//! All traversals (`subst`, `dag_symbol_count`, `fmt_expr`) use explicit heap
//! work-stacks rather than call-stack recursion so unary numerals like `S^100000 0`
//! cannot overflow the call stack, and all tree-size counters use saturating
//! arithmetic so deep DAG-shared formulas cannot wrap modulo 2^64.

use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SymId(pub u16);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ExprId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tag {
    Var(SymId),
    Fn(SymId),
    Bot,
    PredF,
    Eq,
    Le,
    Imp,
    And,
    Or,
    Iff,
    All(SymId),
    Ex(SymId),
}

#[derive(Clone, Debug)]
pub struct ExprNode {
    pub tag: Tag,
    pub args: Vec<ExprId>,
    pub is_term: bool,
    pub tree_size: u64,
    pub term_max: u64,
    pub nq: u32,
    pub has_f: bool,
    pub fv: Vec<SymId>,
}

pub struct Arena {
    syms: Vec<String>,
    sym_map: HashMap<String, SymId>,
    nodes: Vec<ExprNode>,
    intern: HashMap<(Tag, Vec<ExprId>), ExprId>,
    subst_cache: HashMap<(ExprId, SymId, ExprId), ExprId>,
    pub s_zero: SymId,
    pub s_succ: SymId,
    pub s_add: SymId,
    pub s_mul: SymId,
    pub s_exp: SymId,
    pub s_log2: SymId,
    pub e_bot: ExprId,
    pub e_zero: ExprId,
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

impl Arena {
    pub fn new() -> Self {
        let mut a = Arena {
            syms: Vec::new(),
            sym_map: HashMap::new(),
            nodes: Vec::new(),
            intern: HashMap::new(),
            subst_cache: HashMap::new(),
            s_zero: SymId(0),
            s_succ: SymId(0),
            s_add: SymId(0),
            s_mul: SymId(0),
            s_exp: SymId(0),
            s_log2: SymId(0),
            e_bot: ExprId(0),
            e_zero: ExprId(0),
        };
        a.s_zero = a.sym("0");
        a.s_succ = a.sym("S");
        a.s_add = a.sym("+");
        a.s_mul = a.sym("*");
        a.s_exp = a.sym("exp");
        a.s_log2 = a.sym("log2");
        a.e_bot = a.mk(Tag::Bot, Vec::new());
        a.e_zero = a.mk(Tag::Fn(a.s_zero), Vec::new());
        a
    }

    pub fn sym(&mut self, name: &str) -> SymId {
        if let Some(&id) = self.sym_map.get(name) {
            return id;
        }
        let id = SymId(u16::try_from(self.syms.len()).expect("symbol table overflow"));
        self.syms.push(name.to_string());
        self.sym_map.insert(name.to_string(), id);
        id
    }

    pub fn sym_name(&self, id: SymId) -> &str {
        &self.syms[id.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn node(&self, id: ExprId) -> &ExprNode {
        &self.nodes[id.0 as usize]
    }

    pub fn is_term(&self, id: ExprId) -> bool {
        self.node(id).is_term
    }

    pub fn is_formula(&self, id: ExprId) -> bool {
        !self.node(id).is_term
    }

    pub fn is_atomic(&self, id: ExprId) -> bool {
        matches!(
            self.node(id).tag,
            Tag::Bot | Tag::PredF | Tag::Eq | Tag::Le
        )
    }

    pub fn has_fv(&self, id: ExprId, v: SymId) -> bool {
        self.node(id).fv.binary_search(&v).is_ok()
    }

    pub fn mk(&mut self, tag: Tag, args: Vec<ExprId>) -> ExprId {
        if let Some(&id) = self.intern.get(&(tag, args.clone())) {
            return id;
        }
        let is_term = matches!(tag, Tag::Var(_) | Tag::Fn(_));
        match tag {
            Tag::Var(_) => assert!(args.is_empty()),
            Tag::Fn(_) => {
                for &c in &args {
                    assert!(self.is_term(c), "Fn argument must be a term");
                }
            }
            Tag::Bot => assert!(args.is_empty()),
            Tag::PredF => {
                assert_eq!(args.len(), 1);
                assert!(self.is_term(args[0]));
            }
            Tag::Eq | Tag::Le => {
                assert_eq!(args.len(), 2);
                assert!(self.is_term(args[0]) && self.is_term(args[1]));
            }
            Tag::Imp | Tag::And | Tag::Or | Tag::Iff => {
                assert_eq!(args.len(), 2);
                assert!(self.is_formula(args[0]) && self.is_formula(args[1]));
            }
            Tag::All(_) | Tag::Ex(_) => {
                assert_eq!(args.len(), 1);
                assert!(self.is_formula(args[0]));
            }
        }

        let mut tree_size = 1u64;
        let mut nq = u32::from(matches!(tag, Tag::All(_) | Tag::Ex(_)));
        let mut has_f = matches!(tag, Tag::PredF);
        let mut fv = Vec::new();
        for &c in &args {
            let cn = self.node(c);
            tree_size = tree_size.saturating_add(cn.tree_size);
            nq = nq.saturating_add(cn.nq);
            has_f |= cn.has_f;
            for &v in &cn.fv {
                if let Err(pos) = fv.binary_search(&v) {
                    fv.insert(pos, v);
                }
            }
        }
        match tag {
            Tag::Var(v) => fv.push(v),
            Tag::All(b) | Tag::Ex(b) => {
                if let Ok(pos) = fv.binary_search(&b) {
                    fv.remove(pos);
                }
            }
            _ => {}
        }
        let term_max = if is_term {
            tree_size
        } else {
            args.iter()
                .map(|&c| self.node(c).term_max)
                .max()
                .unwrap_or(0)
        };

        let id = ExprId(u32::try_from(self.nodes.len()).expect("arena overflow"));
        let node = ExprNode {
            tag,
            args: args.clone(),
            is_term,
            tree_size,
            term_max,
            nq,
            has_f,
            fv,
        };
        self.nodes.push(node);
        self.intern.insert((tag, args), id);
        id
    }

    pub fn var(&mut self, name: &str) -> ExprId {
        let s = self.sym(name);
        self.mk(Tag::Var(s), Vec::new())
    }

    pub fn var_sym(&mut self, s: SymId) -> ExprId {
        self.mk(Tag::Var(s), Vec::new())
    }

    pub fn zero(&self) -> ExprId {
        self.e_zero
    }

    pub fn bot(&self) -> ExprId {
        self.e_bot
    }

    pub fn succ(&mut self, t: ExprId) -> ExprId {
        self.mk(Tag::Fn(self.s_succ), vec![t])
    }

    pub fn iter_succ(&mut self, n: usize, mut t: ExprId) -> ExprId {
        for _ in 0..n {
            t = self.succ(t);
        }
        t
    }

    pub fn numeral(&mut self, n: usize) -> ExprId {
        let z = self.e_zero;
        self.iter_succ(n, z)
    }

    pub fn add(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Fn(self.s_add), vec![a, b])
    }

    pub fn mul(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Fn(self.s_mul), vec![a, b])
    }

    pub fn exp(&mut self, a: ExprId) -> ExprId {
        self.mk(Tag::Fn(self.s_exp), vec![a])
    }

    pub fn log2(&mut self, a: ExprId) -> ExprId {
        self.mk(Tag::Fn(self.s_log2), vec![a])
    }

    pub fn func(&mut self, name: &str, args: Vec<ExprId>) -> ExprId {
        let s = self.sym(name);
        self.mk(Tag::Fn(s), args)
    }

    pub fn pred_f(&mut self, t: ExprId) -> ExprId {
        self.mk(Tag::PredF, vec![t])
    }

    pub fn eq(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Eq, vec![a, b])
    }

    pub fn le(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Le, vec![a, b])
    }

    pub fn imp(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Imp, vec![a, b])
    }

    pub fn not(&mut self, a: ExprId) -> ExprId {
        let b = self.e_bot;
        self.imp(a, b)
    }

    pub fn and(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::And, vec![a, b])
    }

    pub fn or(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Or, vec![a, b])
    }

    pub fn iff(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.mk(Tag::Iff, vec![a, b])
    }

    pub fn all(&mut self, v: SymId, body: ExprId) -> ExprId {
        self.mk(Tag::All(v), vec![body])
    }

    pub fn all_str(&mut self, name: &str, body: ExprId) -> ExprId {
        let v = self.sym(name);
        self.all(v, body)
    }

    pub fn ex(&mut self, v: SymId, body: ExprId) -> ExprId {
        self.mk(Tag::Ex(v), vec![body])
    }

    pub fn ex_str(&mut self, name: &str, body: ExprId) -> ExprId {
        let v = self.sym(name);
        self.ex(v, body)
    }

    /// Iterative capture-refusing substitution `root[repl / var]`.
    pub fn subst(&mut self, root: ExprId, var: SymId, repl: ExprId) -> Result<ExprId, String> {
        if !self.is_term(repl) {
            return Err("subst: replacement is not a term".to_string());
        }
        if !self.has_fv(root, var) {
            return Ok(root);
        }
        let mut stack: Vec<(ExprId, bool)> = vec![(root, false)];
        while let Some((cur, done)) = stack.pop() {
            if !self.has_fv(cur, var) {
                continue;
            }
            if self.subst_cache.contains_key(&(cur, var, repl)) {
                continue;
            }
            let tag = self.node(cur).tag;
            if !done {
                if let Tag::All(b) | Tag::Ex(b) = tag {
                    // Since `var` is free in `cur`, `b != var` and `var` is free in body.
                    if self.has_fv(repl, b) {
                        return Err(format!(
                            "capture: substituting {} for {} under binder {}",
                            self.fmt_expr(repl),
                            self.sym_name(var),
                            self.sym_name(b)
                        ));
                    }
                }
                stack.push((cur, true));
                let args = self.node(cur).args.clone();
                for c in args.into_iter().rev() {
                    if self.has_fv(c, var) && !self.subst_cache.contains_key(&(c, var, repl)) {
                        stack.push((c, false));
                    }
                }
            } else {
                let res = match tag {
                    Tag::Var(v) => {
                        debug_assert_eq!(v, var);
                        repl
                    }
                    _ => {
                        let args = self.node(cur).args.clone();
                        let mut new_args = Vec::with_capacity(args.len());
                        for c in args {
                            if !self.has_fv(c, var) {
                                new_args.push(c);
                            } else {
                                new_args.push(self.subst_cache[&(c, var, repl)]);
                            }
                        }
                        self.mk(tag, new_args)
                    }
                };
                self.subst_cache.insert((cur, var, repl), res);
            }
        }
        Ok(self.subst_cache[&(root, var, repl)])
    }

    /// Total number of distinct `ExprId` nodes reachable from `roots` (DAG-shared symbols).
    pub fn dag_symbol_count(&self, roots: &[ExprId]) -> u64 {
        let mut seen: HashSet<ExprId> = HashSet::new();
        let mut stack: Vec<ExprId> = roots.to_vec();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            for &c in &self.node(cur).args {
                stack.push(c);
            }
        }
        seen.len() as u64
    }

    /// Iterative depth of variable `var` inside term `term` (0 if absent; max depth of `Fn` wrappers over `var`).
    pub fn var_depth_in_term(&self, term: ExprId, var: SymId) -> u32 {
        if !self.has_fv(term, var) {
            return 0;
        }
        let mut memo: HashMap<ExprId, u32> = HashMap::new();
        let mut stack = vec![(term, false)];
        while let Some((cur, done)) = stack.pop() {
            if !self.has_fv(cur, var) || memo.contains_key(&cur) {
                continue;
            }
            if !done {
                stack.push((cur, true));
                for &c in &self.node(cur).args {
                    if self.has_fv(c, var) {
                        stack.push((c, false));
                    }
                }
            } else {
                let d = match self.node(cur).tag {
                    Tag::Var(v) => {
                        debug_assert_eq!(v, var);
                        0
                    }
                    Tag::Fn(_) => {
                        let m = self
                            .node(cur)
                            .args
                            .iter()
                            .filter(|&&c| self.has_fv(c, var))
                            .map(|c| memo[c])
                            .max()
                            .unwrap_or(0);
                        m.saturating_add(1)
                    }
                    _ => 0,
                };
                memo.insert(cur, d);
            }
        }
        memo[&term]
    }

    /// Iterative formatter (collapses long unary `S^k t` chains to keep diagnostics readable).
    pub fn fmt_expr(&self, root: ExprId) -> String {
        enum Tok<'a> {
            Str(&'a str),
            Owned(String),
            Expr(ExprId),
        }
        let mut out = String::new();
        let mut stack = vec![Tok::Expr(root)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => out.push_str(s),
                Tok::Owned(s) => out.push_str(&s),
                Tok::Expr(id) => {
                    let n = self.node(id);
                    match n.tag {
                        Tag::Var(v) => out.push_str(self.sym_name(v)),
                        Tag::Fn(f) if f == self.s_zero => out.push('0'),
                        Tag::Fn(f) if f == self.s_succ => {
                            let mut k = 0usize;
                            let mut cur = id;
                            while let Tag::Fn(ff) = self.node(cur).tag {
                                if ff == self.s_succ {
                                    k += 1;
                                    cur = self.node(cur).args[0];
                                } else {
                                    break;
                                }
                            }
                            if k >= 4 {
                                stack.push(Tok::Expr(cur));
                                stack.push(Tok::Owned(format!("S^{k} ")));
                            } else {
                                stack.push(Tok::Expr(n.args[0]));
                                stack.push(Tok::Str("S"));
                            }
                        }
                        Tag::Fn(f) if f == self.s_add => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str("+"));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("("));
                        }
                        Tag::Fn(f) if f == self.s_mul => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str("*"));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("("));
                        }
                        Tag::Fn(f) if f == self.s_exp => {
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("2^"));
                        }
                        Tag::Fn(f) => {
                            stack.push(Tok::Str(")"));
                            for (i, &c) in n.args.iter().enumerate().rev() {
                                stack.push(Tok::Expr(c));
                                if i > 0 {
                                    stack.push(Tok::Str(","));
                                }
                            }
                            stack.push(Tok::Str("("));
                            stack.push(Tok::Str(self.sym_name(f)));
                        }
                        Tag::Bot => out.push_str("bot"),
                        Tag::PredF => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("F("));
                        }
                        Tag::Eq => {
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str("="));
                            stack.push(Tok::Expr(n.args[0]));
                        }
                        Tag::Le => {
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str("<="));
                            stack.push(Tok::Expr(n.args[0]));
                        }
                        Tag::Imp => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str(" -> "));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("("));
                        }
                        Tag::And => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str(" & "));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("("));
                        }
                        Tag::Or => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str(" | "));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("("));
                        }
                        Tag::Iff => {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Expr(n.args[1]));
                            stack.push(Tok::Str(" <-> "));
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("("));
                        }
                        Tag::All(v) => {
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("."));
                            stack.push(Tok::Str(self.sym_name(v)));
                            stack.push(Tok::Str("A"));
                        }
                        Tag::Ex(v) => {
                            stack.push(Tok::Expr(n.args[0]));
                            stack.push(Tok::Str("."));
                            stack.push(Tok::Str(self.sym_name(v)));
                            stack.push(Tok::Str("E"));
                        }
                    }
                }
            }
        }
        out
    }
}
