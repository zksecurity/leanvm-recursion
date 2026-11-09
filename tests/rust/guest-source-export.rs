// Copyright (c) 2026 zkSecurity. Apache-2.0.
//! Untrusted source-AST export used in the disposable pinned compiler checkout.
use crate::ast::*;
use std::fmt::Write;

fn list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    if xs.len() < 32 { return format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(", ")); }
    format!("(#[{}]).toList", xs.iter().map(f).collect::<Vec<_>>().join(", "))
}
fn quoted(s: &str) -> String { format!("{s:?}") }
pub(crate) fn expr(e: &Expr) -> String {
    match e {
        Expr::Lit(n) => format!("(.lit {n})"),
        Expr::Gen => ".gen".into(),
        Expr::GPow(n) => format!("(.gpow {n})"),
        Expr::GenPow(e) => format!("(.genPow {})", expr(e)),
        Expr::Var(n) => format!("(.var {})", quoted(n)),
        Expr::Add(a,b) | Expr::Mul(a,b) | Expr::Sub(a,b) | Expr::Div(a,b)
        | Expr::Mod(a,b) | Expr::FieldDiv(a,b) | Expr::Pow(a,b) | Expr::Index(a,b) => {
            let tag = match e { Expr::Add(..) => "add", Expr::Mul(..) => "mul",
                Expr::Sub(..) => "sub", Expr::Div(..) => "div", Expr::Mod(..) => "mod",
                Expr::FieldDiv(..) => "fieldDiv", Expr::Pow(..) => "pow", _ => "index" };
            format!("(.{tag} {} {})", expr(a), expr(b))
        }
        Expr::Call(n,args) => format!("(.call {} {})", quoted(n), list(args, expr)),
        Expr::HeapBuf(n) => format!("(.heapBuf {n})"),
        Expr::HeapBufDyn(n) => format!("(.heapBufDyn {})", expr(n)),
        Expr::StackBuf(n) => format!("(.stackBuf {n})"),
        Expr::Slice(a,l,h) => format!("(.slice {} {} {})", expr(a), expr(l), expr(h)),
        Expr::ListLit(es) => format!("(.listLit {})", list(es, expr)),
        Expr::ListComp(b,n,l,h) => format!("(.listComp {} {} {} {})", expr(b), quoted(n), expr(l), expr(h)),
    }
}
fn bound(b: &ForBound) -> String {
    match b { ForBound::Const(n) => format!("(.const {n})"),
        ForBound::Runtime(e) => format!("(.runtime {})", expr(e)) }
}
pub(crate) fn stmt(s: &Stmt) -> String {
    let l = s.line;
    match &s.kind {
        StmtKind::Let(n,e) => format!("(.let_ {l} {} {})", quoted(n), expr(e)),
        StmtKind::LetTuple(ns,f,args) => format!("(.letTuple {l} {} {} {})", list(ns, |n| quoted(n)), quoted(f), list(args,expr)),
        StmtKind::AssertEq(a,b) | StmtKind::AssertNe(a,b) => {
            let tag = if matches!(&s.kind, StmtKind::AssertEq(..)) { "assertEq" } else { "assertNe" };
            format!("(.{tag} {l} {} {})",expr(a),expr(b))
        }
        StmtKind::AssertLt(e,b) => {
            let b = match b { LtBound::Const(n) => format!("(.const {n})"),
                LtBound::Runtime(e) => format!("(.runtime {})",expr(e)) };
            format!("(.assertLt {l} {} {b})",expr(e))
        }
        StmtKind::Call(n,args) => format!("(.call {l} {} {})",quoted(n),list(args,expr)),
        StmtKind::HintWitness { dest,name } => format!("(.hintWitness {l} {} {})",expr(dest),quoted(name)),
        StmtKind::LetHintWitness { name,stream } => format!("(.letHintWitness {l} {} {})",quoted(name),quoted(stream)),
        StmtKind::Print { label,value } => format!("(.print {l} {} {})",quoted(label),expr(value)),
        StmtKind::If { eq,lhs,rhs,then,els,force_const } => format!("(.if_ {l} {eq} {} {} {} {} {force_const})",expr(lhs),expr(rhs),list(then,stmt),list(els,stmt)),
        StmtKind::Match { targets,x,arms } => format!("(.match_ {l} {} {} {})",list(targets,expr),expr(x),list(arms,expr)),
        StmtKind::Store(a,i,v) => format!("(.store {l} {} {} {})",expr(a),expr(i),expr(v)),
        StmtKind::For { var,lo,hi,body } => format!("(.for_ {l} {} {lo} {} {})",quoted(var),bound(hi),list(body,stmt)),
        StmtKind::Unroll { var,lo,hi,body } => format!("(.unroll {l} {} {} {} {})",quoted(var),expr(lo),expr(hi),list(body,stmt)),
        StmtKind::Return(es) => format!("(.return_ {l} {})",list(es,expr)),
        StmtKind::CallIfNe(a,b,n,args) => format!("(.callIfNe {l} {} {} {} {})",expr(a),expr(b),quoted(n),list(args,expr)),
    }
}
fn shape(s: &Shape) -> String {
    match s { Shape::Scalar => ".scalar".into(), Shape::StackBuf(n) => format!("(.stackBuf {n})") }
}
fn param(p: &Param) -> String {
    let kind = match &p.kind { ParamKind::Const => ".const".into(),
        ParamKind::Runtime(s) => format!("(.runtime {})",shape(s)) };
    format!("⟨{}, {kind}⟩",quoted(&p.name))
}
/// Serialize one complete source function as untrusted Lean syntax.
pub(crate) fn function(f: &Func) -> String {
    format!("⟨{}, {}, {}, {}, {}⟩",quoted(&f.name),list(&f.params,param),list(&f.return_shapes,shape),list(&f.body,stmt),f.inline)
}
/// Write only untrusted syntax; acceptance requires the independent Lean validator.
pub(crate) fn export(ast: &Ast, path: &str) {
    let mut out = String::from("/-\nCopyright (c) 2026 zkSecurity.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Ast\n\n/-! Generated source AST; regenerate with tests/rust/generate-guest-translation.py. -/\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n@[expose] public section\nnamespace LeanVmSecurity.Recursion.Translation.Dsl.Pinned\n");
    for (i,f) in ast.funcs.iter().enumerate() {
        writeln!(out,"\n/-- The parsed body of `{}` before lowering. -/\ndef function{i} : Func :=\n  {}", f.name,function(f)).unwrap();
    }
    for (i,(name,vs)) in ast.const_arrays.iter().enumerate() {
        writeln!(out,"\n/-- The pinned `{name}` constant array. -/\ndef constantArray{i} : ConstantArray :=\n  ⟨{}, {}⟩",quoted(name),list(vs,|v|format!("({}, {}, {})",v.c0,v.c1,v.c2))).unwrap();
    }
    let arrays = format!("[{}]",(0..ast.const_arrays.len()).map(|i|format!("constantArray{i}")).collect::<Vec<_>>().join(", "));
    let functions = (0..ast.funcs.len()).map(|i|format!("function{i}")).collect::<Vec<_>>().join(", ");
    writeln!(out,"\n/-- The complete pinned source AST after production placeholder substitution. -/\ndef source : Ast :=\n  ⟨(#[{functions}]).toList, {arrays}⟩\n\nend LeanVmSecurity.Recursion.Translation.Dsl.Pinned").unwrap();
    std::fs::write(path,out).unwrap();
}
