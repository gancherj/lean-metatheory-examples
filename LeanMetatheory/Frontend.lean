import Lean
import LeanMetatheory.DeBruijnExplicit
import LeanMetatheory.Interp

declare_syntax_cat lam
declare_syntax_cat ty

syntax "nat" : ty
syntax ty "->" ty : ty
syntax "(" ty ")" : ty

syntax ident : lam
syntax num : lam
syntax "(" lam ")" : lam
syntax "fun" ident "=>" lam : lam
syntax "fun" ident ":" ty "=>" lam : lam
syntax lam "+" lam : lam
syntax lam lam : lam

open Lean Elab Meta

partial def elabTy (t : TSyntax `ty) : MetaM Expr :=
  match t with
  | `(ty| nat ) => return (mkConst ``Ty.TNat)
  | `(ty| ( $t ) ) => elabTy t
  | `(ty| $t1 -> $t2 ) => do
      mkAppM ``Ty.TFun #[<- elabTy t1, <- elabTy t2]
  | _ => throwUnsupportedSyntax

abbrev SCtx := List String

def SCtx.toCtx (s : SCtx) : Ctx :=
  match s with
  | [] => Ctx.Nil
  | _ :: s' => Ctx.Extend $ toCtx s'

def SCtx.lookup (c : SCtx) (x : String) : Option (Pos c.toCtx) :=
  match c with
  | [] => none
  | y :: c' =>
    if x = y then return .Z else
      match lookup c' x with
      | none => none
      | some p => some (.S p)


def mkSTLC1 (n : Name) (ctx : SCtx) (e : Expr) : Expr :=
  (.app (.app (mkConst n) (toExpr ctx.toCtx)) e)

def mkSTLC2 (n : Name) (ctx : SCtx) (e e' : Expr) : Expr :=
  .app (.app (.app (mkConst n) (toExpr ctx.toCtx)) e) e'


partial def elabTm (ctx : SCtx) (t : TSyntax `lam) : MetaM Expr :=
  match t with
  | `(lam| $i:ident ) => do
    match SCtx.lookup ctx i.getId.toString with
    | none => throwError s!"Could not find variable {i.getId.toString}"
    | some p => pure $ mkSTLC1 ``STLC.Var ctx (toExpr p)
  | `(lam| ( $e ) ) => elabTm ctx e
  | `(lam| $n:num ) =>
    pure $ mkSTLC1 ``STLC.Const ctx $ mkNatLit n.getNat
    -- mkAppM ``STLC.Const #[mkNatLit n.getNat]
  | `(lam| $e1 $e2 ) => do
    pure $ mkSTLC2 ``STLC.App ctx (<- elabTm ctx e1) (<- elabTm ctx e2)
  | `(lam | fun $x => $e ) => do
    let b <- elabTm (x.getId.toString :: ctx) e
    let o : Option Ty := none
    pure $ mkSTLC2 ``STLC.Abs ctx (toExpr o) b
  | `(lam | fun $x : $t => $e ) => do
    let b <- elabTm (x.getId.toString :: ctx) e
    let t <- elabTy t
    let ann <- mkAppM ``some #[t]
    pure $ mkSTLC2 ``STLC.Abs ctx ann b
  | `(lam | $e1 + $e2) => do
    pure $ mkSTLC2 ``STLC.Plus ctx (<- elabTm ctx e1) (<- elabTm ctx e2)
  | _ => throwUnsupportedSyntax


elab "{{" e:lam "}}" : term =>
  elabTm [] e

def emptyPosfun : (Pos .Nil) -> α := fun x => nomatch x

def emptyInterp : TCtx.interp emptyPosfun :=
  fun i => nomatch i

def closedSTLC := STLC .Nil

def doInfer (e : closedSTLC) : Except String Nat :=
  match STLC.infer e emptyPosfun with
  | .error s => throw s
  | .ok ⟨t, res⟩ =>
    match t with
    | .TNat =>
      return res emptyInterp
    | _ => throw "Didn't get base type"


#check ({{ 42 }} : STLC .Nil)

#eval doInfer {{
    ((fun x : nat => fun y: nat => x + y) 42 ) 24
    }}
