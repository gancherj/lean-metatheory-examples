import Lean

-- When do you want capture avoiding substitution?



/-- When you are substituting for a term with free variables. When would this happen?
 1. If you are formalizing an _equational framework_:


  x : Nat
  ---------------
  (fun y => y + 1) (x + 2) ==
  (x + 2) + 1 ==
  x + 3



 2. If you have type variables and polymorphism.


 α ⊢ e : ∀ β, β → β → β

 α ⊢ τ type
  ----------------
 α ⊢ e [ τ ] : (β → β → β)[τ / βτ] := τ → τ → τ


 3. Partial evaluation:

 let plus x y =  ..

 let f x =
  plus x (plus 2 2)


inductive Term where
  | Var : String -> Term
  | Lam : String -> Term -> Term
  | App : Term -> Term -> Term
  | Num : Nat -> Term
  | Plus : Term -> Term -> Term

def Term.subst (t : Term) (s : Term) (k : Term)

  Dimension 1: how binders work
    - strings
    - debruijn indices
    - debruijn levels
      x:nat, y:nat |- x

      x idx 1 : db index
      x idx 0 : db level

    - scopes as types
    - Nominal types

    - Capture avoiding substitution: easy if terms are closed

  Dimension 2: evaluation strategy
    definitional interpreter
    - small step
    - big step
      - Issues around termination
      - How to resolve them?
        - Fuel
          - A fuel based monad
        - Interaction trees. Not easy in Lean since no codata.
        - Encoding the derivation tree in Prop

  - closure based interpreter

  Dimension 3: proof goals
    - Logical relations
    - Progress and preservation




-/

inductive STLC where
  | Var : String -> STLC
  | Abs : String -> STLC -> STLC
  | App : STLC -> STLC -> STLC
  | Const : Nat -> STLC
  | Plus : STLC -> STLC -> STLC
  deriving Repr

declare_syntax_cat stlc

syntax:70 ident : stlc
syntax:60 num : stlc
syntax:100 "(" stlc ")" : stlc
syntax:50 "fun" ident "=>" stlc : stlc
syntax:40 stlc:41 stlc:40 : stlc
syntax:30 stlc:31 "+" stlc:30 : stlc

open Lean Elab Meta Command

partial def STLC.elab (t : TSyntax `stlc) : MetaM Expr :=
  match t with
  | `(stlc| ( $e ) ) => STLC.elab e
  | `(stlc | $i:ident ) =>
    return mkApp (mkConst ``STLC.Var) (mkStrLit i.getId.toString)
  | `(stlc | fun $i => $e ) => do
    let s <- STLC.elab e
    mkAppM ``STLC.Abs #[mkStrLit i.getId.toString, s]
  | `(stlc | $e1 $e2 ) => do
    mkAppM ``STLC.App #[<- STLC.elab e1, <- STLC.elab e2]
  | `(stlc | $c:num ) => do
    mkAppM ``STLC.Const #[mkNatLit c.getNat]
  | `(stlc | $e1 + $e2) => do
    mkAppM ``STLC.Plus #[<- STLC.elab e1, <- STLC.elab e2]
  | _ => throwUnsupportedSyntax

elab "{{" e:stlc "}}" : term => STLC.elab e

#check {{ fun i => i + 3 2 }}

def STLC.pretty (s : STLC) : String :=
  match s with
  | .Var i => i
  | .Abs x k => s!"fun {x} => {k.pretty}"
  | .App e1 e2 => s!"({e1.pretty}) {e2.pretty}"
  | .Const i => s!"{i}"
  | .Plus e1 e2 => s!"{e1.pretty} + {e2.pretty}"

open PrettyPrinter

@[app_unexpander STLC.Var]
def unexpandVar : Unexpander
  | `($_ident $i:str ) =>
    let n := mkIdent $ Name.mkSimple i.getString
    let stx := TSyntax.mk n.raw
    `( {{  $stx  }} )
  | _ => throw ()

@[app_unexpander STLC.Const]
def unexpandConst : Unexpander
  | `($_ident $c:num ) =>
    let stx := TSyntax.mk c.raw
    `( {{ $stx }} )
  | _ => throw ()

@[app_unexpander STLC.App]
def unexpandApp : Unexpander
  | `($_ {{ $e1 }} {{ $e2 }} ) =>
    `( {{ $e1 $e2 }})
  | _ => throw ()

@[app_unexpander STLC.Plus]
def unexpandPlus : Unexpander
  | `($_ {{ $e1 }} {{ $e2 }} ) =>
    `( {{ $e1 + $e2 }})
  | _ => throw ()

@[app_unexpander STLC.Abs]
def unexpandAbs : Unexpander
  | `($_ $x:str {{ $e1 }} ) =>
    let n := mkIdent $ Name.mkSimple x.getString
    let stx := TSyntax.mk n.raw
    `( {{ fun $stx => $e1 }})
  | _ => throw ()

#check {{ fun x => fun y => x + y }}


-- Problem 1: capture-avoiding substitution


def STLC.subst1 (t : STLC) (x : String) (s : STLC) :=
  match t with
  | .Var y => if x = y then s else t
  | .App t1 t2 => App (t1.subst1 x s) (t2.subst1 x s)
  | Const _ => t
  | Plus t1 t2 => Plus (t1.subst1 x s) (t2.subst1 x s)
  | Abs y b => if x = y then t else Abs y (b.subst1 x s)


#eval {{ fun i => x + i }}.subst1 "x" {{ i }}


-- Solution 1: freshen the binder

open Std.TreeSet

def STLC.fv (e : STLC) : List String :=
  match e with
  | .Var i => [ i ]
  | .Abs i e => e.fv.erase i
  | .App e1 e2 => e1.fv ++ e2.fv
  | .Const _ => { }
  | .Plus e1 e2 => e1.fv ++ e2.fv

theorem length_prime : String.length "'" = 1 := by
  native_decide

def freshen (x : String) (t : List String) : {s : String // s ∉ t} :=
  if h : x ∉ t then ⟨x, h⟩
   else
    let x' := x ++ "'"
    freshen x' t
termination_by
  let maxLen := t.foldr (fun s acc => max acc s.length) 0
  (maxLen + 1) - x.length
decreasing_by
  simp_wf
  have h1: "'".length = 1 := by
    -- native_decide
    apply length_prime
  simp at h
  have h2 : x.length <= t.foldr (fun s acc => max acc s.length ) 0 := by
      induction t <;> grind

  simp [h1]
  omega


-- Termination issues abound!
/-
def STLC.subst (t : STLC) (x : String) (s : STLC) :=
  match t with
  | .Var y => if x = y then s else t
  | .App t1 t2 => App (t1.subst x s) (t2.subst x s)
  | Const _ => t
  | Plus t1 t2 => Plus (t1.subst x s) (t2.subst x s)
  | Abs y b => if x = y then t else
    let y' := freshen y (b.fv ++ s.fv)
    let b' := b.subst y (.Var y')
    Abs y' (b'.subst x s)
-/

@[simp]
def STLC.height (t : STLC) : Nat :=
 match t with
 | .Var _ => 0
 | .App e1 e2 => 1 + e1.height + e2.height
 | .Plus e1 e2 => 1 + e1.height + e2.height
 | .Const _ => 0
 | .Abs _ k => 1 + k.height


/- Termination issues:

def STLC.subst (t : STLC) (x : String) (s : STLC) :=
  match t with
  | .Var y => if x = y then s else t
  | .App t1 t2 => App (t1.subst x s) (t2.subst x s)
  | Const _ => t
  | Plus t1 t2 => Plus (t1.subst x s) (t2.subst x s)
  | Abs y b => if x = y then t else
    let y' := freshen y (b.fv ++ s.fv)
    let b' := b.subst y (.Var y')
    Abs y' (b'.subst x s)

Turns out to be hard to solve.

-/

-- Can prove via a measure on STLC terms (ignoring variable identity, but capturing height)
-- But quite involved, because we need to reason about a recursive call with b' instead of b.

-- Problem 2: α equality

-- Suppose we have a predicate about t being a "good" term, under context Γ, x :
-- int.  Then, we want to show that, if e is a "good" term as well, then (fun x => t) e is good.


/-


--------------
well_formed ()


-/

-- Problem 3: Hygiene
-- What if we get a definition wrong?
