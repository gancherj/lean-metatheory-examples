import Lean
open Lean Elab Meta

inductive STLC : Nat -> Type where
  | Var : Fin n -> STLC n
  | App : STLC n -> STLC n -> STLC n
  | Plus : STLC n -> STLC n -> STLC n
  | Abs : STLC (n + 1) -> STLC n
  | Const : Nat -> STLC n
  deriving ToExpr

declare_syntax_cat stlc

syntax:70 ident : stlc
syntax:60 num : stlc
syntax:100 "(" stlc ")" : stlc
syntax:50 "fun" ident "=>" stlc : stlc
syntax:40 stlc:41 stlc:40 : stlc
syntax:30 stlc:31 "+" stlc:30 : stlc

def Ctx := List String

def Ctx.lookup (c : Ctx) (s : String) : Option (Fin c.length) :=
  c.finIdxOf? s

partial def STLC.elab (t : TSyntax `stlc) (ctx : Ctx) : MetaM Expr :=
  match t with
  | `(stlc| ( $e ) ) => STLC.elab e ctx
  | `(stlc | $i:ident ) =>
    match ctx.lookup i.getId.toString with
    | none => throwError s!"Unknown variable: {i}"
    | some idx =>
      return ((mkConst ``STLC.Var).app (mkNatLit ctx.length)).app (toExpr idx)
  | `(stlc | fun $i => $e ) => do
    let s <- STLC.elab e (i.getId.toString :: ctx) -- DeBruijn index: new variables at head of list
    mkAppM ``STLC.Abs #[s]
  | `(stlc | $e1 $e2 ) => do
    mkAppM ``STLC.App #[<- STLC.elab e1 ctx, <- STLC.elab e2 ctx]
  | `(stlc | $c:num ) => do
    mkAppM ``STLC.Const #[mkNatLit c.getNat]
  | `(stlc | $e1 + $e2) => do
    mkAppM ``STLC.Plus #[<- STLC.elab e1 ctx, <- STLC.elab e2 ctx]
  | _ => throwUnsupportedSyntax

elab "{{" e:stlc "}}" : term => STLC.elab e []

set_option pp.fieldNotation false
#eval {{ fun i => fun j => i + j }}

-- Here, because variables are unnamed, we are good.

@[grind]
abbrev bumpRename (f : Fin n -> Fin m) : Fin (n + 1) -> Fin (m + 1) :=
  fun i =>
    Fin.cases 0 (Fin.succ ∘ f) i

@[simp]
theorem bumpRename_id n : bumpRename (fun (x : Fin n) => x) = fun y => y := by
  unfold bumpRename
  funext i
  cases i using Fin.cases <;> simp


@[simp, grind]
def STLC.rename (e : STLC n) (f : Fin n -> Fin m) : STLC m :=
  match e with
  | .Var i => .Var (f i)
  | .App e1 e2 => .App (e1.rename f) (e2.rename f)
  | .Plus e1 e2 => .Plus (e1.rename f) (e2.rename f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.rename (bumpRename f))


@[simp, grind]
def bumpSubst (f : Fin n -> STLC m) : Fin (n + 1) -> STLC (m + 1) :=
  fun i =>
        Fin.cases
          (.Var 0)
          (fun j => (f j).rename Fin.succ)
          i

@[simp, grind =]
theorem bumpSubst_id n :
  bumpSubst (fun (x : Fin n) => .Var x) = fun x => .Var x := by
    unfold bumpSubst; funext i; cases i using Fin.cases <;> simp


@[simp, grind]
def STLC.subst (e : STLC n) (f : Fin n -> STLC m) : STLC m :=
  match e with
  | .Var i => f i
  | .App e1 e2 => .App (e1.subst f) (e2.subst f)
  | .Plus e1 e2 => .Plus (e1.subst f) (e2.subst f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.subst (bumpSubst f)) -- Need to lift f to Fin n + 1 -> STLC m + 1



@[grind <-]
theorem STLC.subst_ext (e : STLC (n + 1)) (f g : Fin (n + 1) -> STLC m) :
  f 0 = g 0 ->
  (forall i, f (Fin.succ i) = g (Fin.succ i)) ->
  subst e f = subst e g := by
    intros
    congr
    funext i
    cases i using Fin.cases <;> grind


@[grind <-]
theorem STLC.rename_ext (e : STLC (n + 1)) (f g : Fin (n + 1) -> Fin m) :
  f 0 = g 0 ->
  (forall i, f (Fin.succ i) = g (Fin.succ i)) ->
  rename e f = rename e g :=   by
    intros; congr; funext i; cases i using Fin.cases <;> grind


@[simp, grind]
def STLC.subst1 (e : STLC 1) (v : STLC 0) : STLC 0 :=
 e.subst (fun _ => v)


@[simp, grind =]
theorem STLC.rename_id (e : STLC n) :
  e.rename (fun i => i) = e := by
    induction e <;> grind

@[simp, grind =]
theorem STLC.rename0 (e : STLC 0) :
  e.rename f = e := by
    have: f = fun i => i := by
      funext i
      apply Fin.elim0; assumption
    grind


@[simp, grind =]
theorem STLC.rename_rename (e : STLC n) (f : Fin n -> Fin m) (g : Fin m -> Fin k) :
  (e.rename f).rename g =
  e.rename (fun x => g (f x)) := by
    revert f g m k
    induction e <;> grind

@[simp, grind =]
theorem STLC.subst_rename (e : STLC n) (f : Fin n -> Fin m) (g : Fin m -> STLC k) :
  (e.rename f).subst g =
  e.subst (fun x => g (f x)) := by
    revert f g m k
    induction e
    grind
    grind
    grind
    intros n m f g
    simp
    rename_i ih
    simp [ih]
    grind
    grind




@[simp, grind =]
theorem STLC.rename_subst (e : STLC n) (f : Fin n -> STLC m) (g : Fin m -> Fin k) :
  (e.subst f).rename g =
  e.subst (fun i => (f i).rename g) := by
    revert f g m k
    induction e
    grind
    grind
    grind
    rename_i ih
    intros
    simp [ih]
    grind
    grind


@[simp, grind =]
theorem STLC.subst_subst (e : STLC n) (f : Fin n -> STLC m) (g : Fin m -> STLC k) :
  (e.subst f).subst g =
  e.subst (fun x => (f x).subst g) := by
    revert f g m k
    induction e
    grind
    grind
    grind
    rename_i ih
    simp [ih]
    intros
    apply subst_ext <;> grind
    grind


@[simp, grind =]
theorem STLC.subst_id (e : STLC n) :
  e.subst (fun x => .Var x) = e := by
    induction e <;> grind

@[simp, grind =]
theorem STLC.subst0 (e : STLC 0) :
  e.subst f = e := by
    have: f = fun x => .Var x := by
      funext i
      apply Fin.elim0; assumption
    grind


@[grind]
inductive STLC.bigstep : STLC 0 -> STLC 0 -> Prop where
  | Big_Const : (STLC.Const i).bigstep (.Const i)
  | Big_Abs : (STLC.Abs k).bigstep (.Abs k)
  | Big_Plus (e1 : STLC 0) (e2 : STLC 0) :
    STLC.bigstep e1 (STLC.Const i) ->
    STLC.bigstep e2 (.Const j) ->
    STLC.bigstep
      (.Plus e1 e2)
      (.Const (i + j))
  | Big_App (e1 : STLC 0) (e2 : STLC 0) :
    STLC.bigstep e1 (.Abs k) ->
    STLC.bigstep e2 v ->
    STLC.bigstep (k.subst1 v) res ->
    STLC.bigstep (.App e1 e2) res

@[grind ->]
theorem STLC.bigstep_abs_eq (e1 e2 : STLC (1)) :
  (STLC.Abs e1).bigstep (.Abs e2) ->
  e1 = e2 := by
    intro h; cases h; simp

@[grind ->]
theorem STLC.bigstep_is_value (e : STLC 0) v v' :
  e.bigstep v ->
  v.bigstep v' ->
  v = v' := by
    intros h1
    revert v'
    induction h1 <;> grind

@[grind ->]
theorem STLC.bigstep_steps_to_same (e : STLC 0) v :
  e.bigstep v ->
  v.bigstep v := by
    intros h
    induction h <;> grind



@[grind]
inductive Ty where
  | TNat
  | TFun : Ty -> Ty -> Ty

@[simp, grind]
def STLC.isConst (e : STLC i) :=
  match e with
  | .Const _ => True
  | _ => False

@[simp, grind]
def STLC.isAbs (e : STLC i) :=
  match e with
  | .Abs _ => True
  | _ => False


@[simp, grind]
def Ty.contains (t : Ty) (e : STLC 0) :=
  match t with
  | TNat => e.isConst
  | TFun t1 t2 =>
    e.isAbs ∧
    forall arg,
      t1.contains arg ->
      forall v,
        (STLC.App e arg).bigstep v ->
        t2.contains v


theorem Ty.contains_value (t : Ty) (e : STLC 0) :
  t.contains e ->
  e.bigstep e' ->
  e = e' := by
    induction t
    cases e <;> simp
    grind
    intros
    cases e <;> simp at *
    grind




theorem Ty.contains_value_bigstep (t : Ty) (e : STLC 0) :
  t.contains e ->
  e.bigstep e := by
    induction t
    simp
    cases e <;> simp
    grind
    cases e <;> simp
    grind


@[simp, grind]
def TCtx n := Fin n -> Ty

@[simp, grind]
abbrev Finfun.cons (x : α) (f : Fin n -> α) : Fin (n + 1) -> α :=
  fun i =>
    Fin.cases
      x
      f
      i

@[simp, grind]
def TCtx.cons (t : Ty) (g : TCtx n) : TCtx (n + 1) :=
  fun i =>
    Fin.cases
      t -- 0 :-> t
      g -- S n -> g (n)
      i

@[grind]
inductive has_type : TCtx n -> STLC n -> Ty -> Prop where
  | Var_HasType (i : Fin n) (g : TCtx n) : has_type g (STLC.Var i) (g i)
  | Const_HasType : has_type g (STLC.Const n) .TNat
  | Abs_HasType t (g : TCtx n) : has_type (g.cons t) e res -> has_type g (.Abs e) (.TFun t res)
  | App_HasType (g : TCtx n) : has_type g e1 (.TFun t1 t2) -> has_type g e2 t1 -> has_type g (.App e1 e2) t2
  | Plus_HasType : has_type g e1 .TNat -> has_type g e2 .TNat -> has_type g (.Plus e1 e2) .TNat


@[simp, grind]
def valid (g : TCtx n) (e : STLC n) (t : Ty) :=
  forall (f : Fin n -> STLC 0) v,
    (forall i, (g i).contains (f i)) ->
    (e.subst f).bigstep v ->
    t.contains v


@[grind ->]
theorem Ty.contains_bigstep_contains (t : Ty) e v :
  t.contains e ->
  e.bigstep v ->
  t.contains v := by
    intros h1 h2
    have: e = v := by
      apply Ty.contains_value
      apply h1
      assumption
    subst this
    assumption

theorem STLC.bigstep_ext e e' v :
  STLC.bigstep e v ->
  e = e' ->
  STLC.bigstep e' v := by  grind

theorem has_type.sound (g : TCtx n) (e : STLC n) (t : Ty) :
  has_type g e t ->
  valid g e t := by
    intros h
    induction h with
    | Var_HasType => grind
    | Const_HasType => grind
    | Abs_HasType _ _ _ ih =>
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      cases Hv
      simp [Ty.contains]
      intros arg h1 v Hv
      simp_all
      apply (ih (Finfun.cons arg f))
      intros i
      cases i using Fin.cases <;> grind
      cases Hv <;> simp_all
      rename_i h _ _
      have h0 := STLC.bigstep_abs_eq _ _ h
      subst h0
      clear h
      rename_i h
      simp at h
      apply (STLC.bigstep_ext _ _ _ h)
      congr
      funext i
      cases i using Fin.cases
      simp
      rename_i harg
      have h2 :=  (Ty.contains_value _ _ h1 harg)
      grind
      simp
    | App_HasType g h1 h2 ih1 ih2 => {
        intros f v Hf Hv
        simp at Hv
        cases Hv
        simp at ih1
        rename_i k _ _ _ _
        specialize (ih1 _ (.Abs k) Hf (by assumption))
        obtain ⟨_, ih1⟩ := ih1
        apply ih1
        simp at ih2
        apply ih2
        apply Hf
        assumption
        constructor
        constructor
        rotate_right
        rotate_right
        assumption
        grind
    }
    | Plus_HasType h1 h2 ih1 ih2 => grind
