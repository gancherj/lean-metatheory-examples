import Lean
open Lean Elab Meta

@[grind]
inductive Ty where
  | TNat
  | TFun : Ty -> Ty -> Ty
  deriving DecidableEq, Repr, ToExpr

inductive Ctx where
  | Nil
  | Extend : Ctx -> Ctx
  deriving ToExpr

inductive Pos : Ctx -> Type where
  | Z : Pos (.Extend c)
  | S : Pos c -> Pos (.Extend c)
  deriving ToExpr

inductive STLC : Ctx -> Type where
  | Var : Pos G -> STLC G
  | App : STLC G -> STLC G -> STLC G
  | Plus : STLC G -> STLC G -> STLC G
  -- Include optional type for the binder.
  -- Unused in this file.
  | Abs : Option Ty -> STLC (.Extend G) -> STLC G
  | Const : Nat -> STLC G

abbrev extendRenaming (f : Pos G -> Pos G') : Pos (G.Extend) -> Pos (G'.Extend) :=
  fun i =>
    match i with
    | .Z => .Z
    | .S i => .S (f i)

@[grind]
def STLC.rename (e : STLC G) (f : Pos G -> Pos G') : STLC G' :=
  match e with
  | .Var i => .Var (f i)
  | .App e1 e2 => .App (e1.rename f) (e2.rename f)
  | .Plus e1 e2 => .Plus (e1.rename f) (e2.rename f)
  | .Const i => .Const i
  | .Abs ot k => .Abs ot (k.rename (extendRenaming f))

abbrev extendSubst (f : Pos G -> STLC G') : Pos G.Extend -> STLC G'.Extend :=
  fun i =>
    match i with
    | .Z => .Var .Z
    | .S i => (f i).rename .S


@[grind]
def STLC.subst (e : STLC G) (f : Pos G -> STLC m) : STLC m :=
  match e with
  | .Var i => f i
  | .App e1 e2 => .App (e1.subst f) (e2.subst f)
  | .Plus e1 e2 => .Plus (e1.subst f) (e2.subst f)
  | .Const i => .Const i
  | .Abs ot k => .Abs ot (k.subst (extendSubst f))

abbrev STLC.subst1 (e : STLC (.Extend .Nil)) (v : STLC .Nil) :=
  e.subst (fun _ => v)



@[simp, grind =]
theorem STLC.rename_id (e : STLC G) :
  e.rename (fun i => i) = e := by
    induction e <;> grind

@[simp, grind .]
theorem extendSubst_id G :
  extendSubst (fun (x : Pos G) => .Var x) = (.Var) := by
    unfold extendSubst
    funext i
    simp
    cases i
    simp
    simp
    simp [STLC.rename]




@[simp, grind =]
theorem STLC.rename0 (e : STLC .Nil) :
  e.rename f = e := by
    have: f = fun i => i := by
      funext i
      cases i
    grind



@[simp, grind =]
theorem STLC.rename_rename (e : STLC G) (f : Pos G -> Pos G') (g : Pos G' -> Pos G'') :
  (e.rename f).rename g =
  e.rename (fun x => g (f x)) := by
    revert G' G''
    induction e <;> grind

@[simp, grind =]
theorem STLC.subst_rename (e : STLC G) (f : Pos G -> Pos G') (g : Pos G' -> STLC G'') :
  (e.rename f).subst g =
  e.subst (fun x => g (f x)) := by
    revert G' G''
    induction e <;> grind


@[simp, grind =]
theorem STLC.rename_subst (e : STLC G) (f : Pos G -> STLC G') (g : Pos G' -> Pos G'') :
  (e.subst f).rename g =
  e.subst (fun i => (f i).rename g) := by
    revert G' G''
    induction e <;> grind


@[simp, grind =]
theorem STLC.subst_subst (e : STLC G) (f : Pos G -> STLC G') (g : Pos G' -> STLC G'') :
  (e.subst f).subst g =
  e.subst (fun x => (f x).subst g) := by
    revert G' G''
    induction e <;> grind


@[simp, grind =]
theorem STLC.subst_id (e : STLC G) :
  e.subst (fun x => .Var x) = e := by
    induction e <;> grind


@[simp, grind =]
theorem STLC.subst0 (e : STLC .Nil) :
  e.subst f = e := by
    have: f = .Var := by
      funext i; cases i
    grind

@[grind]
inductive STLC.bigstep : STLC .Nil -> STLC .Nil -> Prop where
  | Big_Const : (STLC.Const i).bigstep (.Const i)
  | Big_Abs : (STLC.Abs ot k).bigstep (.Abs ot k)
  | Big_Plus (e1 : STLC .Nil) (e2 : STLC .Nil) :
    STLC.bigstep e1 (STLC.Const i) ->
    STLC.bigstep e2 (.Const j) ->
    STLC.bigstep
      (.Plus e1 e2)
      (.Const (i + j))
  | Big_App (e1 : STLC .Nil) (e2 : STLC .Nil) k v :
    STLC.bigstep e1 (.Abs _ k) ->
    STLC.bigstep e2 v ->
    STLC.bigstep (k.subst1 v) res ->
    STLC.bigstep (.App e1 e2) res


@[grind]
inductive STLC.isConst : STLC G -> Prop where
  | IsConst : STLC.isConst (STLC.Const j)

@[grind]
inductive STLC.isAbs : STLC G -> Prop where
  | IsConst : STLC.isAbs (STLC.Abs _ j)


@[simp, grind]
def Ty.contains (t : Ty) (e : STLC .Nil) :=
  match t with
  | TNat => e.isConst
  | TFun t1 t2 =>
    e.isAbs ∧
    forall arg,
      t1.contains arg ->
      forall v,
        (STLC.App e arg).bigstep v ->
        t2.contains v

@[grind .]
theorem bigstep_bigstep (e : STLC .Nil) :
  e.bigstep v ->
  v.bigstep v := by
    intros h
    induction h <;> grind


@[simp, grind]
def TCtx G := Pos G -> Ty

abbrev Posfun.cons (x : A) (f : Pos G -> A) : Pos G.Extend -> A :=
  fun i =>
    match i with
    | .Z => x
    | .S i => f i

@[simp]
abbrev TCtx.cons (t : Ty) (g : TCtx G) : TCtx G.Extend :=
  Posfun.cons t g


-- Could be in type if we used mathlib hack
@[grind]
inductive has_type : TCtx n -> STLC n -> Ty -> Prop where
  | Var_HasType (i : Pos n) (g : TCtx n) : has_type g (STLC.Var i) (g i)
  | Const_HasType : has_type g (STLC.Const n) .TNat
  | Abs_HasType t (g : TCtx n) : has_type (g.cons t) e res -> has_type g (.Abs _ e) (.TFun t res)
  | App_HasType (g : TCtx n) : has_type g e1 (.TFun t1 t2) -> has_type g e2 t1 -> has_type g (.App e1 e2) t2
  | Plus_HasType : has_type g e1 .TNat -> has_type g e2 .TNat -> has_type g (.Plus e1 e2) .TNat


@[simp, grind]
def valid (g : TCtx n) (e : STLC n) (t : Ty) :=
  forall (f : Pos n -> STLC .Nil) v,
    (forall i, (g i).contains (f i)) ->
    (e.subst f).bigstep v ->
    t.contains v

@[grind ->]
theorem Ty.contains_bigstep_eq (t : Ty) v v' :
  t.contains v ->
  v.bigstep v' ->
  v = v' := by
    revert v v'
    induction t <;> simp at * <;> grind

theorem bigstep_ext (e1 : STLC .Nil) e2 v :
  e1.bigstep v ->
  e1 = e2 ->
  e2.bigstep v := by
    grind

grind_pattern bigstep_ext => e1.bigstep v, e2.bigstep v

@[grind <-]
theorem subst_ext (e : STLC (.Extend G)) (f g : Pos G.Extend -> STLC G') :
  f .Z = g .Z ->
  (forall (i : Pos G), f i.S = g i.S) ->
  e.subst f = e.subst g := by
    intros
    congr
    funext i
    cases i <;> grind

theorem has_type.sound (g : TCtx n) (e : STLC n) (t : Ty) :
  has_type g e t ->
  valid g e t := by
    intros h
    induction h with
    | Var_HasType =>  grind
    | Const_HasType => grind
    | Plus_HasType => grind
    | App_HasType G h1 h2 ih1 ih2 =>
      simp
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      cases Hv with
      | Big_App f arg k v h3 h4 h5 =>
        simp at ih1
        simp at ih2
        specialize (ih1 f _ Hf h3)
        specialize (ih2 f _ Hf h4)
        obtain ⟨_, ih1⟩ := ih1
        specialize (ih1 v ih2)
        apply ih1
        constructor
        constructor
        apply bigstep_bigstep
        apply h4
        assumption
    | Abs_HasType t G h ih =>
      simp_all
      intros f v Hf Hv
      constructor
      grind
      intros arg Harg v1 Hv1
      cases Hv1 with
    | Big_App f arg k v h3 h4 h5  =>
        apply (ih (Posfun.cons arg f))
        grind
        cases Hv
        cases h3
        apply bigstep_ext
        apply h5
        simp
        grind
