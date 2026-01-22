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


/- More termination issues:


def STLC.subst' (e : STLC n) (f : Fin n -> STLC m) : STLC m :=
  match e with
  | .Var i => f i
  | .App e1 e2 => .App (e1.subst' f) (e2.subst' f)
  | .Plus e1 e2 => .Plus (e1.subst' f) (e2.subst' f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.subst' (bumpSubst f)) -- Need to lift f to Fin n + 1 -> STLC m + 1
  where
    -- OK, let's define this as a helper function
    bumpSubst : (Fin n -> STLC m) -> (Fin (n + 1) -> STLC (m + 1)) :=
      fun f i =>
        -- We case on i.
        Fin.cases
          -- 0 case: binder stays the same.
          (.Var 0)
          -- S case: need to bump up by one.
          -- But we can't use substitution because we are defining it!
          (fun j => (f j).subst' (fun x => .Var (Fin.succ x)))
          i

-/


-- Here, because variables are unnamed, we are good.

def STLC.rename (e : STLC n) (f : Fin n -> Fin m) : STLC m :=
  match e with
  | .Var i => .Var (f i)
  | .App e1 e2 => .App (e1.rename f) (e2.rename f)
  | .Plus e1 e2 => .Plus (e1.rename f) (e2.rename f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.rename (bumpRename f))
  where
    bumpRename : (Fin n -> Fin m) -> Fin (n + 1) -> Fin (m + 1) :=
      fun f i =>
        Fin.cases
          0
          (Fin.succ ∘ f)
          i


def STLC.subst (e : STLC n) (f : Fin n -> STLC m) : STLC m :=
  match e with
  | .Var i => f i
  | .App e1 e2 => .App (e1.subst f) (e2.subst f)
  | .Plus e1 e2 => .Plus (e1.subst f) (e2.subst f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.subst (bumpSubst f)) -- Need to lift f to Fin n + 1 -> STLC m + 1
  where
    bumpSubst : (Fin n -> STLC m) -> (Fin (n + 1) -> STLC (m + 1)) :=
      fun f i =>
        Fin.cases
          (.Var 0)
          (fun j => (f j).rename Fin.succ)
          i

def STLC.subst1 (e : STLC 1) (v : STLC 0) : STLC 0 :=
 e.subst (fun _ => v)


theorem STLC.rename_id (e : STLC n) :
  e.rename (fun i => i) = e := by
    induction e
    simp [rename]
    simp [rename]; grind
    simp [rename]; grind
    simp [rename]
    rename_i ih
    have: forall n, @rename.bumpRename n n (fun (i : Fin n) => i) = fun i => i := by
      intros n
      unfold rename.bumpRename
      funext i
      cases i using Fin.cases <;> simp
    rw [this]
    grind
    simp [rename]

theorem STLC.rename0 (e : STLC 0) :
  e.rename f = e := by
    have: f = fun i => i := by
      funext i
      apply Fin.elim0; assumption
    rw [this]
    simp [STLC.rename_id]


theorem STLC.rename_rename (e : STLC n) (f : Fin n -> Fin m) (g : Fin m -> Fin k) :
  (e.rename f).rename g =
  e.rename (fun x => g (f x)) := by
    revert f g m k
    induction e <;> intros f g
    grind [rename]
    grind [rename]
    grind [rename]
    intros f1 g1
    rename_i ih
    simp [rename, ih]
    unfold rename.bumpRename
    congr
    funext x
    cases x using Fin.cases
    simp
    simp
    grind [rename]


theorem STLC.subst_rename (e : STLC n) (f : Fin n -> Fin m) (g : Fin m -> STLC k) :
  (e.rename f).subst g =
  e.subst (fun x => g (f x)) := by
    revert f g m k
    induction e <;> intros f g
    simp [subst, rename]
    simp [subst, rename]
    grind
    grind [subst,rename]
    simp [subst, rename]
    rename_i ih
    intros f1 g1
    rw [ih]
    congr
    funext x
    unfold subst.bumpSubst
    unfold rename.bumpRename
    simp
    cases x using Fin.cases <;> simp
    simp [subst, rename]

theorem STLC.rename_subst (e : STLC n) (f : Fin n -> STLC m) (g : Fin m -> Fin k) :
  (e.subst f).rename g =
  e.subst (fun i => (f i).rename g) := by
    revert f g m k
    induction e <;> intros f g
    simp [subst]
    grind [subst, rename]
    grind [subst, rename]
    {
      intros f1 g1
      rename_i h
      simp [subst, rename]
      unfold rename.bumpRename
      rw [h]
      congr
      funext x
      cases x using Fin.cases
      simp [subst.bumpSubst, rename]
      simp [subst.bumpSubst]
      repeat rw [STLC.rename_rename]
      congr
    }
    simp [rename, subst]



theorem STLC.subst_subst (e : STLC n) (f : Fin n -> STLC m) (g : Fin m -> STLC k) :
  (e.subst f).subst g =
  e.subst (fun x => (f x).subst g) := by
    revert f g m k
    induction e <;> intros
    simp [subst]
    simp [subst]
    grind
    grind [subst]
    simp [subst]
    unfold subst.bumpSubst
    simp
    rename_i ih _ _ _ _
    rw [ih]; clear ih
    congr
    funext x
    cases x using Fin.cases
    simp [subst]
    simp
    simp [STLC.subst_rename]
    simp [STLC.rename_subst]
    simp [subst]

theorem STLC.subst_id (e : STLC n) :
  e.subst (fun x => .Var x) = e := by
    induction e
    simp [subst]
    simp [subst]; grind
    simp [subst]; grind
    simp [subst]
    have: forall n, @subst.bumpSubst n n (fun x => .Var x) = (fun y => .Var y) := by {
      intros n; unfold subst.bumpSubst
      funext i; cases i using Fin.cases <;> simp [rename]
    }
    rw [this]
    grind
    simp [subst]

theorem STLC.subst0 (e : STLC 0) :
  e.subst f = e := by
    have: f = fun x => .Var x := by
      funext i
      apply Fin.elim0; assumption
    rw [this]
    apply STLC.subst_id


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


inductive Ty where
  | TNat
  | TFun : Ty -> Ty -> Ty

def STLC.isConst (e : STLC i) :=
  match e with
  | .Const _ => True
  | _ => False

def STLC.isAbs (e : STLC i) :=
  match e with
  | .Abs _ => True
  | _ => False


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
    simp [contains]
    simp [STLC.isConst]
    cases e  <;> simp
    intro h; cases h; simp

    simp [contains]
    simp [STLC.isAbs]
    cases e <;> simp
    intros _ h
    cases h
    simp

theorem Ty.contains_value_bigstep (t : Ty) (e : STLC 0) :
  t.contains e ->
  e.bigstep e := by
    induction t
    simp [contains]
    simp [STLC.isConst]
    cases e <;> simp
    constructor
    simp [contains]
    simp [STLC.isAbs]
    cases e <;> simp
    intros
    constructor



def TCtx n := Fin n -> Ty

abbrev Finfun.cons (x : α) (f : Fin n -> α) : Fin (n + 1) -> α :=
  fun i =>
    Fin.cases
      x
      f
      i

def TCtx.cons (t : Ty) (g : TCtx n) : TCtx (n + 1) :=
  fun i =>
    Fin.cases
      t -- 0 :-> t
      g -- S n -> g (n)
      i

inductive has_type : TCtx n -> STLC n -> Ty -> Prop where
  | Var_HasType (i : Fin n) (g : TCtx n) : has_type g (STLC.Var i) (g i)
  | Const_HasType : has_type g (STLC.Const n) .TNat
  | Abs_HasType t (g : TCtx n) : has_type (g.cons t) e res -> has_type g (.Abs e) (.TFun t res)
  | App_HasType (g : TCtx n) : has_type g e1 (.TFun t1 t2) -> has_type g e2 t1 -> has_type g (.App e1 e2) t2
  | Plus_HasType : has_type g e1 .TNat -> has_type g e2 .TNat -> has_type g (.Plus e1 e2) .TNat


def valid (g : TCtx n) (e : STLC n) (t : Ty) :=
  forall (f : Fin n -> STLC 0) v,
    (forall i, (g i).contains (f i)) ->
    (e.subst f).bigstep v ->
    t.contains v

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


theorem has_type.sound (g : TCtx n) (e : STLC n) (t : Ty) :
  has_type g e t ->
  valid g e t := by
    intros h
    induction h with
    | Var_HasType =>
      simp [valid]; intros f v Hf Hv
      simp [STLC.subst] at Hv
      apply Ty.contains_bigstep_contains
      apply Hf
      assumption
    | Const_HasType =>
      simp [valid]
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      cases Hv
      simp [Ty.contains, STLC.isConst]
    | Abs_HasType _ _ _ ih =>
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      cases Hv
      simp [Ty.contains]
      constructor
      {
        simp [STLC.isAbs]
      }
      {
        intros arg Harg v Hv
        cases Hv with
        | Big_App _ _ h1 h2 h3 =>
          cases h1
          simp [STLC.subst1] at h3

          rw [STLC.subst_subst] at h3
          have heq := Ty.contains_value _ _ Harg h2
          subst heq
          clear h2
          unfold valid at ih
          rename_i k _ _ _ _
          apply (ih (Finfun.cons arg f))
          intros i
          cases i using Fin.cases
          simp [TCtx.cons]; assumption
          simp [TCtx.cons]
          grind
          have: Finfun.cons arg f = (fun x => STLC.subst (STLC.subst.bumpSubst f x) (fun _ => arg)) := by
            funext i
            cases i using Fin.cases
            simp [STLC.subst.bumpSubst, STLC.subst]
            simp [STLC.subst.bumpSubst, STLC.subst_rename, STLC.subst0]
          rw [this]
          assumption
      }
    | App_HasType g h1 h2 ih1 ih2 => {
        intros f v Hf Hv
        simp [STLC.subst] at Hv
        cases Hv with
        | Big_App _ _ h3 h4 h5 =>
          rename_i t1 t2 _ _ _
          rename_i k _
          have h6: (Ty.TFun t1 t2).contains (.Abs k) := by
            apply ih1
            apply Hf
            grind
          rename_i e2v
          have h7 : t1.contains e2v := by
            apply ih2
            apply Hf
            apply h4
          simp [Ty.contains] at h6
          obtain ⟨_, h6⟩ := h6
          apply h6
          apply h7
          constructor
          constructor
          apply Ty.contains_value_bigstep
          apply h7
          assumption
    }
    | Plus_HasType h1 h2 ih1 ih2 => {
        intros f v Hf Hv
        simp [STLC.subst] at Hv
        cases Hv
        constructor
    }
