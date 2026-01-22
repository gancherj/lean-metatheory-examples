
inductive STLC' V where
  | Var : V -> STLC' V
  | Lam : (V -> STLC' V) -> STLC' V
  | App : STLC' V -> STLC' V -> STLC' V
  | Const : Nat -> STLC' V
  | Plus : STLC' V -> STLC' V -> STLC' V

def STLC := forall (V : Type), STLC' V

def STLC'.join (e : STLC' (STLC' V)) : STLC' V :=
  match e with
  | Var t => t
  | Lam k => Lam (fun x => (k (.Var x)).join)
  | App e1 e2 => App e1.join e2.join
  | Const i => Const i
  | Plus e1 e2 => Plus e1.join e2.join

def STLC1 := forall V, V -> STLC' V

def STLC1.subst (e : STLC1) (t : STLC) : STLC :=
  fun _ => (e _ (t _)).join

def mkApp (e1 e2 : STLC) : STLC :=
  fun _ => .App (e1 _) (e2 _)

def mkLam (e : STLC1) : STLC :=
  fun _ => .Lam (e _)

def mkConst (i : Nat) : STLC :=
  fun _ => .Const i

def mkPlus (e1 e2 : STLC) : STLC :=
  fun _ => .Plus (e1 _) (e2 _)

inductive STLC.bigstep : STLC -> STLC -> Prop where
  | Big_App : STLC.bigstep (mkApp (mkLam e1) e2) (e1.subst e2)
  | Big_Const : STLC.bigstep (mkConst i) (mkConst i)
  | Big_Abs : STLC.bigstep (mkLam e) (mkLam e)
  | Big_Plus : STLC.bigstep e1 (mkConst i) ->
    STLC.bigstep e2 (mkConst j) ->
    STLC.bigstep (mkPlus e1 e2) (mkConst (i + j))


inductive Ty where
  | TNat
  | TFun : Ty -> Ty -> Ty


inductive has_ty : STLC' Ty -> Ty -> Prop where
  | Var_ty : has_ty (.Var t) t
  | Lam_ty : has_ty (k t1) t2 -> has_ty (.Lam k) (.TFun t1 t2)
  | App_ty : has_ty e1 (.TFun t1 t2) -> has_ty e2 t1 -> has_ty (.App e1 e2) t2
  | Const_ty : has_ty (.Const _) .TNat
  | Plus_ty : has_ty e1 .TNat -> has_ty e2 .TNat -> has_ty (.Plus e1 e2) .TNat

def contains (t : Ty) (e : STLC) : Prop :=
  match t with
  | .TNat => ∃ i, e = mkConst i
  | .TFun t1 t2 =>
    forall arg,
      contains t1 arg ->
      forall res,
        (mkApp e arg).bigstep res ->
          contains t2 res

theorem valid (e : STLC) (t : Ty) :
  has_ty (e Ty) t ->
  contains t e := by
    -- No induction principle for e. Need to axiomitize one (justified by parametricity). See http://adam.chlipala.net/cpdt/html/Cpdt.ProgLang.html
    sorry
