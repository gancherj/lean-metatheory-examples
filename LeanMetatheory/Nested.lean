
abbrev Extend G := Option G

inductive STLC : Type -> Type 1 where
  | Var : G -> STLC G
  | Abs : STLC (Extend G) -> STLC G
  | App : STLC G -> STLC G -> STLC G
  | Const : Nat -> STLC G
  | Plus : STLC G -> STLC G -> STLC G


@[grind]
def STLC.rename (e : STLC G) (f : G -> G') : STLC G' :=
  match e with
  | .Var i => .Var (f i)
  | .App e1 e2 => .App (e1.rename f) (e2.rename f)
  | .Plus e1 e2 => .Plus (e1.rename f) (e2.rename f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.rename (Option.map f))



abbrev extendSubst (f : G -> STLC G') : Extend G -> STLC (Extend G') :=
  fun i =>
  match i with
  | none => .Var none
  | some x => (f x).rename some

@[grind]
def STLC.subst (e : STLC G) (f : G -> STLC G') : STLC G' :=
  match e with
  | .Var i => (f i)
  | .App e1 e2 => .App (e1.subst f) (e2.subst f)
  | .Plus e1 e2 => .Plus (e1.subst f) (e2.subst f)
  | .Const i => .Const i
  | .Abs k => .Abs (k.subst (extendSubst f))

@[simp, grind =]
theorem STLC.rename_id (e : STLC G) :
  e.rename id = e := by
    induction e <;> grind

@[simp, grind .]
theorem extendSubst_id G :
  extendSubst (fun (x : G) => .Var x) = (.Var) := by
    unfold extendSubst
    funext i
    simp
    cases i
    simp
    simp
    simp [STLC.rename]



@[simp]
theorem STLC.rename0 (e : STLC Empty) :
  e.rename f = e := by
    have: f = id := by
      funext i
      cases i
    grind

grind_pattern Option.map_comp_map => Option.map (g ∘ f)

@[simp, grind =]
theorem STLC.rename_rename (e : STLC G) (f :  G ->  G') (g :  G' ->  G'') :
  (e.rename f).rename g =
  e.rename (g ∘ f) := by
    revert G' G''
    induction e <;> grind

@[simp, grind =]
theorem STLC.subst_rename (e : STLC G) (f :  G ->  G') (g :  G' -> STLC G'') :
  (e.rename f).subst g =
  e.subst (fun x => g (f x)) := by
    revert G' G''
    induction e <;> grind


@[simp, grind =]
theorem STLC.rename_subst (e : STLC G) (f :  G -> STLC G') (g :  G' ->  G'') :
  (e.subst f).rename g =
  e.subst (fun i => (f i).rename g) := by
    revert G' G''
    induction e with
    | Var _ => grind
    | App e1 e2 ih1 ih2 =>
      grind
    | Plus e1 e2 ih1 ih2 =>
      grind
    | Const _ => grind
    | Abs k ih
    intros G' G'' f g
    simp [subst, rename]
    simp [ih]
    congr
    funext i
    simp [extendSubst]
    cases i
    simp [rename]
    simp
    have : Option.map g ∘ some = some ∘ g := by
      grind
    rw [this]





@[simp]
theorem STLC.subst_subst (e : STLC G) (f :  G -> STLC G') (g :  G' -> STLC G'') :
  (e.subst f).subst g =
  e.subst (fun x => (f x).subst g) := by
    revert G' G''
    induction e <;> grind


@[simp]
theorem STLC.subst_id (e : STLC G) :
  e.subst (fun x => .Var x) = e := by
    induction e <;> grind


@[simp]
theorem STLC.subst0 (e : STLC Empty) :
  e.subst f = e := by
    have: f = .Var := by
      funext i; cases i
    subst this
    rw [STLC.subst_id]

abbrev STLC.subst1 (e : STLC (Extend Empty)) (v : STLC Empty) :=
  e.subst (fun _ => v)

@[grind]
inductive STLC.bigstep : STLC Empty -> STLC Empty -> Prop where
  | Big_Const : (STLC.Const i).bigstep (.Const i)
  | Big_Abs : (STLC.Abs k).bigstep (.Abs k)
  | Big_Plus (e1 : STLC Empty) (e2 : STLC Empty) :
    STLC.bigstep e1 (STLC.Const i) ->
    STLC.bigstep e2 (.Const j) ->
    STLC.bigstep
      (.Plus e1 e2)
      (.Const (i + j))
  | Big_App (e1 : STLC Empty) (e2 : STLC Empty) k v :
    STLC.bigstep e1 (.Abs k) ->
    STLC.bigstep e2 v ->
    STLC.bigstep (k.subst1 v) res ->
    STLC.bigstep (.App e1 e2) res

@[grind]
inductive Ty where
  | TNat
  | TFun : Ty -> Ty -> Ty

inductive STLC.isConst : STLC G -> Prop where
  | IsConst : STLC.isConst (STLC.Const j)

inductive STLC.isAbs : STLC G -> Prop where
  | IsConst : STLC.isAbs (STLC.Abs j)


@[simp]
def Ty.contains (t : Ty) (e : STLC Empty) :=
  match t with
  | TNat => e.isConst
  | TFun t1 t2 =>
    e.isAbs ∧
    forall arg,
      t1.contains arg ->
      forall v,
        (STLC.App e arg).bigstep v ->
        t2.contains v

theorem bigstep_bigstep (e : STLC Empty) :
  e.bigstep v ->
  v.bigstep v := by
    intros h
    induction h <;> grind


@[simp]
def TCtx G := G -> Ty

abbrev Gfun.cons (x : A) (f : G -> A) : Extend G -> A :=
  fun i =>
    match i with
    | none => x
    | some i => f i

@[simp]
abbrev TCtx.cons (t : Ty) (g : TCtx G) : TCtx (Extend G) :=
  Gfun.cons t g

inductive has_type : TCtx n -> STLC n -> Ty -> Prop where
  | Var_HasType (i : n) (g : TCtx n) : has_type g (STLC.Var i) (g i)
  | Const_HasType : has_type g (STLC.Const n) .TNat
  | Abs_HasType t (g : TCtx n) : has_type (g.cons t) e res -> has_type g (.Abs e) (.TFun t res)
  | App_HasType (g : TCtx n) : has_type g e1 (.TFun t1 t2) -> has_type g e2 t1 -> has_type g (.App e1 e2) t2
  | Plus_HasType : has_type g e1 .TNat -> has_type g e2 .TNat -> has_type g (.Plus e1 e2) .TNat


@[simp]
def valid (g : TCtx n) (e : STLC n) (t : Ty) :=
  forall (f : n -> STLC Empty) v,
    (forall i, (g i).contains (f i)) ->
    (e.subst f).bigstep v ->
    t.contains v

theorem Ty.contains_bigstep_eq (t : Ty) v v' :
  t.contains v ->
  v.bigstep v' ->
  v = v' := by
    revert v v'
    induction t with
    | TNat =>
      intros g1 g2 h1 h2
      cases h1
      cases h2
      simp
    | TFun t1 t2 ih1 ih2 =>
      intros e1 e2 h1 h2
      simp at *
      obtain ⟨h, _⟩ := h1
      cases h
      cases h2
      constructor


theorem bigstep_ext (e1 : STLC Empty) e2 v :
  e1.bigstep v ->
  e1 = e2 ->
  e2.bigstep v := by
    grind

grind_pattern bigstep_ext => e1.bigstep v, e2.bigstep v

theorem subst_ext (e : STLC (Extend G)) (f g : (Extend G) -> STLC G') :
  f none = g none ->
  (forall (i : G), f (some i) = g (some i)) ->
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
    | Var_HasType =>
      unfold valid
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      grind [Ty.contains_bigstep_eq]
    | Const_HasType =>
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      cases Hv
      simp
      constructor
    | Plus_HasType =>
      intros f v Hf Hv
      simp [STLC.subst] at Hv
      cases Hv
      constructor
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
      simp [STLC.subst] at Hv
      cases Hv
      constructor
      intros arg Harg v1 Hv1
      cases Hv1 with
      | Big_App f arg k v h3 h4 h5  =>
        apply (ih (Gfun.cons arg f))
        grind
        cases Hv
        cases h3
        apply bigstep_ext
        apply h5
        simp
        congr
        funext i; cases i
        simp [extendSubst]
        unfold STLC.subst
        unfold Gfun.cons
        simp
        symm
        apply Ty.contains_bigstep_eq
        apply Harg
        assumption
        simp [extendSubst]
