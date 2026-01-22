import LeanMetatheory.DeBruijnExplicit

abbrev Check := Except String


@[simp]
def Ty.interp (t : Ty) :=
  match t with
  | TNat => Nat
  | TFun t1 t2 => t1.interp -> t2.interp

def TCtx.interp (t : TCtx g) := (p : Pos g) -> (t p).interp

def interp_cons (G : TCtx g) (t : Ty) (f : G.interp) (x : t.interp) : (TCtx.cons t G).interp := by
  simp [TCtx.interp]
  intros i
  cases i with
  | Z => simp [Posfun.cons]; exact x
  | S j => simp [Posfun.cons]; exact (f j)

def STLC.infer (e : STLC G) (ctx : TCtx G) : Check ((t : Ty) × (ctx.interp -> t.interp)) :=
   match e with
   | Var i => return ⟨ctx i, fun f => f i⟩
   | Const n => return ⟨.TNat, fun _ => n ⟩
   | Plus e1 e2 => do
    let ⟨t1, f1⟩ <- e1.infer ctx
    let ⟨t2, f2⟩ <- e2.infer ctx
    match t1, t2 with
    | .TNat, .TNat => return ⟨.TNat, fun interp => by
      unfold Ty.interp at *
      exact f1 interp + f2 interp⟩
    | _, _ => throw s!"Type error"
   | Abs ann k =>
    match ann with
    | none => throw s!"Cannot synthesize (could fix later)"
    | some t1 => do
      let ⟨t2, f⟩ <- k.infer (TCtx.cons t1 ctx)
      let f2 : ctx.interp -> (Ty.TFun t1 t2).interp :=
        fun interp =>
          fun x =>
            f (interp_cons ctx t1 interp x)
      return ⟨.TFun t1 t2, f2⟩
   | App e1 e2 => do
      let ⟨t1, f1⟩ <- e1.infer ctx
      let ⟨t2, f2⟩ <- e2.infer ctx
      match t1 with
      | .TFun targ tres =>
        if h : targ = t2 then
          return ⟨tres, by
            unfold Ty.interp at f1
            subst h
            exact fun interp => f1 interp (f2 interp)
          ⟩
        else throw s!"Type error"
      | _ => throw s!"Type error"


theorem STLC.infer_sound (e : STLC G) (ctx : TCtx G) :
  match e.infer ctx with
  | .ok ⟨t, _⟩ => has_type ctx e t
  | _ => True := by
    revert ctx
    induction e with
    | Var i =>
      intros ctx
      simp [STLC.infer, pure, Except.pure]
      constructor
    | App e1 e2 ih1 ih2 =>
      intros ctx
      simp [STLC.infer, bind, Except.bind]
      specialize (ih1 ctx)
      specialize (ih2 ctx)
      cases h1 : e1.infer ctx
      simp
      cases h2 : e2.infer ctx
      simp
      simp
      rename_i r1 r2
      obtain ⟨r1, f1⟩ := r1
      obtain ⟨r2, f2⟩ := r2
      simp
      cases r1
      simp
      simp
      rename_i targ tres
      by_cases h : targ = r2
      simp [h]
      simp [pure, Except.pure]
      constructor
      simp [h1] at ih1
      apply ih1
      simp [h2] at ih2
      subst h
      assumption
      simp [h]
    | Abs _ k ih  =>
      intros ctx
      simp [STLC.infer]
      rename_i ann
      cases ann
      simp
      simp
      simp [Functor.map, Except.map]
      rename_i t
      specialize (ih (TCtx.cons t ctx))
      cases h : k.infer (TCtx.cons t ctx)
      simp
      simp
      constructor
      simp [h] at ih
      assumption
    | Const i =>
      intros ctx
      simp [STLC.infer, pure, Except.pure]
      constructor
    | Plus e1 e2 ih1 ih2 =>
      intros ctx
      specialize (ih1 ctx)
      specialize (ih2 ctx)
      simp [STLC.infer, bind, Except.bind]
      cases h1 : e1.infer ctx <;> simp
      cases h2 : e2.infer ctx <;> simp
      rename_i r1 r2
      obtain ⟨r1, f1⟩ := r1
      obtain ⟨r2, f2⟩ := r2
      simp
      cases r1
      cases r2
      simp [pure, Except.pure]
      constructor
      simp [h1] at ih1
      assumption
      simp [h2] at ih2
      assumption
      simp
      simp
