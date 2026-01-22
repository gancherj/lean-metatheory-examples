import LeanMetatheory.DeBruijnExplicit

abbrev Check := Except String

def STLC.tc (e : STLC G) (ctx : Pos G -> Ty) (exp : Option Ty) : Check Ty :=
  match e with
  | Var i =>
    match exp with
    | none => return ctx i
    | some t => if ctx i = t then return t else throw s!"Error: expected {repr t}, got {repr $ ctx i}"
  | Const _ =>
    match exp with
    | none => return .TNat
    | some t => if t = .TNat then return .TNat else throw s!"Error: expected {repr Ty.TNat}, got {repr t}"
  | Abs ann k =>
    match ann with
    | none =>
      match exp with
      | none => throw s!"Need type of binder here "
      | some (.TFun t1 t2) => do
        let _ <- k.tc (Posfun.cons t1 ctx) (some t2)
        return .TFun t1 t2
      | some t => throw s!"Type {repr t} is not a function"
    | some targ =>
      match exp with
      | none => do
        let t2 <- k.tc (Posfun.cons targ ctx) none
        return .TFun targ t2
      | some (.TFun t1 t2) =>
        if targ = t1 then do
          let _ <- k.tc (Posfun.cons targ ctx) (some t2)
          return .TFun targ t2
        else throw s!"Expected a function with {repr t1} as an argument"
      | some t => throw s!"Type {repr t} is not a function"
  | App e1 e2 =>
    match exp with
    | none => do
      let t1 <- e1.tc ctx none
      match t1 with
      | .TFun t1 t2 => do
        let _ <- e2.tc ctx (some t1)
        return t2
      | _ => throw s!"Type {repr t1} is not a function"
    | some t2 => do
      let t1 <- e2.tc ctx none
      let _ <- e1.tc ctx (some $ .TFun t1 t2)
      return t2
  | Plus e1 e2 => do
    match exp with
    | none => do
      let _ <- e1.tc ctx (some .TNat)
      let _ <- e2.tc ctx (some .TNat)
      return .TNat
    | some .TNat => do
      let _ <- e1.tc ctx (some .TNat)
      let _ <- e2.tc ctx (some .TNat)
      return .TNat
    | some t => throw s!"Not a number: {repr t}"

theorem Except.toOption_bind (c : Except String α) (k : α -> Except String β) :
  Except.toOption (c.bind k) =
    match c.toOption with
    | none => none
    | some x => (k x).toOption := by
      simp [Except.toOption]
      simp [Except.bind]
      cases c <;> simp

theorem STLC.tc_sound (e : STLC G) (ctx : Pos G -> Ty) (exp : Option Ty)  :
  match   e.tc ctx exp with
  | .error _ => True
  | .ok t =>
    (match exp with
    | none => has_type ctx e t
    | some t2 => t = t2 /\ has_type ctx e t
    ) := by
    revert exp ctx
    induction e with
    | Var x =>
      intros ctx exp
      simp [STLC.tc]
      cases exp
      simp
      simp [pure, Except.pure]
      constructor
      simp
      rename_i v
      by_cases h : (ctx x = v)
      simp [h, pure, Except.pure]
      subst h
      constructor
      simp [h]
    | App e1 e2 ih1 ih2 =>
      intros ctx exp
      simp [STLC.tc]
      cases exp
      {
      simp
      simp [bind]
      simp [Except.bind]
      cases h : e1.tc ctx none
      simp
      simp
      rename_i tres
      cases tres
      simp
      simp
      rename_i t2 _
      cases h2 : e2.tc ctx (some t2)
      simp [Functor.map, Except.map]
      simp [Functor.map, Except.map]
      constructor
      specialize (ih1 ctx none)
      simp [h] at ih1
      apply ih1
      specialize (ih2 ctx (some t2))
      simp [h2] at ih2
      grind
      }
      {
        simp [bind, Except.bind]
        specialize (ih2 ctx none)
        cases h2 : (e2.tc ctx none)
        simp
        rw [h2] at ih2
        simp at *
        simp [Functor.map, Except.map]
        rename_i t1 t2
        specialize (ih1 ctx (some (.TFun t2 t1)))
        cases h1 : (e1.tc ctx (some (.TFun t2 t1)))
        simp
        simp
        simp [h1] at ih1
        obtain ⟨h, ih1⟩ := ih1
        constructor
        rw [h] at ih1
        apply ih1
        assumption
      }
    | Abs ot k ih =>
      intros ctx exp
      simp [STLC.tc]
      cases h1 : ot
      simp
      cases h2 : exp
      simp
      rename_i t
      cases h3 : t
      simp
      simp
      rename_i t1 t2
      specialize (ih (Posfun.cons t1 ctx) (some t2))
      cases h3 : k.tc (Posfun.cons t1 ctx) (some t2)
      simp [Functor.map, Except.map]
      simp [Functor.map, Except.map]
      constructor
      simp [h3] at ih
      grind
      simp
      cases h2 : exp
      simp
      rename_i t
      cases h3 : k.tc (Posfun.cons t ctx) none
      simp [Functor.map, Except.map]
      simp [Functor.map, Except.map]
      constructor
      grind
      rename_i t
      cases ht : t
      simp
      simp
      rename_i t1 t2 v
      by_cases h : t1 = t2
      simp [h]
      cases h3 : k.tc (Posfun.cons t2 ctx) (some v)
      simp [Functor.map, Except.map]
      simp [Functor.map, Except.map]
      specialize (ih (Posfun.cons t2 ctx) (some v))
      simp [h3] at ih
      constructor
      obtain ⟨h1, h2⟩ := ih
      grind
      simp [h]
    | Const i =>
      intros ctx exp
      simp [STLC.tc]
      cases exp
      simp
      simp [pure, Except.pure]
      constructor
      simp
      rename_i t
      by_cases h : t = Ty.TNat
      simp [h, pure, Except.pure]
      constructor
      simp [h]
    | Plus e1 e2 ih1 ih2 =>
      intros ctx exp
      simp [STLC.tc]
      cases exp
      simp
      specialize (ih1 ctx (some .TNat))
      specialize (ih2 ctx (some .TNat))
      simp [bind, Except.bind]
      cases h1 : e1.tc ctx (some .TNat)
      simp
      simp
      cases h2 : e2.tc ctx (some .TNat)
      simp [Functor.map, Except.map]
      simp [Functor.map, Except.map]
      constructor
      simp [h1] at ih1
      grind
      simp [h2] at ih2
      grind
      rename_i t
      cases t
      simp [bind, Except.bind]
      cases h1 : e1.tc ctx (some .TNat)
      simp
      simp
      simp [Functor.map, Except.map]
      cases h2 : e2.tc ctx (some .TNat)
      simp
      simp
      specialize (ih1 ctx (some .TNat))
      specialize (ih2 ctx (some .TNat))
      constructor
      simp [h1] at ih1
      grind
      simp [h2] at ih2
      grind
      simp
