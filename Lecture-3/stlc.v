(** * Stlc: The Simply Typed Lambda Calculus *)

(** The simply typed lambda calculus is a small functional programming
    language built from two ingredients: booleans and functions. A small
    set of inference rules assigns types to terms, and every term has at
    most one type in a given typing context (defined below). A term runs
    one small step at a time. We
    define its syntax, its semantics and its type system in Rocq; in
    [Safety] we tie them together with a machine-checked proof that
    well-typed programs do not go wrong.

    The definitions follow the [Stlc] chapter of _Programming Language
    Foundations_, Volume 2 of B. C. Pierce et al., _Software Foundations_,
    with typing contexts taken from stdpp. *)

From Corelib Require Import ssreflect.
From stdpp Require Import strings gmap relations.

(* ################################################################# *)
(** * Syntax *)

(** On paper, types and terms are given by the grammars

[[
       T ::= Bool | T1 -> T2
       t ::= x | t1 t2 | \x:T. t | true | false | if t1 then t2 else t3
]]

    where [x] ranges over variables. A function [\x:T. t], called an
    _abstraction_, names its argument [x] and gives its type [T]; [t1 t2] applies [t1] to [t2]. We
    turn each grammar into an inductive type with one constructor per
    alternative. *)

Inductive ty : Type :=
  | Bool
  | Arrow (T1 T2 : ty).

Inductive tm : Type :=
  | Var (x : string)
  | App (t1 t2 : tm)
  | Abs (x : string) (T : ty) (t : tm)
  | Tru
  | Fls
  | If (t1 t2 t3 : tm).

(** Variables are strings. Here are some example terms: the identity and
    negation on booleans, and a function that applies its argument
    twice. *)

Definition idB : tm := Abs "x" Bool (Var "x").
Definition notB : tm := Abs "x" Bool (If (Var "x") Fls Tru).
Definition twice : tm :=
  Abs "f" (Arrow Bool Bool)
    (Abs "x" Bool (App (Var "f") (App (Var "f") (Var "x")))).

(** Software Foundations adds notation so that terms can be written as on
    paper; we keep the constructors visible. *)

(* ################################################################# *)
(** * Substitution *)

(** Applying [\x:T. t] to an argument [s] replaces [x] by [s] in [t]. We
    write [[x := s] t] for the result of this substitution, defined by
    recursion on [t]. *)

Fixpoint subst (x : string) (s : tm) (t : tm) : tm :=
  match t with
  | Var y => if bool_decide (x = y) then s else Var y
  | App t1 t2 => App (subst x s t1) (subst x s t2)
  | Abs y T t1 =>
      if bool_decide (x = y) then Abs y T t1
      else Abs y T (subst x s t1)
  | Tru => Tru
  | Fls => Fls
  | If t1 t2 t3 =>
      If (subst x s t1) (subst x s t2) (subst x s t3)
  end.

(** [bool_decide (x = y)] is stdpp's boolean test for the proposition
    [x = y]; it is available for any proposition that stdpp knows how to
    decide, such as equality of strings. Rocq's own [if] works only on
    booleans once SSReflect is loaded, so we use this form rather than
    stdpp's [decide]. The variable and binder cases do more than recurse.

    - A variable is replaced only if it is [x].
    - Under a binder for [x], the inner [x] refers to the new binding, so
      substitution stops.

    Let's check both cases on an example. *)

Compute subst "x" Tru (App (Var "x") (Abs "x" Bool (Var "x"))).
(* ==> App Tru (Abs "x" Bool (Var "x")) : tm *)

(** An occurrence of a variable [y] in a term is _free_ if it is not
    inside a binder [\y], and a term is _closed_ if it has no free
    variables. This definition of substitution is correct when [s] is
    closed. Otherwise substituting under a binder [\y] could capture a
    free [y] of [s]. A step from a closed term (defined below)
    substitutes only a closed value and gives a closed term again, so
    this definition is enough for our purposes. *)

(** **** Exercise: 1 star, standard (subst_by_hand)

    Compute by hand the result of [subst "x" Fls (App (Var "x") (Var "y"))]
    and of [subst "x" Tru (Abs "y" Bool (App (Var "x") (Var "y")))], then
    check your answers with [Compute]. *)

(* FILL IN HERE *)
(** [] *)

(** **** Exercise: 2 stars, standard (free_in)

    Fill in the definition of [free_in x t], which returns [true] when
    [x] occurs free in [t]. Then compute [free_in "x" idB], [free_in "x" notB] and
    [free_in "x" (Abs "y" Bool (Var "x"))]. *)

Fixpoint free_in (x : string) (t : tm) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Compute free_in "x" idB.
Compute free_in "x" notB.
Compute free_in "x" (Abs "y" Bool (Var "x")).

Example test_free_in_1 : free_in "x" idB = false.
(* FILL IN HERE *) Admitted.

Example test_free_in_2 : free_in "x" notB = false.
(* FILL IN HERE *) Admitted.

Example test_free_in_3 : free_in "x" (Abs "y" Bool (Var "x")) = true.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (subst_not_free)

    Prove that substituting for a variable that does not occur free leaves
    the term unchanged. Hint: use structural induction on [t]. *)

Lemma subst_not_free x s t :
  free_in x t = false -> subst x s t = t.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * Small-Step Semantics *)

(** The _values_ are the terms that are final results: functions and the
    two booleans. *)

Inductive value : tm -> Prop :=
  | v_abs x T t : value (Abs x T t)
  | v_tru : value Tru
  | v_fls : value Fls.

(** A term [t] _steps_ to [t'], written [t --> t'], according to the rules
    below. Arguments are reduced to values before the call (call by
    value), left to right, and an [if] reduces its condition first.

[[
                  v value
     ---------------------------------  (app-abs)
       (\x:T. t) v --> [x := v] t

            t1 --> t1'
     ------------------------  (app1)
       t1 t2 --> t1' t2

       v1 value    t2 --> t2'
     --------------------------  (app2)
         v1 t2 --> v1 t2'

     -----------------------------------  (if-true)
       if true then t2 else t3 --> t2

     ------------------------------------  (if-false)
       if false then t2 else t3 --> t3

                      t1 --> t1'
     ---------------------------------------------------  (if)
       if t1 then t2 else t3 --> if t1' then t2 else t3
]]

    As with [lit] and [clause] in [Induction], each rule becomes a
    constructor of an inductive proposition, named after the
    rule: [ST_AppAbs] for app-abs, [ST_IfTru] for if-true, and so on. *)

Inductive step : tm -> tm -> Prop :=
  | ST_AppAbs x T t v :
      value v -> step (App (Abs x T t) v) (subst x v t)
  | ST_App1 t1 t1' t2 :
      step t1 t1' -> step (App t1 t2) (App t1' t2)
  | ST_App2 v1 t2 t2' :
      value v1 -> step t2 t2' -> step (App v1 t2) (App v1 t2')
  | ST_IfTru t2 t3 : step (If Tru t2 t3) t2
  | ST_IfFls t2 t3 : step (If Fls t2 t3) t3
  | ST_If t1 t1' t2 t3 :
      step t1 t1' -> step (If t1 t2 t3) (If t1' t2 t3).

(** A _multistep reduction_ is a sequence of zero or more steps. We
    define it with stdpp's reflexive-transitive closure [rtc R] of a
    relation [R], which has constructors [rtc_refl : rtc R x x] and
    [rtc_l : R x y -> rtc R y z -> rtc R x z]. *)

Definition multistep : tm -> tm -> Prop := rtc step.

Example multistep_notB : multistep (App notB Tru) Fls.
Proof.
  apply: rtc_l. { apply: ST_AppAbs. exact: v_tru. }
  apply: rtc_l. { exact: ST_IfTru. }
  exact: rtc_refl.
Qed.

(** [apply: rtc_l] leaves two goals, the first step and the rest of the
    reduction; the braces focus on the first. Rocq infers the
    intermediate term [If Tru Fls Tru] from the step rule. *)

(** **** Exercise: 2 stars, standard (twice_notB_Tru)

    Write out the multistep reduction of [App twice notB] applied to [Tru]
    to a value, step by step. Check your answer with a Rocq proof. *)

(* FILL IN HERE *)

Example twice_notB_Tru : multistep (App (App twice notB) Tru) Tru.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (value_no_step)

    Prove that a value does not step. Hint: use case analysis on
    [value v] and on any purported step. *)

Lemma value_no_step v : value v -> ~ exists v', step v v'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (step_deterministic)

    Prove that [step] is deterministic. Hint: use induction on the
    derivation of [step t t1], generalising over [t2], with [inversion] on
    [step t t2], and [value_no_step] for the cases where one side is a
    value. *)

Theorem step_deterministic t t1 t2 :
  step t t1 -> step t t2 -> t1 = t2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * The Typing Relation *)

(** A term with free variables can be typed only once the types of those
    variables are known. A _context_ [Γ] is a finite map from variables to
    types, and the judgement [Γ |- t : T] says that [t] has type [T] when
    its free variables have the types given by [Γ]. We write [Γ, x:T] for
    [Γ] updated to map [x] to [T], overriding any earlier type for [x].
    The rules are:

[[
        Γ(x) = T
     --------------  (t-var)
       Γ |- x : T

           Γ, x:T1 |- t : T2
     -----------------------------  (t-abs)
       Γ |- \x:T1. t : T1 -> T2

       Γ |- t1 : T1 -> T2    Γ |- t2 : T1
     -------------------------------------  (t-app)
               Γ |- t1 t2 : T2

     --------------------  (t-true)
       Γ |- true : Bool

     ---------------------  (t-false)
       Γ |- false : Bool

       Γ |- t1 : Bool    Γ |- t2 : T    Γ |- t3 : T
     -----------------------------------------------  (t-if)
            Γ |- if t1 then t2 else t3 : T
]]

    For contexts we use stdpp's finite maps [gmap string ty]. In stdpp
    notation, [∅] is the empty map, [<[x := T]> Γ] is [Γ, x:T], and
    [Γ !! x] looks up [x] and returns an [option ty], either [Some T] or
    [None]. *)

Definition context := gmap string ty.

Inductive has_type : context -> tm -> ty -> Prop :=
  | T_Var Γ x T :
      Γ !! x = Some T -> has_type Γ (Var x) T
  | T_Abs Γ x T1 T2 t :
      has_type (<[x := T1]> Γ) t T2 ->
      has_type Γ (Abs x T1 t) (Arrow T1 T2)
  | T_App Γ t1 t2 T1 T2 :
      has_type Γ t1 (Arrow T1 T2) -> has_type Γ t2 T1 ->
      has_type Γ (App t1 t2) T2
  | T_Tru Γ : has_type Γ Tru Bool
  | T_Fls Γ : has_type Γ Fls Bool
  | T_If Γ t1 t2 t3 T :
      has_type Γ t1 Bool -> has_type Γ t2 T ->
      has_type Γ t3 T -> has_type Γ (If t1 t2 t3) T.

(** We build a typing derivation by applying rules from the conclusion
    upwards, as for [clause_example] in [Induction]. The leaves are
    lookups in the context, which we prove with two stdpp lemmas:
    [lookup_insert_eq] states [<[x := T]> Γ !! x = Some T], and
    [lookup_insert_ne] states that [<[x := T]> Γ !! y = Γ !! y] when
    [x <> y]. *)

Example idB_typed : has_type ∅ idB (Arrow Bool Bool).
Proof.
  apply: T_Abs. apply: T_Var.
  by rewrite lookup_insert_eq.
Qed.

Example notB_typed : has_type ∅ notB (Arrow Bool Bool).
(* FILL IN HERE *) Admitted.

(** In the next exercise, [f] is looked up in
    [<["x" := Bool]> (<["f" := Arrow Bool Bool]> ∅)]. The lookup passes
    over [x], then finds [f]:

[[
  - apply: T_Var.
    by rewrite lookup_insert_ne // lookup_insert_eq.
]]

    [lookup_insert_ne] has the side condition ["x" <> "f"], which [//]
    discharges by computation. *)

(** **** Exercise: 2 stars, standard (twice_typed)

    Prove that [twice] has type
    [Arrow (Arrow Bool Bool) (Arrow Bool Bool)] in the empty context. *)

Example twice_typed :
  has_type ∅ twice (Arrow (Arrow Bool Bool) (Arrow Bool Bool)).
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (self_app_untyped)

    Prove that the self-application [\x:T. x x] has no type in the empty
    context, for any [T]. Hint: use [inversion] on the typing derivation
    until you reach a type [T1] with [T1 = Arrow T1 T2], and show by
    induction on types that no such [T1] exists (lemma [arrow_neq]). *)

Lemma arrow_neq (T T2 : ty) : T <> Arrow T T2.
Proof.
  (* FILL IN HERE *) Admitted.

Example self_app_untyped T U : ~ has_type ∅ (Abs "x" T (App (Var "x") (Var "x"))) U.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (type_uniqueness)

    Prove that types are unique: if [has_type Γ t T] and [has_type Γ t T'],
    then [T = T']. *)

Theorem type_uniqueness Γ t T T' :
  has_type Γ t T -> has_type Γ t T' -> T = T'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (arrow_arrow_bool)

    Fill in the definition of [applyTru] with a term of type
    [Arrow (Arrow Bool Bool) Bool], and prove that it has that type in the
    empty context. *)

Definition applyTru : tm
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example applyTru_typed : has_type ∅ applyTru (Arrow (Arrow Bool Bool) Bool).
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (typed_closed)

    Prove that if [has_type ∅ t T] then [t] is closed, that is,
    [free_in x t = false] for every [x]. Hint: the induction needs a
    general context, so before [typed_closed] prove [typed_not_free],
    which says that a variable that the context does not mention is not
    free in a typed term. *)

Lemma typed_not_free Γ t T x :
  has_type Γ t T -> Γ !! x = None -> free_in x t = false.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem typed_closed t T :
  has_type ∅ t T -> forall x, free_in x t = false.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (compose)

    Fill in the definition of the composition [compose] so that, for
    every closed [f] and [g] of type [Arrow Bool Bool],
    [App (App compose f) g] has type [Arrow Bool Bool]. When [f], [g] and
    [b] are values, [App (App (App compose f) g) b] should have a
    multistep reduction to [App f (App g b)]. Prove both claims. Hint: for
    the second, use [typed_closed] and [subst_not_free]; [f] and [g] are
    closed, so substitution leaves them unchanged. (If [f] is not a value,
    [App compose f] steps inside [f] first and the second claim
    fails.) *)

Definition compose : tm
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Lemma compose_typed f g :
  has_type ∅ f (Arrow Bool Bool) -> has_type ∅ g (Arrow Bool Bool) ->
  has_type ∅ (App (App compose f) g) (Arrow Bool Bool).
Proof.
  (* FILL IN HERE *) Admitted.

Lemma compose_reduces f g b :
  has_type ∅ f (Arrow Bool Bool) -> has_type ∅ g (Arrow Bool Bool) ->
  value f -> value g -> value b ->
  multistep (App (App (App compose f) g) b) (App f (App g b)).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)
