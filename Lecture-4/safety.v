(** * Safety: Progress, Preservation and Type Safety *)

(** A closed term is _stuck_ if it is not a value and cannot take a step.
    For example, [App Tru Fls] applies a boolean as if it were a function,
    and no rule lets it step. Stuck terms are run-time errors. We prove
    that a well-typed closed term never reaches a stuck term, using two
    theorems.

    - _Progress_: a closed well-typed term is a value or can take a step.
    - _Preservation_: if a closed term of type [T] takes a step, the result
      also has type [T].

    Along a multistep reduction, preservation keeps every term well typed, and
    progress then says that none of them is stuck. The proofs follow
    [StlcProp] in _Programming Language Foundations_, and we use the
    definitions and lemmas of [Stlc]. *)

From Corelib Require Import ssreflect.
From stdpp Require Import strings gmap relations.
From RR Require Import stlc.

(* ################################################################# *)
(** * Canonical Forms *)

(** The type of a closed value determines its form. A value of type
    [Bool] is [Tru] or [Fls], and a value of function type is an
    abstraction. *)

Lemma canonical_bool t :
  has_type ∅ t Bool -> value t -> t = Tru \/ t = Fls.
Proof.
  move=> Ht Hv.
  case: Hv Ht => [x T u | | ] Ht.
  - inversion Ht.
  - by left.
  - by right.
Qed.

(** In [canonical_bool], [case: Hv Ht] does case analysis on the
    derivation of [value t], one case per constructor of [value]. It also
    replaces [t] by the corresponding value in [Ht], which is first put
    back into the goal so that it gets rewritten too. In the first case
    [Ht] claims that an abstraction has type [Bool]; no typing rule
    concludes that, so [inversion Ht] closes the goal. In the other two
    cases we choose a side of the disjunction with [left] or [right].

    The lemma for function types, [canonical_arrow], has the same
    structure. Here [inversion]
    closes the two boolean cases and, in the abstraction case, gives the
    equation [T = T1], which [subst] uses to replace [T]. The [exists]
    tactic supplies the witnesses of an existential goal; here
    [exists x, u] gives [x] and [u]. *)

Lemma canonical_arrow t T1 T2 :
  has_type ∅ t (Arrow T1 T2) -> value t ->
  exists x u, t = Abs x T1 u.
Proof.
  (* FILL IN HERE *) Admitted.

(* ################################################################# *)
(** * Progress *)

(** We prove progress by induction on the typing derivation. The
    derivation has context [∅], but its sub-derivations have other
    contexts (the premise of [T_Abs] has a larger one), so the induction
    hypotheses must hold for an arbitrary context. Running [elim: Ht]
    directly replaces [∅] by an arbitrary context and forgets that it was
    empty, which leaves the [T_Var] case unprovable. The [remember] tactic
    avoids this: [remember ∅ as Γ eqn:E] replaces [∅] by a variable [Γ]
    and adds the equation [E : Γ = ∅]. We then run [elim: Ht E], so each
    case may use [E]. The pattern after [elim] names the six cases in the order of the
    typing rules; [_] discards a hypothesis that the case does not need,
    and [{t T Γ}] clears the original variables, which the cases rebind.

    - [T_Var]: a variable has no type in the empty context, so this case
      is impossible. Rewriting with [E] and stdpp's [lookup_empty] turns
      the lookup hypothesis into [None = Some T].
    - [T_Abs], [T_Tru], [T_Fls]: the term is a value.
    - [T_App]: an application [App t1 t2] always steps. Each induction
      hypothesis says that a subterm is a value or steps. If [t1] steps,
      rule [ST_App1] applies; if [t1] is a value and [t2] steps, [ST_App2]
      applies; if both are values, [t1] is an abstraction by
      [canonical_arrow], and [ST_AppAbs] applies. The induction hypotheses
      have the premise [∅ = ∅], supplied by [eq_refl]. The intro pattern
      [[Hv1 | [t1' Hs1]]] splits the disjunction and, in the second case,
      unpacks the existential into its witness and its proof.
    - [T_If]: like the case for application, with [canonical_bool] in
      place of [canonical_arrow]. *)

(** **** Exercise: 2 stars, standard (progress_if)

    Prove [progress], following the plan above. Hint: start with the [T_Var],
    [T_Abs] and [T_App] cases; [T_Tru] and [T_Fls] are like [T_Abs],
    and [T_If] is like [T_App]. *)

Theorem progress t T :
  has_type ∅ t T -> value t \/ exists t', step t t'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (three_steps)

    Define [three_steps] as a closed, well-typed term of type [Bool] that
    takes at least three steps to reach the value [Tru]. Prove that it
    has type [Bool], and write out the step sequence by hand as a proof
    of [multistep], with one [rtc_l] per step as in [multistep_notB]. *)

Definition three_steps : tm
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example three_steps_typed : has_type ∅ three_steps Bool.
(* FILL IN HERE *) Admitted.

Example three_steps_reduces : multistep three_steps Tru.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (progress_bool)

    Prove that a closed well-typed term of type [Bool] is [Tru], is
    [Fls], or takes a step. Hint: derive it from [progress] and
    [canonical_bool]. *)

Lemma progress_bool t :
  has_type ∅ t Bool -> t = Tru \/ t = Fls \/ exists t', step t t'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * Preservation *)

(** The step that needs work is [ST_AppAbs], which replaces
    [App (Abs x T1 t) v] by [subst x v t]. The body [t] is typed in the
    context [<[x := T1]> ∅] and the argument [v] in [∅]; we need that
    substituting [v] for [x] gives a term typed in [∅]. The proof of this
    substitution lemma passes under binders, where the context grows, so
    we state it for an arbitrary context [Γ]. It also places [v], typed
    in the empty context, at a position typed in [Γ]. For this we need
    weakening. *)

(* ================================================================= *)
(** ** Weakening *)

(** A term typed in a context remains typed in any larger context. In
    stdpp, [Γ ⊆ Γ'] says that every binding of [Γ] is in [Γ']. *)

Lemma weakening Γ Γ' t T :
  Γ ⊆ Γ' -> has_type Γ t T -> has_type Γ' t T.
Proof.
  (* FILL IN HERE *) Admitted.

(** As for [eval_nnf_pol] in [Induction], we generalise the larger
    context [Γ'] before the induction, because in the [T_Abs] case the
    induction hypothesis is used with [<[x := T1]> Γ']. The stdpp lemmas
    [lookup_weaken] and [insert_mono] say that lookup and insertion
    respect [⊆]. The notation [[exact: IH1 | exact: IH2]] applies one
    tactic to each of the goals produced by [apply: T_App].

    Since the empty map is contained in every map
    ([map_empty_subseteq]), a closed term typed in the empty context is
    typed in every context. *)

Lemma weakening_empty Γ t T : has_type ∅ t T -> has_type Γ t T.
Proof.
  (* FILL IN HERE *) Admitted.

(* ================================================================= *)
(** ** The Substitution Lemma *)

(** We prove the substitution lemma by induction on the term [t],
    generalising [Γ] and [T], with [inversion] on the typing derivation
    in each case. The two cases
    that involve variables split on whether the variable is [x]. The
    stdpp lemma [bool_decide_reflect] relates the test
    [bool_decide (x = y)] to the proposition [x = y]: case analysis on it
    gives one case where the test is [true] and [x = y] holds, and one
    where it is [false] and [x <> y] holds.

    - [t = Var y]. If [y = x], the hypothesis
      [has_type (<[x := U]> Γ) (Var x) T] gives [T = U] and the term
      becomes [v], typed by [weakening_empty]. Otherwise the term is
      unchanged and its type is looked up past the binding of [x]
      ([lookup_insert_ne]).
    - [t = Abs y S t1]. If [y = x], substitution stops, and the inner
      binding of [x] hides the outer one: [insert_insert_eq] states
      [<[x := S]> (<[x := U]> Γ) = <[x := S]> Γ]. Otherwise the two
      bindings commute ([insert_insert_ne]), and the induction hypothesis
      applies with context [<[y := S]> Γ].

    In the variable case, [case: Hy => <-] takes apart the equation
    [Some U = Some T] and rewrites with [U = T]. *)

Lemma subst_preserves_typing Γ x U t v T :
  has_type (<[x := U]> Γ) t T ->
  has_type ∅ v U ->
  has_type Γ (subst x v t) T.
Proof.
  (* FILL IN HERE *) Admitted.

(* ================================================================= *)
(** ** The Preservation Theorem *)

(** We prove preservation by induction on the typing derivation,
    remembering the context as in [progress] and generalising [t'], and
    then use [inversion] on the step. Each congruence rule ([ST_App1], [ST_App2],
    [ST_If]) is handled by an induction hypothesis, [ST_IfTru] and
    [ST_IfFls] by the typing of the branches, and [ST_AppAbs] by
    inverting the typing of the abstraction and applying the substitution
    lemma. *)

Theorem preservation t t' T :
  has_type ∅ t T -> step t t' -> has_type ∅ t' T.
Proof.
  (* FILL IN HERE *) Admitted.

(* ################################################################# *)
(** * Type Safety *)

(** We define [stuck] as at the start of this chapter. Type safety
    says that no multistep reduction from a closed well-typed term
    reaches a stuck term. *)

Definition stuck (t : tm) : Prop :=
  ~ value t /\ ~ exists t', step t t'.

Theorem type_safety t t' T :
  has_type ∅ t T -> multistep t t' -> ~ stuck t'.
Proof.
  (* FILL IN HERE *) Admitted.

(** We prove [type_safety] by induction on the multistep reduction. If
    it has no steps, [progress] contradicts stuckness. Otherwise [preservation] types the
    term after the first step, and the induction hypothesis handles the
    rest. The command [Print Assumptions type_safety] confirms that the
    proof uses no axioms. *)

Print Assumptions type_safety.

(** **** Exercise: 3 stars, standard (unique_values)

    Prove that every closed, well-typed term that reaches a value under
    [multistep] reaches a _unique_ value. Hint: first prove
    [multistep_value_unique] for an arbitrary term, by induction on the
    first multistep reduction, using [step_deterministic] and
    [value_no_step]. *)

Lemma multistep_value_unique t v1 v2 :
  multistep t v1 -> value v1 -> multistep t v2 -> value v2 -> v1 = v2.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem unique_values t T v1 v2 :
  has_type ∅ t T ->
  multistep t v1 -> value v1 ->
  multistep t v2 -> value v2 ->
  v1 = v2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (normalising)

    A closed term is _normalising_ if it reaches a value in finitely many
    steps. Define an example of each: a well-typed term [normalising]
    that is normalising, and a term [omega] that has no type and is not
    normalising. Since [omega] never gets stuck, never getting stuck does
    not imply normalising. Prove that [normalising] is well typed and
    that it reaches a value. For [omega], explain in a comment why it does not normalise and why it has no type. *)

Definition normalising : tm
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example normalising_typed : has_type ∅ normalising Bool.
(* FILL IN HERE *) Admitted.

Example normalising_reduces : multistep normalising Tru.
(* FILL IN HERE *) Admitted.

Definition omega : tm
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(* FILL IN HERE *)
(** [] *)

(** **** Exercise: 3 stars, advanced (products)

    Extend the language with a product type. Add [Prod T1 T2] to [ty], a
    pair constructor [Pair t1 t2] and projections [Fst t] and [Snd t] to
    [tm], and step and typing rules for them. Check progress and
    preservation again, and say which existing lemmas need new cases and
    which go through unchanged. This exercise changes the language, so do
    it in a copy of [Stlc] and [Safety]. *)

(* FILL IN HERE *)
(** [] *)

(** **** Exercise: 4 stars, advanced (nat)

    Extend the language with natural numbers: a type [Nat], terms [Zero],
    [Succ t], [Pred t] and [IsZero t], with step and typing rules of your
    choice. Prove progress and preservation for the extended language.
    As for products, work in a copy of [Stlc] and [Safety]. *)

(* FILL IN HERE *)
(** [] *)
