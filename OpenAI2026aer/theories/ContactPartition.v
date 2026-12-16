(** OpenAI (2026), Lemma 4.1. Integrate first on the
    pieces of a countable partition and then transport each
    piece to one set of representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology normedtype.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension PartialFunctionPrecomposition
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureRestriction
  RestrictedIntegralIdentity NonnegativeSubsetIntegralComparison
  SummableRealFunctionUP NonnegativeSum NonnegativeSumSupport
  TotalCountableNonnegativeIntegral MeasurePushforward
  InjectivePushforwardIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Partition.
Variable R : realType.
Variables (X : choiceType) (J : countType).
Local Notation line := (extended_real_line R).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : J -> set X.
Hypothesis ma : forall i, measure_measurable mu (A i).
Hypothesis cover : forall x, exists! i, A i x.
Variable f : X -> line.
Hypothesis pos : forall x, (0 <= f x)%E.
Local Notation sum := (@nonnegative_sum R J setT).
Let u (i : J) (x : X) : line := if pselect (A i x) then f x else 0%E.

Local Lemma piece i a :
    is_measure_subset_integral mu (A i) (partial_function_total f) a ->
    is_measure_integral mu (partial_function_total (u i)) a.
Proof.
move=> h; apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ h)=> x y.
rewrite partial_function_zero_extension_graph.
change ((A i x /\ f x = y) \/ (~ A i x /\ y = 0%E) <-> u i x = y).
rewrite /u; case: pselect=> [hx|out].
- split; last by move=> e; left.
  move=> [[_ e]|[no _]]; first exact e.
  by exfalso; exact (no hx).
- split; last by move=> <-; right.
  move=> [[hx _]|[_ e]]; first by exfalso; exact (out hx).
  exact (esym e).
Qed.

Local Lemma up i x : (0 <= u i x)%E.
Proof. by rewrite /u; case: pselect=> h; [exact: pos|exact: lexx]. Qed.

Local Lemma point x : sum (fun i => u i x) = f x.
Proof.
have [i [hi unique]] := cover x.
rewrite (@nonnegative_sum_single_support R J setT (fun i => u i x)
  i I (@up i x)).
- rewrite /u; case: pselect=> // no; by exfalso; exact (no hi).
move=> j _ ne; rewrite /u; case: pselect=> // hj.
by rewrite (unique j hj) eqxx in ne.
Qed.

(** Source for [aer_contact_partition]: blueprint eq:ct:conv:partition.
    Monotone convergence for countable sums recovers the
    original integral from its restrictions. *)
Theorem aer_contact_partition a :
    is_measure_integral mu (partial_function_total f) a ->
    exists b, (forall i, is_measure_integral (measure_restrict mu (A i))
      (partial_function_total f) (b i)) /\ sum b = a.
Proof.
move=> h.
have local i := @nonnegative_total_subset_integral_exists R X mu hm
  (A i) f (ma i) h.1 pos.
have [b hb] := choice local.
exists b; split.
- move=> i; exact ((@restricted_integral_zero_extension_iff R X mu hm
    (A i) _ _ (ma i)).2 (hb i).1).
- have hs := @total_countable_nonnegative_integral R X J mu hm setT u b
    (countableP _) (fun i _ => up i) (fun i _ => @piece i _ (hb i).1).
  have eq : (fun x => sum (fun i => u i x)) = f by apply: funext=> x; exact: point.
  rewrite eq in hs; exact (measure_integral_unique hs h).
Qed.

Variable nu : set X -> \bar R.
Hypothesis hn : is_measure nu.
Variable p : J -> X -> X.
Hypothesis inj : forall i, injective (p i).
Hypothesis tr : forall i, measure_pushforward (p i) nu = measure_restrict mu (A i).

(** Source for [aer_contact_unfold]: blueprint eq:ct:conv:partition.
    If each piece is the injective image of the same
    measured set, the integral of the sum of the pullbacks
    equals the integral on the whole space. *)
Theorem aer_contact_unfold a :
    is_measure_integral mu (partial_function_total f) a ->
    is_measure_integral nu
      (partial_function_total (fun x => sum (fun i => f (p i x)))) a.
Proof.
move=> h; have [b [pieces <-]] := @aer_contact_partition a h.
apply: (@total_countable_nonnegative_integral R X J nu hn setT
  (fun i x => f (p i x)) b (countableP _) (fun i _ x => pos _)).
move=> i _.
have hi := pieces i; rewrite -(tr i) in hi.
exact ((@injective_pushforward_integral_iff R X X nu hn (p i)
  (partial_function_total f) (@inj i) _).2 hi).
Qed.
End Partition.
