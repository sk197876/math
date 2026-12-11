(** Federer (1969), 4.5.9, p. 482: the statement head.  Let f be an
    L^n measurable real valued function with T = E^n restricted f in
    N^loc_n(R^n).  Define, for x in R^n,
      lambda(x) = (L^n) ap lim inf_(z -> x) f(z) in [-oo, oo],
      mu(x) = (L^n) ap lim sup_(z -> x) f(z) in [-oo, oo],
      F(x) = [lambda(x) + mu(x)]/2,
    and G, C in R^(n+1), E in R^n.  The approximate limits are those of
    2.9.12, p. 159 (library [measure_approximate_lower_limit] and
    [measure_approximate_upper_limit], with the erratum to p. 159),
    taken with respect to L^n and the closed balls centred at x, as in
    3.1.3, p. 213.  The sum lambda(x) + mu(x) follows the partial
    extended arithmetic of 2.1.1, p. 51 ([extended_add]): F is a partial
    function, undefined where lambda(x) = -oo and mu(x) = oo.  The
    current S of the head is defined in a later file, after (2) has
    shown that G is a Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions CenteredBallRelations
  PartialFunctionUP PartialFunctionBasic MeasureApproximateOrderLimits
  ExtendedRealPartial NormalTopSlab.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCurrentHead.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (R_n R (n + 1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).

Variable f : R_n R n -> R.

(** Source for [subgraph_current_function]: "f is a real valued L^n
    measurable function", Federer 4.5.9, p. 482, viewed as a total
    function with values in the extended real line, the target of the
    approximate limits of 2.9.12, p. 159.  Definition. *)
Definition subgraph_current_function : partial_function Z (\bar R) :=
  partial_function_total (fun z : Z => (f z)%:E).

(** Source for [subgraph_current_lower]: "lambda(x) = (L^n) ap lim inf
    f(z) in R-bar for x in R^n", Federer 4.5.9, p. 482.  Direct
    definition by the approximate lower limit of 2.9.12, p. 159. *)
Definition subgraph_current_lower (x : Z) : \bar R :=
  measure_approximate_lower_limit Leb V subgraph_current_function x.

(** Source for [subgraph_current_upper]: "mu(x) = (L^n) ap lim sup
    f(z) in R-bar for x in R^n", Federer 4.5.9, p. 482.  Direct
    definition by the approximate upper limit of 2.9.12, p. 159. *)
Definition subgraph_current_upper (x : Z) : \bar R :=
  measure_approximate_upper_limit Leb V subgraph_current_function x.

(** Source for [subgraph_current_mean_graph]: "F(x) = [lambda(x) +
    mu(x)]/2 for x in R^n", Federer 4.5.9, p. 482, with the partial
    sum of 2.1.1, p. 51.  Definition (graph of F). *)
Definition subgraph_current_mean_graph (x : Z) (y : \bar R) : Prop :=
  exists s, extended_add (subgraph_current_lower x)
    (subgraph_current_upper x) = Some s /\ y = s * (2%:R^-1)%:E.

(** Source for [subgraph_current_mean_single]: F is single valued,
    Federer 4.5.9, p. 482.  Supporting lemma. *)
Lemma subgraph_current_mean_single x y z :
  subgraph_current_mean_graph x y -> subgraph_current_mean_graph x z ->
  y = z.
Proof.
by move=> [s [hs ->]] [t [ht ->]]; move: hs; rewrite ht => -[->].
Qed.

(** Source for [subgraph_current_mean]: "F(x) = [lambda(x) + mu(x)]/2
    for x in R^n", Federer 4.5.9, p. 482.  Definition; F is a partial
    function, defined exactly where the sum is defined (2.1.1). *)
Definition subgraph_current_mean : partial_function Z (\bar R) :=
  @Build_partial_function Z (\bar R) subgraph_current_mean_graph
    subgraph_current_mean_single.

(** Source for [subgraph_current_region]: "G = R^(n+1) cap {y :
    mu(y_1, ..., y_n) >= y_(n+1)}", Federer 4.5.9, p. 482, with
    (y_1, ..., y_n) = p(y) and y_(n+1) = Y_(n+1)(y) of 4.5.8, p. 481.
    Definition. *)
Definition subgraph_current_region : set X :=
  [set y | (Y y)%:E <= subgraph_current_upper (p y)].

(** Source for [subgraph_current_core]: "C = R^(n+1) cap {y :
    lambda(y_1, ..., y_n) <= y_(n+1) <= mu(y_1, ..., y_n)}", Federer
    4.5.9, p. 482.  Definition. *)
Definition subgraph_current_core : set X :=
  [set y | subgraph_current_lower (p y) <= (Y y)%:E /\
    (Y y)%:E <= subgraph_current_upper (p y)].

(** Source for [subgraph_current_jump]: "E = R^n cap {x : lambda(x) <
    mu(x)}", Federer 4.5.9, p. 482.  Definition. *)
Definition subgraph_current_jump : set Z :=
  [set x | subgraph_current_lower x < subgraph_current_upper x].

End SubgraphCurrentHead.
