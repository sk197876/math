(** Federer (1969), 5.2.1, p. 532. The (L^2) pairing, norms,
    and their restrictions to balls use the integral and sealed
    finite-exponent norm of 2.4.2 and 2.4.12. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureLpNorm MeasureLpNormUP ExtendedPositivePower MeasurableFunctionUP
  FiniteNormMetricCompactness BorelFunctionBasic MeasurablePostcomposition
  MeasurableGraphEquivalence PartialFunctionUP PartialFunctionPostcomposition
  PartialFunctionBinaryOperation PartialNormPower
  ExtendedRealOrderTopology GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_inner_product_field]: Federer 5.2.1, p. 532,
    first display. Form the inner product only where both fields are defined. *)
Definition elliptic_inner_product_field (R : realType) (X : Type)
    (V : lmodType R) (B : V -> V -> R) (f g : partial_function X V) :
    partial_function X (extended_real_line R) :=
  partial_function_binary_on f g setT (fun p => (B p.1 p.2)%:E).

(** Source for [elliptic_l2_pairing]: Federer 5.2.1, p. 532,
    first display. The pairing is the integral of the inner product field. *)
Definition elliptic_l2_pairing (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R) (B : V -> V -> R)
    (f g : partial_function X V) (a : \bar R) :=
  is_measure_integral mu (elliptic_inner_product_field B f g) a.

(** Source for [elliptic_l2_norm]: Federer 5.2.1, p. 532, first display.
    The norm is the instance (p=2) of the norm in 2.4.12. *)
Definition elliptic_l2_norm (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) : \bar R :=
  measure_lp_norm mu (inner_norm hB) 2%R f.

(** Source for [elliptic_inner_norm_measurable]: Federer 5.2.1,
    p. 532, first display. The topology for measuring the inner product
    field is the one induced by the norm in the Lebesgue-space formula. *)
Lemma elliptic_inner_norm_measurable (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) :
  is_measure mu -> is_measure_measurable_function mu f ->
  @is_measure_measurable_function R X (real_norm_metric_space (inner_norm_real_norm hB)) mu f.
Proof.
move=> hm hf.
pose W := real_norm_metric_space (inner_norm_real_norm hB).
pose j (x : inner_metric_space hB) := (x : W).
have hj : continuous j.
  apply: (@inner_to_given_norm_continuous R V B hB _ (inner_norm_real_norm hB) 1%R).
  - exact: ler01.
  - by move=> x; rewrite mul1r.
have hpost := @measurable_function_borel_postcomposition R X
  (inner_metric_space hB) W mu hm f j hf (continuous_borel_function hj).
apply: (measurable_function_graph_equivalent _ hpost)=> x y.
split; first by move=> [z [hz <-]].
by move=> hy; exists y.
Qed.

(** Source for [elliptic_l2_norm_of_integral]: Federer 5.2.1, p. 532,
    first display. Taking the nonnegative square root of the integral
    of the squared norm gives the stated (L^2) norm. *)
Lemma elliptic_l2_norm_of_integral (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) a :
  is_measure mu -> is_measure_measurable_function mu f ->
  is_measure_integral mu (partial_norm_power (inner_norm hB) 2%R f) a ->
  elliptic_l2_norm mu f = extended_positive_power a (2%R^-1).
Proof.
move=> hmu hf ha.
have hp : (1 <= 2 :> R)%R by rewrite ler1n.
rewrite /elliptic_l2_norm.
exact: (@measure_lp_norm_of_integral R X V (inner_norm hB) (inner_norm_real_norm hB)
  mu 2%R f a hmu hp (elliptic_inner_norm_measurable hmu hf) ha).
Qed.

(** Source for [elliptic_l2_norm_nonnegative]: Federer 5.2.1, p. 532,
    first display. This is the nonnegative square root, including an
    infinite integral. *)
Lemma elliptic_l2_norm_nonnegative (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) :
  is_measure mu -> is_measure_measurable_function mu f ->
  (0 <= elliptic_l2_norm mu f)%E.
Proof.
move=> hmu hf.
have hp : (1 <= 2 :> R)%R by rewrite ler1n.
exact: (@measure_lp_norm_nonnegative R X V (inner_norm hB) (inner_norm_real_norm hB)
  mu 2%R f hmu hp (elliptic_inner_norm_measurable hmu hf)).
Qed.

(** Source for [elliptic_ball_l2_norm]: Federer 5.2.1, p. 532,
    second display. The subscript (b,r) denotes Lebesgue measure
    restricted to the open ball of radius (r) about (b). *)
Definition elliptic_ball_l2_norm (R : realType) (m : nat)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (b : inner_metric_space (@euclidean_inner_productP R m)) (r : R)
    (f : partial_function (inner_metric_space (@euclidean_inner_productP R m))
      (inner_metric_space hB)) : \bar R :=
  elliptic_l2_norm (measure_restrict (@euclidean_lebesgue_measure R m)
    (metric_open_ball b r)) f.

(** Source for [elliptic_ball_l2_pairing]: Federer 5.2.1, p. 532,
    second display. The pairing with subscript (b,r) has the same ball
    restriction as the norm. *)
Definition elliptic_ball_l2_pairing (R : realType) (m : nat)
    (V : lmodType R) (B : V -> V -> R)
    (b : inner_metric_space (@euclidean_inner_productP R m)) (r : R)
    (f g : partial_function (inner_metric_space (@euclidean_inner_productP R m)) V)
    (a : \bar R) :=
  elliptic_l2_pairing (measure_restrict (@euclidean_lebesgue_measure R m)
    (metric_open_ball b r)) B f g a.
