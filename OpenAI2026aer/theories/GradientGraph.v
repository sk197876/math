(** OpenAI (2026), Lemma 2.5. The graph of the functional
    pairing a measure with one partial derivative of a test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls HilbertFormCompactness
  TensorUP Hom FiniteCoordinates RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialArithmetic NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityOperations.
From CalderonZygmund1952 Require Import CompactPartial PartialProducts.
From Federer Require Import CompactFunctionSpaceUP CompactFunctionSpace CompactFunctionSpaceLaws
  CompactSupportFunctionUP EuclideanClosedBallCompact RealMetricBackground
  NormClassZeroTopology ScalarSignBorel EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import TestPartials TestTuple PotentialMeasure PotentialSigned
  PotentialProfile PotentialGradient TestMeasures TestAction.
From Federer Require Import PartialLinearMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientGraph.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation C := (compact_function_space R X).
Local Notation ev := (@compact_function_evaluate R X).
Local Notation ce := (@compact_function_space_specification R X).
Local Notation T := (GRing.Lmodule.clone R ('I_m.+1 -> C) _).
Local Notation fun0 u := (ev (u ord0)).
Local Notation der u i := (ev (u (lift ord0 i))).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Variable v : signed.
Variable j : 'I_m.

(** Source for [aer_gradient_domain]: blueprint eq:lt:gradient-equation.
    All entries after the first have to be the indicated partial
    derivatives. The radius may depend on the test. *)
Definition aer_gradient_domain (u : T) :=
  exists s : R, [ /\ s < 4, smooth (fun0 u), cz_supported s (fun0 u) &
    forall i, cz_partial i (fun0 u) (der u i) ].

(** Source for [aer_gradient_domain_add]: blueprint eq:lt:gradient-equation.
    The larger of the two radii still works for the sum. *)
Lemma aer_gradient_domain_add (u w : T) :
  aer_gradient_domain u -> aer_gradient_domain w -> aer_gradient_domain (u+w).
Proof.
move=> [s [s4 su ou du]] [t [t4 sw ow dw]].
have add i : ev ((u+w) i) = (fun x => ev (u i) x + ev (w i) x) :=
  compact_function_evaluation_add ce (u i) (w i).
exists (Num.max s t); rewrite add; split.
- by rewrite gt_max s4.
- move=> k; exact (norm_class_add (su k) (sw k)).
- by move=> x; rewrite gt_max=> /andP [sx tx]; rewrite (ou x sx) (ow x tx) addr0.
move=> i; rewrite add; exact (aer_partial_add su sw (du i) (dw i)).
Qed.

(** Source for [aer_gradient_domain_scale]: blueprint eq:lt:gradient-equation. *)
Lemma aer_gradient_domain_scale (c : R) (u : T) :
  aer_gradient_domain u -> aer_gradient_domain (c *: u).
Proof.
move=> [s [s4 su ou du]].
have scale i : ev ((c *: u) i) = (fun x => c * ev (u i) x) :=
  compact_function_evaluation_scale ce c (u i).
exists s; rewrite scale; split=> //.
- move=> k; exact (norm_class_scale c (su k)).
- by move=> x hx; rewrite (ou x hx) mulr0.
move=> i; rewrite scale; exact (aer_partial_scale c su (du i)).
Qed.

(** Source for [aer_gradient_graph]: blueprint eq:lt:gradient-equation.
    The value of the functional is determined by one component. *)
Definition aer_gradient_graph (u : T) (z : R^o) :=
  aer_gradient_domain u /\ z = act v (der u j).

(** Source for [aer_gradient_graph_linear]: blueprint lt:scalar
    and Federer (1969), 2.4.12, p. 86. *)
Lemma aer_gradient_graph_linear : linear_graph aer_gradient_graph.
Proof.
pose L := hom_as_linear (@HomMap R C R^o (fun u => act v (ev u))
  (asboolT (aer_compact_test_linear v))).
split.
- split; last by change (0 = L 0); rewrite linear0.
  have zero i : ev ((0 : T) i) = (fun _ => 0) := compact_function_evaluation_zero ce.
  exists 0; rewrite zero; split=> //.
  + exact (aer_partial_zero R j).1.
  by move=> i; exact (aer_partial_zero R i).2.
split.
- move=> u w a b [gu ->] [gw ->]; split; first exact (aer_gradient_domain_add gu gw).
  change (L (u (lift ord0 j)) + L (w (lift ord0 j)) =
    L (u (lift ord0 j) + w (lift ord0 j))).
  by rewrite linearD.
split; last by move=> u a b [_ ->] [_ ->].
move=> c u a [gu ->]; split; first exact (aer_gradient_domain_scale c gu).
change (c *: L (u (lift ord0 j)) = L (c *: u (lift ord0 j))).
by rewrite linearZ.
Qed.
End GradientGraph.
