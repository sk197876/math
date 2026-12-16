(** OpenAI (2026), Lemma 2.5. The value of a compact
    smooth test and its partial derivatives as a single tuple. *)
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
From OpenAI2026aer Require Import TestPartials.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestTuple.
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

(** Source for [aer_smooth_compact_test]: blueprint eq:lt:gradient-equation.
    The support is a closed subset of a compact ball. *)
Lemma aer_smooth_compact_test (f : V -> R) (s : R) :
  smooth f -> cz_supported s f -> K f.
Proof.
move=> sf off; split.
- move=> x.
  have cf := @norm_class_zero_continuous_at R V R^o N abs hN hR _ _ x
    (norm_class_continuous (sf 0%N)) I.
  exact (continuous_comp (continuous_comp (@euclidean_distribution_inner_to_norm R m x) cf)
    (@scalar_norm_real_identity_continuous R (f x))).
apply: (@real_function_compact_support_in_closed_set R X f _
  (@euclidean_closed_metric_ball_compact R m 0 s) (@metric_closed_ball_closed R X 0 s)).
move=> x nx; apply: off; rewrite ltNge; apply/negP=> le.
by apply: nx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
Qed.

(** Source for [aer_test_tuple]: blueprint eq:lt:gradient-equation.
    The first entry is the test. The remaining entries are
    its specified partial derivatives. *)
Lemma aer_test_tuple (f : V -> R) (u : 'I_m -> V -> R) (s : R) :
  smooth f -> cz_supported s f -> (forall i, cz_partial i f (u i)) ->
  exists w : T, fun0 w = f /\ forall i, der w i = u i.
Proof.
move=> sf off partial.
have [v vf] := compact_function_evaluation_surjective ce (aer_smooth_compact_test sf off).
have part i : exists p : C, ev p = u i.
  have [su ou] := aer_partial_support sf off (partial i).
  exact (compact_function_evaluation_surjective ce (aer_smooth_compact_test su ou)).
have [D du] := choice part.
exists (fun k : 'I_m.+1 => if unlift ord0 k is Some i then D i else v).
by split=> /= [|i]; [rewrite unlift_none |rewrite liftK].
Qed.
End TestTuple.
