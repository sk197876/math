(** Federer (1969), 5.2.3, p. 536: compactly supported
    continuous test fields have a finite L² norm on U. The
    norm equals the restriction to the compact support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  InnerProductUP InnerMetric InnerNorm HilbertFormCompactness NormClassOneUP
  SmoothCompactSet TopologicalBorel MeasureUP MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureLpNormAlmostEquality
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension MeasurableZeroExtension
  EllipticL2 EllipticRestrictedL2 EllipticCompactL2Norm EllipticLocalMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactTestNorm.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation J := (inner_metric_space hB).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation nu := (measure_restrict mu S).
Variable K : smooth_compact_set GX U.
Local Notation C := (smooth_compact_carrier K).
Variable f : X -> V.
Local Notation F := (partial_function_total (fun x : T => (f x : J))).

(** Source for [elliptic_compact_test_l2_finite]: the
    original finite norms of the compact tests of Federer
    5.2.3, p. 536, and the support restriction used there. *)
Theorem elliptic_compact_test_l2_finite :
  norm_class_zero NX N U f ->
  (forall x, U x -> ~ C x -> f x=0) ->
  is_measure_measurable_function nu F /\
  exists a : R, elliptic_l2_norm nu F=a%:E /\ 0<=a /\
    elliptic_l2_norm (measure_restrict mu C) F=a%:E.
Proof.
move=> hf hOff.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
have hC := smooth_compact_is_compact K.
have hCU : C `<=` S := fun x => smooth_compact_in_domain K x.
have hClosed := compact_closed (@metric_hausdorff R NT) hC.
have hKmeas := @euclidean_distribution_measure_borel R m C (closed_borel_set hClosed).
have hNmeas := measure_restrict_measurable S hKmeas.
have hMF := @elliptic_restricted_continuous_field_measurable R m V B hB U S f
  (fun _ x=>x) hf.
have [a ha] := @elliptic_continuous_field_compact_l2_finite R m V B hB U C C f
  hC hCU (fun _ x=>x) hf.
pose G := @partial_function_zero_extension T J 0 C F.
have hMG := @measurable_zero_extension R T J nu hn 0 C F hNmeas hMF.
have hAlmost : measure_almost_equal nu F G.
  have hSu : measure_almost_everywhere nu S :=
    @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx=>hx).
  apply: (measure_almost_everywhere_mono hn _ hSu)=> x hx.
  exists (f x : J); split; first by [].
  apply/partial_function_zero_extension_graph.
  case: (pselect (C x))=> hy; first by left.
  right; by split=> //; rewrite (hOff x hx hy).
have hNormEq : elliptic_l2_norm nu F=elliptic_l2_norm nu G.
  have hTwo : (1 <= 2 :> R)%R by rewrite ler1n.
  exact: (@measure_lp_norm_almost_equal R T V N (inner_norm_real_norm hB)
    nu hn 2%R F G hTwo (elliptic_inner_norm_measurable hn hMF)
    (elliptic_inner_norm_measurable hn hMG) hAlmost).
have hNG := @elliptic_l2_norm_zero_extension R T V B hB nu hn C F hNmeas hMF.
have hMeasureEq : measure_restrict nu C=measure_restrict mu C.
  apply: funext=> E.
  exact: (@measure_restrict_subset_value R T mu S (C `&` E) (fun x hx=> @hCU x hx.1)).
rewrite hMeasureEq ha in hNG.
rewrite hNG in hNormEq.
split; first exact: hMF.
exists a; split=> //; split=> //.
have h := elliptic_l2_norm_nonnegative hn hMF.
by rewrite hNormEq lee_fin in h.
Qed.
End CompactTestNorm.
