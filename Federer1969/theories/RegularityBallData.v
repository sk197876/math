(** Federer (1969), 5.2.3, p. 536, as used in 5.2.15, p. 557: a field
    which is continuous and bounded on an open ball U(b, r) belongs to
    L^2 of Lebesgue measure restricted to that ball, in the sense of
    2.4.12, pp. 86–87. This supplies the L^2 data of the basic
    estimate of 5.2.3 for the sources of the difference quotients. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric RealNormUP
  HilbertFormCompactness MeasureBasic CoveringFamilyUP
  NormMetric NormDifferentialUP NormClassOneUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasureLpNorm
  PartialFunctionPreimages MeasurableNormedFunctionUP MeasureLpMembershipUP
  MeasureLpCountableMeasurability ModuleQuotient ClosedLinearSpanUP
  NormContinuousSeparableRange MetricClosedBalls EllipticL2
  BallL2Comparisons Federer5214Lemmas.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityBallData.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu b r := (measure_restrict mu (metric_open_ball b r)).
Variables (V : lmodType R) (P : V -> V -> R).
Hypothesis hP : is_inner_product P.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation Ht F :=
  (partial_function_total (fun x : T => (F x : inner_metric_space hP))).

(** Source for [regularity_ball_lp2]: Federer 5.2.3, p. 536, the
    L^2 hypothesis on the source of the basic estimate, for a field
    continuous and bounded on the ball U(b, r), with 2.4.12,
    pp. 86–87. *)
Lemma regularity_ball_lp2 (F : X -> V) (b : T) (r c : R) :
  0 < r -> 0 <= c ->
  norm_class_zero NX NP (metric_open_ball b r) F ->
  (forall x, metric_open_ball b r x -> NP (F x) <= c) ->
  @is_measure_lp_function R T V NP GP (nu b r) 2%R (Ht F).
Proof.
move=> hr hc hF hB.
have hn := measure_restrict_is_measure hm (metric_open_ball b r).
have hMeas : is_measure_measurable_function (nu b r) (Ht F).
  exact: (@elliptic_ball_l2_from_class_zero R m V P hP
    (metric_open_ball b r) F b r (fun x hx => hx) hF).
have hNMeas := elliptic_inner_norm_measurable hn hMeas.
have hNorm := elliptic_ball_l2_constant_bound hr hc hMeas hB.
have hFin : (measure_lp_norm (nu b r) NP 2%R (Ht F) < +oo)%E.
  exact: le_lt_trans hNorm (ltry _).
have hp : (1 <= 2 :> R) by rewrite ler1n.
have [S [hSc [hSR hSD]]] := @norm_class_zero_separable_linear_range R X V NX NP
  GX GP m (@coordinate_basis R m) (@coordinate_basisP R m)
  (metric_open_ball b r) F hF.
have hSep : @is_measurable_normed_function R T V NP GP (nu b r) (Ht F).
  split; first exact: hNMeas.
  exists S; split; first exact: hSD.
  rewrite partial_function_total_preimage /measure_restrict.
  have -> : metric_open_ball b r `&`
      (fun x : T => (F x : real_norm_metric_space GP)) @^-1` [set y | ~ S y] =
      set0.
    apply/seteqP; split=> [x [hx hS]|x //].
    by apply: hS; apply: hSR; exists x.
  exact: measure_empty hm.
split; first exact: hp.
split; first exact: hSep.
split; first exact: hFin.
exact: (@finite_lp_norm_countably_measurable R T V NP GP (nu b r) hn 2%R
  (Ht F) hp hNMeas hFin).
Qed.
End RegularityBallData.
