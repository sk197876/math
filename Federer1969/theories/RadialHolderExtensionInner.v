(** Federer (1969), 5.2.12, pp. 550–551, for an inner-product space V.
    The extension theorem 5.2.12 is restated with the metric of
    [inner_metric_space] on V and the square norms [elliptic_l2_norm]
    and [elliptic_ball_l2_norm] of 5.2.1, p. 532, in the form used in
    5.2.13, p. 551. It is specialised to V = Hom(R^m, R^k) with the
    inner product of 1.7.9, p. 35. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  ExtendedSupremumUP NormMetric MetricClosedBalls CoveringFamilyUP
  HolderConstant
  EuclideanLebesgueDimensions MeasureRestriction PartialFunctionUP
  PartialFunctionBasic MeasureLpNorm EllipticL2 EuclideanHomInnerCharts
  RadialHolderExtensionTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadialHolderExtensionInner.
Variable R : realType.
Variable m : nat.
Hypothesis hm0 : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Local Notation W := (inner_metric_space hB).
Local Notation VT := (real_norm_metric_space (inner_norm_real_norm hB)).

(** Source for [holder_constant_inner_norm_metric]: Federer 5.2.1,
    p. 532; the metric of an inner-product space is the metric of its
    norm (1.7.1, p. 33), so both give the same Hölder constant. *)
Lemma holder_constant_inner_norm_metric (A : set T) (f : X -> V)
    (delta : R) :
  @holder_constant R T W A f delta = @holder_constant R T VT A f delta.
Proof.
have hEq q : @holder_quotients R T W A f delta q <->
    @holder_quotients R T VT A f delta q.
  split=> [[->|[x [y [hx [hy [hxy ->]]]]]]|[->|[x [y [hx [hy [hxy ->]]]]]]].
  - by left.
  - by right; exists x, y.
  - by left.
  - by right; exists x, y.
have hW := @holder_constant_specification R T W A f delta.
have hV := @holder_constant_specification R T VT A f delta.
apply: (extended_supremum_unique hW); split.
  by move=> q /hEq; exact: (extended_supremum_upper hV).
move=> d hd; apply: (extended_supremum_least hV)=> q /hEq; exact: hd.
Qed.

(** Source for [federer_5_2_12_inner]: Federer 5.2.12, pp. 550–551,
    for V with inner product B. The square norms are those of 5.2.1,
    p. 532. Federer prints B(0, 3 rho/2); the translated statement has
    B(b, 3 rho/2). *)
Theorem federer_5_2_12_inner (b : T) (rho delta : R) (omega : X -> W) :
  0 < rho -> 0 < delta <= 1 ->
  (exists z, metric_closed_ball b rho z /\ omega z = 0) ->
  (@holder_constant R T W (metric_closed_ball b rho) omega delta < +oo)%E ->
  exists Omega : X -> W,
    (forall x, metric_closed_ball b rho x -> Omega x = omega x) /\
    closure [set x : T | Omega x <> 0] `<=`
      metric_closed_ball b (3 * rho / 2) /\
    (@holder_constant R T W setT Omega delta <=
      9%:E *
      @holder_constant R T W (metric_closed_ball b rho) omega delta)%E /\
    (elliptic_l2_norm mu (partial_function_total Omega) <=
      (2 ^+ m)%:E *
      elliptic_ball_l2_norm b rho (partial_function_total omega))%E.
Proof.
move=> hrho hdelta hz hfin.
rewrite holder_constant_inner_norm_metric in hfin.
have [Omega [hA [hS [hH hL]]]] :=
  @federer_5_2_12 R m V _ (inner_norm_real_norm hB) hm0 b rho delta omega
    hrho hdelta hz hfin.
exists Omega; split=> //; split=> //.
by rewrite !holder_constant_inner_norm_metric.
Qed.

End RadialHolderExtensionInner.

Section RadialHolderExtensionHom.
Variables (R : realType) (m k : nat).
Hypothesis hm0 : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation HH := (inner_metric_space (@euclidean_hom_inner_productP R m k)).

(** Source for [federer_5_2_12_hom]: Federer 5.2.12, pp. 550–551, with
    V = Hom(R^m, R^k) and the inner product of 1.7.9, p. 35, as applied
    in 5.2.13, p. 551. *)
Corollary federer_5_2_12_hom (b : T) (rho delta : R) (omega : X -> HH) :
  0 < rho -> 0 < delta <= 1 ->
  (exists z, metric_closed_ball b rho z /\ omega z = 0) ->
  (@holder_constant R T HH (metric_closed_ball b rho) omega delta < +oo)%E ->
  exists Omega : X -> HH,
    (forall x, metric_closed_ball b rho x -> Omega x = omega x) /\
    closure [set x : T | Omega x <> 0] `<=`
      metric_closed_ball b (3 * rho / 2) /\
    (@holder_constant R T HH setT Omega delta <=
      9%:E *
      @holder_constant R T HH (metric_closed_ball b rho) omega delta)%E /\
    (elliptic_l2_norm mu (partial_function_total Omega) <=
      (2 ^+ m)%:E *
      elliptic_ball_l2_norm b rho (partial_function_total omega))%E.
Proof. exact: federer_5_2_12_inner. Qed.

End RadialHolderExtensionHom.
