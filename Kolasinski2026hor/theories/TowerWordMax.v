(** MK2, Lemma 6.27(g), p. 27. Finite Hölder norms on the inner
    balls and their maximum over the words of one length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormCompactFunctionBound EuclideanNormClosedBalls
  SubmanifoldCompactChartExistence
  MetricClosedBalls HolderConstant HolderConstantCalculus RegularityStatement
  RegularityLinearBallData HoStatement HoScaledNormLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScaledBallFinite.
Variables (R : realType) (m : nat) (W : lmodType R) (Q : W -> W -> R).
Hypothesis hQ : is_inner_product Q.
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation N := (inner_norm hQ).
Local Notation GW := (inner_norm_real_norm hQ).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hQ).
Local Notation B := (@metric_closed_ball R T).

Lemma mk2_6_27_scaled_ball_finite (U : set (R_n R m)) (v : T -> TW)
    (b : T) (r t delta : R) :
  B b r `<=` U -> is_holder_jet_class hQ U v 0 delta ->
  (@ho_scaled_norm R T TW N v (B b r) t delta < +oo)%E.
Proof.
move=> hBU hv.
have hK : compact (B b r) := @euclidean_inner_closed_ball_compact R m b r.
have hKN : compact [set x : real_norm_metric_space GX | B b r x].
  exact: (@euclidean_norm_closed_ball_compact R m b r).
have [M [_ hM]] := @norm_class_zero_compact_bounded R (R_n R m) W NX N GX GW
  U (B b r) v hKN hBU ((norm_class_zeroP GX GW U v).1 hv.1).
have hH := regularity_holder_jet_zero_compact hv hK hBU.
have [[hc hb] hEq] := holder_constant_finite_value hH.
have hBound := @ho_scaled_norm_bound R T TW N v (B b r) t delta M _
  hM (holder_constant_least_finite (conj hc hb)).
apply: le_lt_trans hBound _.
exact: ltry.
Qed.
End ScaledBallFinite.

Section WordMax.
Variables (R : realType) (m p : nat).
Variable F : seq 'I_m -> R.
Local Notation I := {ffun 'I_p -> 'I_m}.
Local Notation word t := ([seq t i | i <- enum 'I_p]).

(** The maximum in 6.27(g). The extra zero is redundant for
    nonnegative gradient bounds and includes the empty family case. *)
Lemma mk2_6_27_coordinate_word_max :
  exists M : R, 0 <= M /\
    (forall s, size s = p -> F s <= M) /\
    (forall a, 0 <= a -> (forall s, size s = p -> F s <= a) -> M <= a).
Proof.
pose M := \big[Num.max/0]_(t : I) F (word t).
exists M; split.
  exact: bigmax_ge_id.
split.
  move=> s hs.
  pose ts := @Tuple p 'I_m s (introT eqP hs).
  pose w : I := [ffun j => tnth ts j].
  have e : word w = s.
    rewrite -[RHS](map_tnth_enum ts); apply: eq_map=> j; by rewrite ffunE.
  rewrite -e.
  exact: le_bigmax.
move=> a ha h; apply: bigmax_le ha _=> w _.
apply: h; by rewrite size_map size_enum_ord.
Qed.
End WordMax.
