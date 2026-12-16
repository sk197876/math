(** OpenAI (2026), Proposition 7.3. Smallness of the difference of the graph jets *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormRegularityBilinear ScalarVectorLeibnizBound.
From OpenAI2026aer Require Import GluedJet.
From Federer Require Import NormClassHigherUP NormUniformLimitClassZero
  InnerConvex NormSuccessorContractionBound NormBoundedBilinearUP NormUniformDifferentialLimit
  CompleteMetricUP ContinuousMultilinearBanach NormGeometricSeriesUniform.
From Federer Require Import RecurrentContraction.
From OpenAI2026aer Require Import DescentScale GluedJetLimit.
From OpenAI2026aer Require Import GluedPower GluedGeometric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJetSmall.
Variables (R : realType) (s : R).
Local Notation r := (aer_scale_radius 2 s).
Local Notation half := (1/2:R).
Hypothesis sp : 0 < s.


(** Source for [aer_glued_radius_order]: blueprint ce:center.
    The dyadic radii decrease. *)
Lemma aer_glued_radius_order i n : (i <= n)%N -> r n <= r i.
Proof.
move=> le.
have eqn : r n = aer_scale_radius 2 (r i) (n-i)%N.
  by rewrite -{1}(subnK le) addnC /aer_scale_radius exprD invfM mulrA.
rewrite eqn; exact (andP (@aer_glued_radius_positive R (r i)
  (andP (@aer_glued_radius_positive R s sp i)).1 (n-i)%N)).2.
Qed.

(** Source for [aer_glued_down_three]: blueprint ce:center,
    eq:ce:geometry. The loss of three powers comes from
    differentiating the mean once. Restrict to a tail on which
    the arguments of the two means are sufficiently close. *)
Lemma aer_glued_down_three (p : nat) (D K t : R) :
  (3 < p)%N -> 0 < D -> 0 < K -> 0 < t ->
  exists C d, [ /\ 0 < C, 0 < d, d <= t &
    forall u y, 0 <= u <= d ->
      (forall n, u <= r n/4 -> 2*(D*(r n)^+p/(r n)^+3) < t ->
        y <= K*(2*(D*(r n)^+p/(r n)^+3))) ->
      y <= C*u^+(p-3)%N ].
Proof.
move=> pp dp kp tp.
have pos : (0 < p-3)%N by rewrite subn_gt0.
have D2 : 0 < 2*D by rewrite mulr_gt0.
have [i lim] := @aer_glued_radius_small R s sp (p-3)%N _ _ pos (ltW D2) tp.
have rad := (andP (@aer_glued_radius_positive R s sp i)).1.
exists (K*(2*D)*8^+(p-3)%N), (Num.min (r i/4) t); split.
- by rewrite !mulr_gt0 ?exprn_gt0.
- by rewrite lt_min tp divr_gt0.
- by rewrite ge_min lexx orbT.
move=> u y; rewrite le_min=> /andP[up /andP[ur _]] test.
apply: (@aer_glued_power_shift R s sp (p-3)%N (K*(2*D)) y u i pos
  (ltW (mulr_gt0 kp D2)) (introT andP (conj up ur)))=> n ge low.
have compare := lerXn2r (p-3)%N
  (ltW (andP (@aer_glued_radius_positive R s sp n)).1)
  (ltW rad) (aer_glued_radius_order ge).
have small := le_lt_trans (ler_wpM2l (ltW D2) compare) lim.
have eqn : 2*(D*(r n)^+p/(r n)^+3) = 2*D*(r n)^+(p-3)%N.
  by rewrite (@aer_glued_radius_quotient R s sp p 3 n D (ltnW pp)) mulrA.
by have := test n low; rewrite eqn mulrA; apply.
Qed.
End GluedJetSmall.
