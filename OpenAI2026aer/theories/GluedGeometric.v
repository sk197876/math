(** OpenAI (2026), Proposition 7.3. Geometric tails at the derivative scales *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedGeometric.
Variables (R : realType) (s : R).
Local Notation r := (aer_scale_radius 2 s).
Local Notation half := (1/2:R).
Hypothesis sp : 0 < s.


(** Source for [aer_glued_radius_positive]: blueprint ce:fit.
    All scales are positive and bounded by the initial one. *)
Lemma aer_glued_radius_positive n : 0 < r n <= s.
Proof.
have pos : 0 < (2:R) by rewrite ltr0n.
have lower : 1 <= (2:R)^+n by rewrite exprn_ege1 // ler1n.
rewrite /aer_scale_radius divr_gt0 ?exprn_gt0 //=.
by rewrite ler_pdivrMr ?exprn_gt0 // -{1}(mulr1 s); exact (ler_wpM2l (ltW sp) lower).
Qed.

(** Source for [aer_glued_radius_geometric]: blueprint ce:fit.
    Write the radius to a fixed power as a geometric sequence. *)
Lemma aer_glued_radius_geometric p n :
  (r n)^+p = (half^+p)^+n*s^+p.
Proof.
rewrite /aer_scale_radius div1r exprMn -exprVn -!exprM mulnC.
by rewrite mulrC.
Qed.

(** Source for [aer_glued_half_power]: blueprint ce:center.
    Every positive integral power of one half gives a geometric
    tail with factor at most two. *)
Lemma aer_glued_half_power p :
  (0 < p)%N -> 0 < half^+p <= half.
Proof.
move=> pp; have hp : 0 < half by rewrite divr_gt0.
have h1 : half <= 1 by lra.
rewrite exprn_gt0 //=.
rewrite -(prednK pp) exprS.
exact (ler_piMr (ltW hp) (exprn_ile1 _ (ltW hp) h1)).
Qed.

(** Source for [aer_glued_radius_small]: blueprint ce:center,
    convergence when the tent vanishes. *)
Lemma aer_glued_radius_small p C e :
  (0 < p)%N -> 0 <= C -> 0 < e -> exists n, C*(r n)^+p < e.
Proof.
move=> pp cp ep.
have /andP[hp low] := aer_glued_half_power pp.
have h : 0 < half^+p < 1 by apply/andP; split=> //; lra.
have [n bound] := geometric_contraction_small h (mulr_ge0 (exprn_ge0 p (ltW sp)) cp) ep.
by exists n; rewrite aer_glued_radius_geometric mulrC -mulrA.
Qed.

Variables (T : Type) (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY).
Hypothesis complete : is_complete_metric_space (real_norm_metric_space gy).
Variables (A : set T) (F : nat -> T -> Y) (p i : nat) (C : R).

(** Source for [aer_glued_radius_quotient]: blueprint ce:center,
    the error at derivative order i. *)
Lemma aer_glued_radius_quotient n a :
  (i <= p)%N -> a*(r n)^+p/(r n)^+i = a*(r n)^+(p-i)%N.
Proof.
move=> ip.
have pos := (andP (aer_glued_radius_positive n)).1.
by rewrite -{1}[p](subnK ip) exprD mulrA mulfK ?lt0r_neq0 ?exprn_gt0.
Qed.

(** Source for [aer_glued_series_field]: blueprint ce:center.
    Sum the consecutive differences at one derivative order.
    The estimate of the tail retains the full power p-i. *)
Theorem aer_glued_series_field :
  (i < p)%N -> 0 <= C ->
  (forall n x, A x -> NY (F n.+1 x-F n x) <= C*(r n)^+p/(r n)^+i) ->
  exists G : T -> Y, (forall n x, A x -> NY (G x-F n x) <= 2*C*(r n)^+p/(r n)^+i) /\
    forall e : R, 0 < e -> exists l, forall n, (l <= n)%N ->
      forall x, A x -> NY (F n x-G x) < e.
Proof.
move=> ip cp step.
pose j := (p-i)%N.
have jp : (0 < j)%N by rewrite /j subn_gt0.
have /andP[hp low] := aer_glued_half_power jp.
have h : 0 < half^+j < 1 by apply/andP; split=> //; lra.
have bound n x (ax : A x) : NY (F n.+1 x-F n x) <= (half^+j)^+n*(s^+j*C).
  have est := step n x ax.
  rewrite (aer_glued_radius_quotient n C (ltnW ip)) in est.
  rewrite mulrA -aer_glued_radius_geometric mulrC.
  exact est.
have [G [_ [tail converge]]] := @norm_geometric_series_uniform_limit R T Y NY gy complete
  A F (half^+j) (s^+j*C) h (mulr_ge0 (exprn_ge0 j (ltW sp)) cp) bound.
exists G; split=> // n x ax.
rewrite (aer_glued_radius_quotient n (2*C) (ltnW ip)).
apply: le_trans (tail _ _ ax) _.
have den : 0 < 1-half^+j by lra.
rewrite ler_pdivrMr //.
have prod : (half^+j)^+n*(s^+j*C) = C*(r n)^+j.
  by rewrite aer_glued_radius_geometric mulrA mulrC.
rewrite prod.
have nn := mulr_ge0 cp (exprn_ge0 j (ltW (andP (aer_glued_radius_positive n)).1)).
have coef : 1 <= 2*(1-half^+j) by lra.
have := ler_wpM2l nn coef.
by rewrite mulr1 !mulrA [C*_*2]mulrC !mulrA.
Qed.
End GluedGeometric.
