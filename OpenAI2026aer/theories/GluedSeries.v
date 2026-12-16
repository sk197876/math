(** OpenAI (2026), Proposition 7.3. Convergence of the successive corrections *)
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
From OpenAI2026aer Require Import GluedGeometric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedSeries.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation fields := (@norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Variables (A : set X) (k : nat).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).


(** Source for [aer_glued_derivative_subtract]: blueprint
    ce:center. Represent the differential of a difference by
    the difference of the two fields. *)
Lemma aer_glued_derivative_subtract i (f g : X -> Y) (F G : X -> Z i) :
  (forall x, A x -> HD A f i x (F x)) ->
  (forall x, A x -> HD A g i x (G x)) ->
  forall x, A x -> HD A (fun y => f y-g y) i x (F x-G x).
Proof.
move=> df dg x ax.
have neg := @norm_higher_differential_field_scale R X Y NX NY gx gy Z ev ZN law
  A i g G (-1) dg.
have add := norm_higher_differential_field_add gx gy law df neg ax.
have same : (fun y => f y+(-1)*:g y) = (fun y => f y-g y) by apply: funext=> y; rewrite scaleN1r.
by rewrite same scaleN1r in add.
Qed.

Variables (F : nat -> X -> Y) (s C : R) (p : nat).
Local Notation r := (aer_scale_radius 2 s).
Hypotheses (convex : is_inner_convex A)
  (complete : is_complete_metric_space (real_norm_metric_space gy))
  (sp : 0 < s) (cp : 0 <= C) (pk : (k < p)%N)
  (cf : forall n, norm_class gx gy A (F n) k)
  (step : forall n, jet A (fun y => F n.+1 y-F n y) k (r n) (C*(r n)^+p)).
Variable D : nat -> forall i, X -> Z i.
Hypotheses (hd : forall n i, (i <= k)%N -> forall x, A x -> HD A (F n) i x (D n i x))
  (cd : forall n i, (i <= k)%N -> norm_class_zero NX (ZN i) A (D n i)).

(** Source for [aer_glued_derivative_limit]: blueprint ce:center.
    Completeness is needed only for the target of the graphs.
    It implies completeness of every space of multilinear maps
    used in the proof. *)
Lemma aer_glued_derivative_limit i :
  exists G : X -> Z i, (i <= k)%N ->
    (forall n x, A x -> ZN i (G x-D n i x) <= 2*C*(r n)^+p/(r n)^+i) /\
    forall e : R, 0 < e -> exists l, forall n, (l <= n)%N ->
      forall x, A x -> ZN i (D n i x-G x) < e.
Proof.
case: (boolP (i <= k)%N)=> ik; last by exists (fun _ => 0).
have bound n x (ax : A x) : ZN i (D n.+1 i x-D n i x) <= C*(r n)^+p/(r n)^+i.
  exact ((step n).2 i ik x ax _ (aer_glued_derivative_subtract
    (@hd n.+1 i ik) (@hd n i ik) ax)).
have full := @continuous_multilinear_complete_general R i X Y (Z i) NX NY gx gy
  (ev i) (ZN i) (law i) complete.
have [G done] := @aer_glued_series_field R s sp X (Z i) (ZN i) (gb i) full A
  (fun n => D n i) p i C (leq_ltn_trans ik pk) cp bound.
by exists G.
Qed.

(** Source for [aer_glued_series_limit]: blueprint ce:center,
    convergence of the graph and its derivative fields. The
    estimate compares the limit to each partial construction. *)
Theorem aer_glued_series_limit :
  exists f : X -> Y, norm_class gx gy A f k /\
    forall n, jet A (fun x => f x-F n x) k (r n) (2*C*(r n)^+p).
Proof.
pose G i := projT1 (cid (aer_glued_derivative_limit i)).
have bound i := projT2 (cid (aer_glued_derivative_limit i)).
have [f [regular actual]] := @aer_glued_jet_limit R X Y NX NY gx gy A k F D G
  convex cf hd cd (fun i ik => (bound i ik).2).
exists f; split=> // n; split; first exact (norm_class_subtract regular (cf n)).
move=> i ik x ax z dz.
have sub := aer_glued_derivative_subtract (actual i ik) (@hd n i ik) ax.
rewrite (norm_higher_differential_unique gx gy law dz sub).
exact ((bound i ik).1 n x ax).
Qed.
End GluedSeries.

Section GluedSeriesChoice.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation fields := (@norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Variables (A : set X) (k : nat).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).
Variables (F : nat -> X -> Y) (s C : R) (p : nat).
Local Notation r := (aer_scale_radius 2 s).
Hypotheses (convex : is_inner_convex A)
  (complete : is_complete_metric_space (real_norm_metric_space gy))
  (sp : 0 < s) (cp : 0 <= C) (pk : (k < p)%N)
  (cf : forall n, norm_class gx gy A (F n) k)
  (step : forall n, jet A (fun y => F n.+1 y-F n y) k (r n) (C*(r n)^+p)).

(** Source for [aer_glued_series]: blueprint ce:center.
    Choose all the derivative fields of every approximation
    from their regularity on the common domain. *)
Theorem aer_glued_series :
  exists f : X -> Y, norm_class gx gy A f k /\
    forall n, jet A (fun x => f x-F n x) k (r n) (2*C*(r n)^+p).
Proof.
have each n := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A (F n) k
  (cf n).
pose D n := projT1 (cid (each n)).
have laws n := projT2 (cid (each n)).
exact (@aer_glued_series_limit R X Y NX NY gx gy A k F s C p convex complete
  sp cp pk cf step D (fun n => (laws n).1) (fun n => (laws n).2)).
Qed.
End GluedSeriesChoice.
