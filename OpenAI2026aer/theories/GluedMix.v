(** OpenAI (2026), Proposition 7.3. Differentiating local weighted sums *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp finmap classical_sets functions cardinality reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric InnerNormInequalities FiniteCoordinates RealMetricBackground
  MetricClosedBalls CoveringFamilyUP TruncatedComplementDistanceUP
  TruncatedComplementDistanceSealed OpenCoverClearanceUP OpenCoverClearanceSealed
  FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionOverlapNeighborhood.

From Federer Require Import RealNormUP HilbertFormCompactness ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm NormDifferentialUP
  NormHigherDifferentialUP NormRegularity FiniteFamilySumUP NormPartitionUnityUP
  CompactSupportFunctionUP EuclideanPartitionBallCoverUP EuclideanPartitionFamilyUP
  EuclideanSmoothPartition.
From OpenAI2026aer Require Import GluedCover GluedJet.
From Federer Require Import NormLinearDomainLaws.
From OpenAI2026aer Require Import GluedJetSum GluedPartition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedMix.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation N := (inner_norm hA).
Local Notation ob := (@metric_open_ball R X).
Local Notation E := (R_n R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation ga := (scalar_absolute_value_norm R).
Variables (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY).
Local Notation jet := (@aer_glued_jet R E Y N NY GN gy).
Variables (Idx : X -> {fset X}) (v : X -> X -> R).


(** Source for [aer_glued_mix]: blueprint ce:center, the
    weighted sum of the comparison functions. The finite set
    in the definition may depend on the evaluation point. *)
Definition aer_glued_mix (F : X -> E -> Y) (x : E) :=
  \sum_(s <- Idx x) v s x *: F s x.

Variables (k : nat) (r K : R).
Hypothesis part : @aer_glued_partition R m k r K Idx v.

(** Source for [aer_glued_mix_local]: blueprint ce:center.
    In a neighbourhood of x replace the moving index set by
    the one at x before differentiating. *)
Lemma aer_glued_mix_local (F : X -> E -> Y) x :
  exists B : set X, [ /\ B x, (forall u, B u -> norm_domain_interior N B u) &
    forall y, B y -> aer_glued_mix F y = \sum_(s <- Idx x) v s y *: F s y ].
Proof.
have [_ _ _ [B [bx inside _ off]]] := part x.
exists B; split=> // y by0.
have [_ _ _ [D [dy _ _ zero]]] := part y.
apply: (@finite_family_sum_selection_independent X Y setT
  (fun s => v s y *: F s y) (Idx y) (Idx x) (fun _ _ => I) (fun _ _ => I)).
- by move=> s _ out; rewrite (zero _ dy _ out) scale0r.
by move=> s _ out; rewrite (off _ by0 _ out) scale0r.
Qed.

(** Source for [aer_glued_mix_minus]: blueprint ce:center,
    the identity obtained on subtracting one comparison function. *)
Lemma aer_glued_mix_minus (F : X -> E -> Y) (f : E -> Y) x :
  aer_glued_mix F x - f x = aer_glued_mix (fun s y => F s y-f y) x.
Proof.
have [_ _ _ [B [bx _ one _]]] := part x.
have same : f x = \sum_(s <- Idx x) v s x *: f x.
  by rewrite -scaler_suml (one _ bx) scale1r.
rewrite /aer_glued_mix {1}same -sumrB.
by apply: eq_bigr=> s _; rewrite scalerBr.
Qed.

(** Source for [aer_glued_minus_mix]: blueprint ce:center.
    Put the comparison function first when estimating the
    change from one scale to the next. *)
Lemma aer_glued_minus_mix (F : X -> E -> Y) (f : E -> Y) x :
  f x - aer_glued_mix F x = aer_glued_mix (fun s y => f y-F s y) x.
Proof.
have [_ _ _ [B [bx _ one _]]] := part x.
have same : f x = \sum_(s <- Idx x) v s x *: f x.
  by rewrite -scaler_suml (one _ bx) scale1r.
rewrite /aer_glued_mix {1}same -sumrB.
by apply: eq_bigr=> s _; rewrite scalerBr.
Qed.

Variables (A : set X) (F : X -> E -> Y) (C : R).
Hypotheses (rp : 0 < r) (kp : 0 < K) (cp : 0 <= C).

(** Source for [aer_glued_mix_bound]: blueprint ce:center,
    the differentiated overlap estimate. The neighbourhood
    and its active comparison maps may depend on x. *)
Theorem aer_glued_mix_bound :
  (forall x, A x -> exists B : set X, [ /\ B x, B `<=` A, (forall u, B u -> norm_domain_interior N B u) &
    forall s, s \in Idx x -> jet B (F s) k r C ]) ->
  jet A (aer_glued_mix F) k r (129^+m*(2^+k*(K*C))).
Proof.
move=> local0.
apply: aer_glued_jet_local=> x ax.
have [B [bx sub ob bd]] := local0 x ax.
have [D [dx od formula]] := aer_glued_mix_local F x.
have [count _ weights _] := part x.
pose O := B `&` D.
have inside y (oy : O y) : norm_domain_interior N O y :=
  norm_domain_intersection_interior (ob y oy.1) (od y oy.2).
pose H := fun s y => v s y *: F s y.
have each s (hs : s \in Idx x) : jet O (H s) k r (2^+k*(K*C)).
  have one := @aer_glued_jet_restrict R E R^o N abs GN ga setT (v s) k r K O
    (weights _ hs) (fun _ _ => I) inside.
  have two := @aer_glued_jet_restrict R E Y N NY GN gy B (F s) k r C O
    (bd _ hs) (fun _ oy => oy.1) inside.
  exact (@aer_glued_jet_product R E Y N NY GN gy O k r K C (v s) (F s)
    rp (ltW kp) cp one two).
exists O,(fun y => \sum_(s <- Idx x) H s y); split.
- by split.
- by move=> y [by0 _]; exact (sub _ by0).
- have sum0 := @aer_glued_jet_sum R E Y N NY GN gy O k r X H (2^+k*(K*C)) (Idx x)
    inside each.
  have nn := mulr_ge0 (exprn_ge0 k (ler0n R 2)) (mulr_ge0 (ltW kp) cp).
  apply: (aer_glued_jet_monotone sum0).
  + by rewrite rp lexx.
  + by rewrite mulr_ge0 ?ler0n.
  exact (ler_wpM2r nn count).
by move=> y [_ dy]; exact (esym (formula _ dy)).
Qed.
End GluedMix.
