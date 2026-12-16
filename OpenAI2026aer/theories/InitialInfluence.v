(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    Initialisation of the failure estimates at a typical point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureBasic ContinuousBorelPreimages.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardProjectionContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume InnerCartesianContinuousMaps CurrentEuclideanLinearSmooth
  InnerNormedTopology MetricClosedBalls MeasureSupport TopologicalBorel
  MeasureRestriction MeasurePushforward.
From Allard Require Import AllardLocalWeightRegularity AllardLocalIntegralDensity.
From OpenAI2026aer Require Import InitialCylinder TypicalCylinder.
From OpenAI2026aer Require Import FailureTent FailureCharge SmallFailures InfluenceVolume.
From OpenAI2026aer Require Import DefectBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InitialInfluence.
Variables (R : realType) (k l : nat).
Local Notation n := (k + l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B := (@metric_closed_ball R (X k)).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Hypothesis var : allard_local_varifold V.
Local Notation weight := (local_varifold_weight V).
Variables (a : X n) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (Q : nat).
Local Notation base := (fun z : X n => (p (z-a) : X k)).
Local Notation mu := (@aer_projected_defect R k l U V a p q Q).
Local Notation vol := (@euclidean_lebesgue_measure R k).
Local Notation cylinder := (@aer_cylinder R k l a p q).
Local Notation ball := (@metric_closed_ball R (X n)).

(** Source for [aer_failure_limits]: blueprint ce:center,
    eq:ce:smallfailure and eq:ce:influence. The same choice of the
    initial cylinder serves for every tolerance in the limits. *)
Definition aer_failure_limits (F : set (X k * R)) (K : R) :=
  [ /\ aer_tent F 0 = 0,
    (forall A e, 0 <= A < K -> 0 < e -> exists d, 0 < d /\
      forall r, 0 < r <= d -> forall x ell y,
      F (x,ell) -> N k y <= r -> N k (x-y) <= A*ell -> ell < e*r),
    (forall e, 0 < e -> exists d, 0 < d /\
      forall r, 0 < r <= d -> forall y, N k y <= r -> aer_tent F y <= e*r) &
    forall e, 0 < e -> exists d, 0 < d /\ forall r, 0 < r <= d ->
      (vol (aer_influence F `&` B 0%R r) <= (e*r^+k)%:E)%E ].

(** Source for [aer_initial_influence]: blueprint ce:new-typical,
    eq:ce:initialdefect, and ce:center, eq:ce:charge to
    eq:ce:smallfailure. Choose the uniform defect tolerance before
    shrinking the cylinder. *)
Theorem aer_initial_influence (T : G) (K c eps : R) :
  @aer_initial_chart R k l U V a Q T p q -> 1 < K -> 0 < c -> 0 < eps ->
  exists eta d, [ /\ 0 < eta <= eps, eta*(K+1)^+k < c, 0 < d &
    forall r, 0 < r <= d ->
    [ /\ cylinder r `<=` U,
      (forall z, measure_support weight z -> cylinder r z ->
        N l (q (z-a)) <= r/2 /\ N l (q (z-a)) <= eta*N k (p (z-a))),
      (forall x s, ball a r x -> 0 < s <= r ->
        (weight (ball x s) <= ((Q%:R+1)*omega*2^+k*s^+k)%:E)%E),
      (forall s, 0 < s <= r -> (mu r (B 0%R s) <= (eta*s^+k)%:E)%E) &
      forall F, aer_failure_charge F (mu r) c r -> aer_failure_limits F K ] ].
Proof.
move=> [_ [_ [_ setup]]] k1 cp ep.
have kp : 0 < K+1 := addr_gt0 (lt_trans ltr01 k1) ltr01.
have mp := exprn_gt0 k kp.
pose eta := Num.min eps (c/2/(K+1)^+k).
have est : 0 < eta <= eps by rewrite /eta lt_min ge_min lexx ep !divr_gt0.
have small : eta*(K+1)^+k < c.
  have half : c/2 < c by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
  apply: (le_lt_trans _ half); by rewrite -ler_pdivlMr // /eta ge_min lexx orbT.
have [d [dp init]] := setup _ (andP est).1.
exists eta, d; split=> // r rr.
have [inc [cone [mass [defect zero]]]] := init r rr.
split=> // F charge.
have rp := (andP rr).1.
have e0 := ltW (andP est).1.
have mm := aer_defect_measure var a p q Q r.
split.
- exact (aer_tent_origin mm charge rp k1 e0 small defect).
- move=> A e ak high.
  exact (aer_small_failures mm charge cp k1 e0 small defect zero ak high).
- move=> e high.
  exact (aer_tent_small mm charge cp rp k1 e0 small defect zero high).
move=> e high.
apply: (@aer_influence_density R k F (mu r) mm c r K eta charge cp rp k1 e0
  small defect zero vol (euclidean_lebesgue_is_measure R k)
  (@aer_defect_ball_measurable R k l U V var a p q Q r) omega
  (@euclidean_unit_ball_volumeE R k).2 _ e high).
move=> x t tp; exact (@euclidean_closed_ball_volume_upper R k x t (ltW tp)).
Qed.

End InitialInfluence.
