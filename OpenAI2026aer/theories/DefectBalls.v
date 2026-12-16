(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    Measurability of the projected defect on closed balls. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectBalls.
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

(** Source for [aer_defect_measure]: blueprint ce:new-typical,
    eq:ce:defectmeasure. *)
Lemma aer_defect_measure r : is_measure (mu r).
Proof.
exact (measure_pushforward_is_measure base
  (measure_restrict_is_measure (local_varifold_weight_is_measure var) _)).
Qed.

(** Source for [aer_defect_ball_measurable]: blueprint ce:center,
    after eq:ce:smallfailure. Preimages of closed balls under the
    horizontal coordinate map are Borel. *)
Lemma aer_defect_ball_measurable r x s : measure_measurable (mu r) (B x s).
Proof.
have tr : continuous (fun z : X n => (z-a : X n)).
  exact (@inner_metric_continuousB R [the topologicalType of X n] (E n) _ (IP n)
    (fun z => z) (fun _ => a) (fun z => @cvg_id _ (nbhs z))
    (fun z => @cvg_cst _ a _ (nbhs z) _)).
have cp := @inner_bounded_linear_continuous R (E n) (E k) _ _ (IP n) (IP k) p
  (@current_euclidean_linear_bounded R n k p).
have cb : continuous base := fun z => continuous_comp (tr z) (cp _).
apply: (@measure_pushforward_restrictions_iff R (X n) (X k) base weight (B x s)).1.
apply: (allard_local_weight_borel_measurable var).
exact (continuous_borel_preimage cb (closed_borel_set (@metric_closed_ball_closed R (X k) x s))).
Qed.

End DefectBalls.
