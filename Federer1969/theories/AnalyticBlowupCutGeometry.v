(** Federer (1969), 4.3.18, p. 459. For a fixed spatial
    neighbourhood, one relatively compact open ball in the
    blowup space contains all its lifted sections with time
    in [0,1]. It supplies a compact analytic representative
    for the time-slab estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormClassZeroTopology NormClassZeroWhole NormCompactFunctionBound
  EuclideanOneCoordinate EuclideanOneNormDifferential EuclideanBlockNorms EuclideanBlockLinearMaps
  MetricClosedBalls EuclideanNormClosedBalls RealMetricBackground
  SliceRectifiableDifferential AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupCutGeometry.
Variable R : realType.
Variable n : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation e := (@euclidean_one_embed R).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation O r := [set w : XT d | mdist (0 : XT d) w < r].

(** Source for [analytic_blowup_cut_geometry]: the bounded
    region of the time-slab estimate in Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_cut_geometry (W : set (XT n)) : compact (closure W) ->
  exists r : R, 0<r /\ open (O r) /\ compact (closure (O r)) /\
    forall t x, 0<=t<=1 -> W x -> O r (J t x).
Proof.
move=> hW.
have hId : continuous (fun x : XT n => x) by move=> x; exact: cvg_id.
have [a [ha hA]] := @norm_class_zero_compact_bounded R (X n) (X n)
  (N n) (N n) (hN n) (hN n) setT (closure W) (fun x => x) hW (subsetT _)
  (norm_continuous_whole_class_zero hId).
pose r := a+2.
have hr : 0<r by rewrite /r; lra.
pose K := @metric_closed_ball R (XT d) 0 r.
have hKC : closed K := @metric_closed_ball_closed R (XT d) 0 r.
have hOK : closure (O r) `<=` K.
  have h := @closureS (XT d) (O r) K (fun x hx => ltW hx).
  by rewrite -((@closure_id (XT d) K).1 hKC) in h.
exists r; split=> //.
split; first exact: (@metric_open_ball_open R (XT d) 0 r).
split.
  exact: (@subclosed_compact (XT d) (closure (O r)) K (@closed_closure (XT d) (O r))
    (@euclidean_norm_closed_ball_compact R d 0 r) hOK).
move=> t x /andP [ht h1] hx.
have hNx := hA x (subset_closure hx).
have eJ : J t x = @euclidean_first_injection_map R 1 n (e t) + @euclidean_last_injection_map R 1 n x :=
  @slice_rectifiable_join_split R 1 n (e t) x.
change (is_true (mdist (0 : XT d) (J t x) < r)).
rewrite metric_sym real_norm_metric_distanceE subr0 eJ.
apply: le_lt_trans (real_seminorm_triangle (hN d).1 _ _) _.
change (N d (@euclidean_first_injection R 1 n (e t)) + N d (@euclidean_last_injection R 1 n x) < r).
rewrite euclidean_first_injection_norm euclidean_last_injection_norm
  euclidean_one_norm_coordinate /euclidean_one_embed ffunE (ger0_norm ht) /r.
lra.
Qed.
End AnalyticBlowupCutGeometry.
