(** Federer (1969), 4.3.10, pp. 447–448: the pushed
    mass and boundary mass control all slices on V
    with the printed Hölder coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentDegreeTransport CurrentFlatNorm NormalCurrentsUP FlatCurrentsUP
  LipschitzUP LipschitzBasic MetricClosedBalls MetricOpenShrinking RealPower
  EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureRestriction MeasureAbsoluteContinuity
  MapSliceDefinition MapSliceContinuity SlicePropertiesFlat
  SliceTimeDegreeTransport SliceHolderNormalVariation SliceHolderBallEstimate
  SliceHolderMidpointBalls SliceHolderFlatLimits SliceHolderExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation m := ((k+j).+1).
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation eBook := (esym (addnS k j)).
Variable T : C m.
Hypothesis hTN : @normal_currents_supported_in R h2 N U hU m K T.
Local Notation TBook := (@current_degree_transport R h2 N U hU m (k+n) eBook T).
Let hTK := @slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T
  (@map_slice_normal_flat R h2 N U hU m K T hTN).
Let hTF : @is_flat_current R h2 N (k+n) U hU TBook := ex_intro _ K hTK.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Local Notation mu := (@slice_holder_normal_variation R h2 N n (k+j) U hU T hTN.1 f).
Local Notation quotient := (@map_slice_ball_quotient R h2 N n k U hU f hf TBook hTF).
Local Notation slice := (@map_slice R h2 N n k U hU f hf TBook hTF).
Local Notation at_slice y A := (@is_map_slice_at R h2 N n k U hU f hf TBook hTF y A).
Local Notation Flat := (@is_flat_current_supported_in R h2 N k U hU K).
Variable V : set YT.
Hypothesis hV : open V.
Variables gamma delta : R.
Local Notation beta := (L^+j * real_power 2 (2-delta) * gamma / delta).
Local Notation mid a b := ((2:R)^-1 *: (a+b)).
Local Notation radius a b := (NY (a-b)/2).
Local Notation modulus a b := (beta * real_power (NY (a-b)) delta).

(** Source for [federer_4_3_10]: the theorem on pp. 447–448,
    with the ball limit of 4.3.1, p. 437. The pushed
    measure retains the absolute-continuity hypothesis.
    The moving-ball proof uses the corresponding product
    set in 2.6.2(3), pp. 115–117, for the change of order. *)
Theorem federer_4_3_10 :
  0 < delta -> delta <= 1 ->
  (forall y s, 0 < s -> B y s `<=` V ->
    (mu (B y s) <= (alpha * gamma * real_power s (n%:R-1+delta))%:E)%E) ->
  is_absolutely_continuous_measure (measure_restrict mu V) Leb ->
  (forall y : YT, V y -> at_slice y (slice y) /\ Flat (slice y)) /\
  (forall a b : YT, B (mid a b) (radius a b) `<=` V ->
    (FK (slice a-slice b) <= (modulus a b)%:E)%E).
Proof.
move=> hd _ hGrowth _.
have hL := (least_metric_lipschitz_bound hLeast).1.
have hMu := (@slice_holder_normal_variation_laws R h2 N n (k+j) U hU
  T hTN.1 f hf K hTN.2).1.
have hGamma (y : YT) : V y -> 0 <= gamma.
  move=> hy.
  have [r [hr hR]] := @metric_open_contains_closed_ball R YT V y hV hy.
  have h := le_trans (measure_nonnegative hMu _) (hGrowth y r hr hR).
  have hA := (euclidean_unit_ball_volumeE R n).2.
  have hp := real_power_strictly_positive (n%:R-1+delta) hr.
  rewrite lee_fin in h.
  have h' : 0 * real_power r (n%:R-1+delta) <= (alpha*gamma) * real_power r (n%:R-1+delta) by rewrite mul0r.
  rewrite (ler_pM2r hp) in h'.
  have h'' : alpha*0 <= alpha*gamma by rewrite mulr0.
  by rewrite (ler_pM2l hA) in h''.
have hBeta : 0 <= gamma -> 0 <= beta.
  move=> hG; apply: mulr_ge0 _ _.
  - exact: mulr_ge0 (mulr_ge0 (exprn_ge0 j hL) (real_power_nonnegative _ _)) hG.
  - by rewrite invr_ge0; exact: ltW hd.
have hAE := @federer_4_3_2_4 R h2 N n U hU f hf K L hLeast k TBook hTK hTF.
have hExtend y : V y -> at_slice y (slice y) /\ Flat (slice y).
  move=> hy.
  have hg := hGamma y hy.
  have [A [hA hAt]] := @slice_holder_extension R h2 N n k U hU K quotient slice hAE
    V hV beta delta (hBeta hg) hd
    (@slice_holder_ball_estimate R h2 N j k U hU K T hTN f hf L hLeast V gamma delta hg hd hGrowth)
    y hy.
  by rewrite (map_slice_at_eq hAt).
split; first exact: hExtend.
move=> a b hBall.
have [ha hb] := @slice_holder_midpoint_ball_endpoints R n a b.
have haV := hBall a ha.
have hbV := hBall b hb.
have hG := hGamma a haV.
have hTwo : 0 <= (2:R) by rewrite ler0n.
have hRad : 0 <= radius a b := divr_ge0 (real_seminorm_nonnegative hNY.1 (a-b)) hTwo.
have [s [hs hS]] := @slice_holder_midpoint_ball_margin R n V (mid a b) (radius a b) hV hRad hBall.
have hMod := mulr_ge0 (hBeta hG) (real_power_nonnegative (NY (a-b)) delta).
apply: (@slice_holder_flat_radial_bound R h2 N k U hU K
  (quotient a) (quotient b) (slice a) (slice b) _ s hMod hs (hExtend a haV).1 (hExtend b hbV).1).
move=> rho hr hrs.
exact: (@slice_holder_ball_estimate R h2 N j k U hU K T hTN f hf L hLeast V gamma delta
  hG hd hGrowth a b rho hr (hS rho (ltW hr) hrs)).
Qed.
End SliceHolderTheorem.
