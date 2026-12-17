(** Federer (1969), 4.3.18, p. 459. Positive dilation transports
    the Hausdorff current of an oriented submanifold with the
    identical unit vector at the corresponding point. In the
    diffeomorphism rule of 4.1.31, p. 391, the exterior factor
    r^m cancels its norm. The dilation is that of 4.2.8, p. 405. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  NormRegularity NormOpenDomainLaws NormDiffeomorphismUP NormDiffeomorphismComposition
  NormFiniteLinearBound GradedComponents ExteriorMaps ExteriorMapScaling ExteriorNorm
  CurrentCoefficientNorms CurrentSpaces CurrentDilation CurrentLipschitzPushforwardSmooth
  CurrentPushforwardSealed CurrentPushforwardDataIndependence
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldDiffeomorphismCurrentProper SubmanifoldDiffeomorphismOrientationUP
  SubmanifoldDiffeomorphismOrientationSealed SubmanifoldOrientationDiffeomorphism.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmanifoldOrientationDilation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation f r := (@current_dilation_map R n r).
Local Notation L r := (@current_dilation_hom R n r).
Local Notation Dil r hr T := (@current_dilation R h2 n m r hr T).

Local Lemma orientation_dilation_bounded r : norm_bounded_linear N N (L r).
Proof.
exact: (@norm_finite_linear_bounded R X X N N hN hN n
  (@coordinate_basis R n) (@coordinate_basisP R n) (L r)).
Qed.

(** Positive dilation is the whole-space diffeomorphism used in
    Federer (1969), 4.1.31, p. 391, and 4.3.18, p. 459. *)
Lemma orientation_dilation_diffeomorphism r : 0<r ->
  is_norm_diffeomorphism hN hN Full Full (f r) (f r^-1) 1%N.
Proof.
move=> hr.
apply: (@norm_linear_diffeomorphism R X X N N hN hN
  (L r) (L r^-1) 1%N (orientation_dilation_bounded r) (orientation_dilation_bounded r^-1)).
- by move=> x; exact: (@current_dilation_cancel R n r x hr).
- move=> x; have hr' : 0 < r^-1 by rewrite invr_gt0.
  have h := @current_dilation_cancel R n r^-1 x hr'.
  by rewrite invrK in h.
Qed.

(** Source for [submanifold_orientation_dilation]: the exact unit
    orientation of the scaled spatial fibre in Federer 4.3.18, p. 459. *)
Theorem submanifold_orientation_dilation (B : set X) r (hr : 0<r)
    (eta : set_type (B : set XT) -> VT) (T : C) :
  (0 < m)%N -> @is_euclidean_submanifold R n m 1%N B ->
  @is_submanifold_orienting_field R h2 n m B eta ->
  @is_submanifold_orientation_current R h2 n m Full hFull B eta T ->
  exists chi : set_type ((f r @` B) : set XT) -> VT,
    @is_submanifold_orienting_field R h2 n m (f r @` B) chi /\
    @is_submanifold_orientation_current R h2 n m Full hFull (f r @` B) chi (Dil r hr T) /\
    (forall b c, f r (set_val b) = set_val c -> chi c = eta b).
Proof.
move=> hm hB hEta hT.
pose hD := orientation_dilation_diffeomorphism hr.
pose chi := @SubmanifoldDiffeomorphismOrientation.value R h2 n m Full Full B (f r) (f r^-1)
  hD (subsetT B) hm eta hEta.
have [hFlat [hChi hAct]] := @submanifold_orientation_diffeomorphism_of_action
  R h2 n m Full Full B hFull hFull (f r) (f r^-1) hD (subsetT B) hB hm eta hEta T hT.
rewrite (@current_lipschitz_pushforward_smooth R h2 n n m Full Full hFull hFull (f r)
  _ _ (@current_dilation_smooth R n r)) in hAct.
have eImg : @CurrentPushforward.value R h2 n n m Full Full hFull hFull T (f r)
    (@norm_diffeomorphism_maps R X X N N hN hN Full Full (f r) (f r^-1) 1%N hD)
    (@current_dilation_smooth R n r)
    (@submanifold_diffeomorphism_current_proper R h2 n m Full Full hFull (f r) (f r^-1) hD T) = Dil r hr T.
  rewrite /current_dilation.
  exact: current_pushforward_data_independent.
rewrite eImg in hAct.
exists chi; split; first exact: submanifold_diffeomorphism_orientation_orients hChi.
split; first exact: hAct.
move=> b c ec.
have eValue := submanifold_diffeomorphism_orientation_value hChi (b:=b) (c:=c) ec.
fold chi in eValue.
rewrite eValue current_dilation_differential.
have hScale := @exterior_power_map_scale R X X (linear_id X) (hom_as_linear (L r)) r.
rewrite hScale; last by move=> x; rewrite hom_as_linearE -/(f r x) current_dilation_mapE.
rewrite exterior_power_map_identity exterior_norm_scale (submanifold_orienting_unit hEta b) mulr1.
by rewrite ger0_norm ?exprn_ge0 ?ltW // scalerA mulVf ?scale1r ?gt_eqF ?exprn_gt0.
Qed.
End SubmanifoldOrientationDilation.
