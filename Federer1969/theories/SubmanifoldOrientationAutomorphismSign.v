(** Federer (1969), 4.3.18, p. 459. The positive-time block is
    carried to itself by simultaneous time and space dilations.
    The sign of the image is determined by the two orientations
    of a connected manifold, 4.1.31, p. 389. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormRegularity NormDiffeomorphismUP NormClassOneUP NormLocalLipschitzScalarProduct
  EuclideanSubmanifoldUP HausdorffMeasure CurrentCoefficientNorms CurrentSpaces CurrentProperSupport
  CurrentPushforwardSealed CurrentPushforwardDataIndependence
  CurrentLipschitzPushforwardSmooth SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentLocallyFlat
  SubmanifoldDiffeomorphismCurrentProper SubmanifoldOrientationDiffeomorphism
  SubmanifoldOrientationConnected SubmanifoldOrientationIntegralLaws
  SubmanifoldOrientationActionScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmanifoldOrientationAutomorphismSign.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variables U B : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hBC : @connected XT B.
Hypothesis hFinite : forall K : set XT, compact K -> K `<=` U ->
  (@hausdorff_measure R XT m (B `&` K) < +oo)%E.
Hypothesis hPos : (0<m)%N.
Variable zeta : set_type (B : set XT) -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Local Notation C := (@current_space R h2 n U hU m).
Variable S : C.
Hypothesis hS : @is_submanifold_orientation_current R h2 n m U hU B zeta S.
Variables f g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hN hN U U f g 1%N.
Hypothesis hf : norm_class_all_orders hN hN U f.
Hypothesis eB : f @` B = B.
Local Notation Range := (@norm_diffeomorphism_maps R X X N N hN hN U U f g 1%N hD).

(** Source for [submanifold_orientation_automorphism_sign]: the image
    in the dilation identity of Federer 4.3.18, p. 459, by transport
    of the orientation current as in 4.1.31, p. 391. *)
Lemma submanifold_orientation_automorphism_sign
    (hP : @is_current_proper_on_support R h2 n n m U hU U S f Range) :
  let Image := @CurrentPushforward.value R h2 n n m U U hU hU S f Range hf hP in
  Image = S \/ Image = -S.
Proof.
pose hLocal := @norm_class_one_locally_metric_lipschitz R X X N N hN hN U f
  ((@norm_class_firstP R X X N N hN hN U f).1 (norm_diffeomorphism_forward_class hD)).
pose hFlat := @submanifold_orientation_current_locally_flat R h2 n m U hU
  B zeta S hBU hB hFinite hZeta hS.
pose hProper := @submanifold_diffeomorphism_current_proper R h2 n m U U hU f g hD S.
have [eta [hEta hAction]] := @submanifold_orientation_diffeomorphism R h2 n m U U B
  hU hU f g hD hBU hB hFinite hPos zeta hZeta S hS.
rewrite (@current_lipschitz_pushforward_smooth R h2 n n m U U hU hU
  f Range hLocal hf S hFlat hProper) in hAction.
pose Image := @CurrentPushforward.value R h2 n n m U U hU hU S f Range hf hP.
have eImage : @CurrentPushforward.value R h2 n n m U U hU hU S f Range hf hProper = Image :=
  @current_pushforward_data_independent R h2 n n m U U hU hU S f Range Range hf hf hProper hP.
rewrite eImage in hAction.
move: eta hEta hAction; rewrite eB=> eta hEta hAction.
have [eEta|eEta] := @submanifold_orientations_at_most_two R h2 n m B zeta eta hZeta hEta hBC;
  rewrite eEta in hAction.
  left; exact: (@submanifold_orientation_current_unique R h2 n m U hU B zeta Image S hAction hS).
right.
have hScaled := @submanifold_orientation_current_action_scale R h2 n m U hU B zeta S (-1) hS.
have eField : (fun b => (-1:R)*:zeta b) = (fun b => -zeta b).
  by apply: funext=> b; rewrite scaleN1r.
rewrite scaleN1r eField in hScaled.
exact: (@submanifold_orientation_current_unique R h2 n m U hU B _ Image (-S) hAction hScaled).
Qed.
End SubmanifoldOrientationAutomorphismSign.
