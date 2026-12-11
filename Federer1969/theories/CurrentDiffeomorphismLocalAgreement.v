(** Federer (1969), 4.1.31, p. 391:
    compact localization before transporting
    an original orientation current.
    Agreement on the inverse image
    of an original target test
    implies agreement of the actual
    image actions. Properness follows from
    the given diffeomorphism, not a
    new caller premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology lra.
From Federer Require Import Bilinear Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentSupportGeometry CurrentSupportAgreement
  FlatCurrentsUP FlatCurrentUnion CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic SubmanifoldDiffeomorphismCurrentProper.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DiffeomorphismLocalAgreement.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U V : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hV : forall y,V y->norm_domain_interior NX V y.
Variables f g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Local Notation CU := (@current_space R h2 n U hU m).
Local Notation CV := (@current_space R h2 n V hV m).
Local Notation Image := (@norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD).
Let hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX U f
  ((@norm_class_firstP R X X NX NX hNX hNX U f).1
    (norm_diffeomorphism_forward_class hD)).
Local Notation LocalFlat := (@is_locally_flat_current R h2 n m U hU).
Local Notation Proper := (fun A => @submanifold_diffeomorphism_current_proper R h2 n m U V hU f g hD A).
Local Notation Push := (@CurrentLipschitzPushforward.value R h2 n n m U V hU hV
  f Image hLocal).

(** Source for [current_diffeomorphism_local_image_agreement]:
    the original compact localization in
    the image formula of 4.1.31,
    p. 391. The two currents
    need only be locally flat;
    neither has a mass or
    compact-support premise. The test and
    source neighbourhood remain the original ones. *)
Theorem current_diffeomorphism_local_image_agreement
    (T S : CU) (hT : LocalFlat T) (hS : LocalFlat S)
    (phi : @current_test_space R h2 n V hV m) (W : set X) :
  @open XT W ->
  (forall psi : @current_test_space R h2 n U hU m,
    @current_test_support R h2 n m U hU psi `<=` W ->
    @current_value R h2 n U hU m T psi=@current_value R h2 n U hU m S psi) ->
  (forall y,@current_test_support R h2 n m V hV phi y -> W (g y)) ->
  @current_value R h2 n V hV m (Push T hT (Proper T)) phi=
  @current_value R h2 n V hV m (Push S hS (Proper S)) phi.
Proof.
move=> hW hAgree hPreimage.
pose D := (-1:R)*:S+T.
pose hFlatD := @locally_flat_current_linear_combination R h2 n m U hU
  (-1:R) S T hS hT.
have hSource := @current_support_difference_agreement R h2 n m U hU T S W
  hW hAgree.
have hZero : @current_value R h2 n V hV m (Push D hFlatD (Proper D)) phi=0.
  apply: current_test_disjoint_support_zero=> y hY hPhi.
  have [x hx hXY] := @current_lipschitz_pushforward_support R h2 n n m U V hU hV
    f Image hLocal D hFlatD (Proper D) y hY.
  have hDifference : @current_support R h2 n U hU m (T-S) x.
    by move: hx; rewrite /D scaleN1r addrC.
  have hOutside := @hSource x hDifference.
  apply: hOutside.2.
  have hHere := hPreimage y hPhi.
  rewrite -hXY (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
    U V f g 1%N hD x hOutside.1) in hHere.
  exact hHere.
have hLinear := @current_lipschitz_pushforward_linear R h2 n n m U V hU hV
  f Image hLocal (-1:R) S T hS hT (Proper S) (Proper T) (Proper D).
pose E := @current_point_evaluation R h2 n m V hV phi.
have hEvaluation := congr1 (fun A : CV => E A) hLinear.
rewrite (linD (hom_linear E)) (linZ (hom_linear E)) in hEvaluation.
change (@current_value R h2 n V hV m (Push D hFlatD (Proper D)) phi=
  (-1)*@current_value R h2 n V hV m (Push S hS (Proper S)) phi+
  @current_value R h2 n V hV m (Push T hT (Proper T)) phi) in hEvaluation.
rewrite hZero in hEvaluation; lra.
Qed.
End DiffeomorphismLocalAgreement.
