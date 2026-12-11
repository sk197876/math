(** Federer (1969), 4.1.31, p. 391:
    an original class-one diffeomorphism
    carries the oriented Hausdorff current
    of B to that of
    f(B) with an orienting field.
    All selected fields and currents
    remain behind their independent opaque
    interfaces. No new caller field
    or current-representation premise is required. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldDiffeomorphismDomain
  NormDiffeomorphismSubmanifoldImage SubmanifoldDiffeomorphismHausdorffFinite
  SubmanifoldDiffeomorphismCurrentProper SubmanifoldDiffeomorphismOrientationUP
  SubmanifoldDiffeomorphismOrientationSealed SubmanifoldOrientationCurrentLocallyFlat
  SubmanifoldOrientationDiffeomorphismPushforward CurrentLipschitzPushforwardSealed
  FlatCurrentsUP OrientedHausdorffActionRequiresFiniteMass HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OriginalOrientationImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variables U V B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hV : forall y,V y->norm_domain_interior NX V y.
Variables f g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hFinite : forall K : set XT,compact K->K `<=` U->
  (@hausdorff_measure R XT m (B `&` K)< +oo)%E.
Hypothesis hPositive : (0<m)%N.
Variable zeta : set_type (B : set XT) -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Let chi := @SubmanifoldDiffeomorphismOrientation.value R h2 n m
  U V B f g hD hBU hPositive zeta hZeta.
Let hChi := @SubmanifoldDiffeomorphismOrientation.laws R h2 n m
  U V B f g hD hBU hPositive zeta hZeta.
Let hC := @norm_diffeomorphism_submanifold_image R n m U V B f g hD hBU hB.
Let hCV := @submanifold_diffeomorphism_image_in_domain R n U V B f g hD hBU.
Let hFiniteC := @submanifold_diffeomorphism_local_hausdorff_finite R n m
  U V B f g hD hBU hFinite.
Let hOrient := submanifold_diffeomorphism_orientation_orients hChi.
Let hImage := @norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD.
Let hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX U f
  ((@norm_class_firstP R X X NX NX hNX hNX U f).1
    (norm_diffeomorphism_forward_class hD)).
Local Notation Proper := (fun A => @submanifold_diffeomorphism_current_proper R h2 n m
  U V hU f g hD A).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_submanifold_orientation_current R h2 n m U hU B zeta T.
Let hFlat := @submanifold_orientation_current_locally_flat R h2 n m U hU
  B zeta T hBU hB hFinite hZeta hT.
Local Notation Image := (@CurrentLipschitzPushforward.value R h2 n n m
  U V hU hV f hImage hLocal T hFlat (Proper T)).

(** Source for [submanifold_orientation_diffeomorphism]:
    the literal existence and image
    assertion on p. 391 in
    4.1.31. The independently specified
    transported field is obtained internally
    and the equality concerns the
    actual original image current on
    every target test. *)
Theorem submanifold_orientation_diffeomorphism :
  exists field : set_type ((f @` B) : set XT) -> VT,
    @is_submanifold_orienting_field R h2 n m (f @` B) field /\
    @is_submanifold_orientation_current R h2 n m V hV (f @` B) field Image.
Proof.
exists chi; split; first exact hOrient.
have hEqual := @submanifold_orientation_diffeomorphism_pushforward R h2 n m
  U V B hU hV f g hD hBU hB hFinite zeta hZeta chi hChi hPositive T hT.
rewrite hEqual.
exact: (@SubmanifoldOrientationCurrent.laws R h2 n m V hV (f @` B) chi
  hCV hC hFiniteC hOrient).
Qed.

(** Source for [submanifold_orientation_diffeomorphism_values]:
    the orientation on f(B) in
    4.1.31, p. 391, may
    retain every normalized actual differential
    value of the original orientation,
    rather than only its almost-everywhere
    current representative. *)
Theorem submanifold_orientation_diffeomorphism_values :
  @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta chi /\
  @is_submanifold_orientation_current R h2 n m V hV (f @` B) chi Image.
Proof.
split; first exact hChi.
have hEqual := @submanifold_orientation_diffeomorphism_pushforward R h2 n m
  U V B hU hV f g hD hBU hB hFinite zeta hZeta chi hChi hPositive T hT.
rewrite hEqual.
exact: (@SubmanifoldOrientationCurrent.laws R h2 n m V hV (f @` B) chi
  hCV hC hFiniteC hOrient).
Qed.
(** Source for [submanifold_orientation_diffeomorphism_of_action]:
    Federer 4.1.31, p. 391. If the oriented Hausdorff integral defines
    a current on the source, its image under a class-one diffeomorphism
    is the oriented Hausdorff current on the image. The source action
    on cutoff coordinate forms supplies the finiteness used on p. 389. *)
Theorem submanifold_orientation_diffeomorphism_of_action :
  exists flat : @is_locally_flat_current R h2 n m U hU T,
    @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta chi /\
    @is_submanifold_orientation_current R h2 n m V hV (f @` B) chi
      (@CurrentLipschitzPushforward.value R h2 n n m
        U V hU hV f hImage hLocal T flat (Proper T)).
Proof.
have hSource := @oriented_hausdorff_action_requires_local_finiteness
  R h2 n m U B hU zeta T (submanifold_orienting_unit hZeta) hT.
pose flat := @submanifold_orientation_current_locally_flat R h2 n m U hU
  B zeta T hBU hB hSource hZeta hT.
exists flat. split; first exact hChi.
have hEqual := @submanifold_orientation_diffeomorphism_pushforward R h2 n m
  U V B hU hV f g hD hBU hB hSource zeta hZeta chi hChi hPositive T hT.
rewrite hEqual.
exact: (@SubmanifoldOrientationCurrent.laws R h2 n m V hV (f @` B) chi
  hCV hC (@submanifold_diffeomorphism_local_hausdorff_finite R n m
     U V B f g hD hBU hSource) hOrient).
Qed.
End OriginalOrientationImage.
