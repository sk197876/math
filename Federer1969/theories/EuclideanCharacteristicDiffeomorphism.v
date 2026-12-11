(** Federer (1969), 4.1.31, p. 391:
    the actual global C1 coordinate change
    sends E^n restricted to A to
    plus or minus E^n restricted to
    its image. The sign is determined
    on all of connected R^n, even
    when the original open A is
    disconnected. Reuse the preceding oriented
    current image theorem, not a new
    Jacobian or change-of-variables construction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormClassOneUP NormRegularity
  NormDiffeomorphismUP NormLocalLipschitzScalarProduct InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading FiniteCoordinates FiniteExteriorPowers CurrentCoefficientNorms CurrentSpaces
  EuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationIntegralLaws SubmanifoldOrientationActionScale
  SubmanifoldOrientationCurrentLocallyFlat SubmanifoldDiffeomorphismCurrentProper
  SubmanifoldDiffeomorphismOrientationUP SubmanifoldDiffeomorphismOrientationSealed
  SubmanifoldOrientationDiffeomorphism CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic FlatCurrentsUP
  NormGlobalDiffeomorphismTopology HomeomorphismUP
  EuclideanTopOrientationGeometry EuclideanTopOrientationCurrent
  TopDegreeDiffeomorphismSignUP TopDegreeDiffeomorphismSignSealed
  TopDegreeDiffeomorphismOrientation HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopCharacteristicImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Hypothesis hPositive : (0<n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n n)).
Variables f g : X->X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX Full Full f g 1%N.
Let hImage := @norm_diffeomorphism_maps R X X NX NX hNX hNX
  Full Full f g 1%N hD.
Let hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX Full f
  ((@norm_class_firstP R X X NX NX hNX hNX Full f).1
    (norm_diffeomorphism_forward_class hD)).
Let hHomeomorphism := @norm_global_diffeomorphism_homeomorphism
  R X X NX NX hNX hNX f g 1%N hD.
Local Notation s := (@TopDegreeDiffeomorphismSign.value R h2 n hPositive f g hD).
Let hSign := @TopDegreeDiffeomorphismSign.laws R h2 n hPositive f g hD.
Variable A : set X.
Hypothesis hOpen : @open XT A.
Let hA := @euclidean_distribution_measure_open R n A hOpen.
Let hOpenImage := @homeomorphism_with_inverse_open_map XT XT f g
  hHomeomorphism A hOpen.
Let hImageA := @euclidean_distribution_measure_open R n (f @` A) hOpenImage.
Local Notation T := (@euclidean_characteristic_current R h2 n A hA).
Local Notation S := (@euclidean_characteristic_current R h2 n (f @` A) hImageA).
Let hFlat := @euclidean_open_characteristic_locally_flat R h2 n hPositive A hOpen.
Let hProper := @submanifold_diffeomorphism_current_proper R h2 n n
  Full Full hFull f g hD T.
Local Notation Image := (@CurrentLipschitzPushforward.value R h2 n n n
  Full Full hFull hFull f hImage hLocal T hFlat hProper).

(** Source for [euclidean_characteristic_diffeomorphism_sign]:
    the global orientation multiplier used
    in the Gauss--Green coordinate argument
    of 4.1.31, p. 391,
    is always plus or minus one. *)
Theorem euclidean_characteristic_diffeomorphism_sign : s= 1 \/ s= -1.
Proof. exact hSign.1. Qed.

(** Source for [euclidean_characteristic_diffeomorphism]:
    the actual C1 image of E^n
    restricted to A in 4.1.31,
    p. 391, has the single global
    orientation sign. Properness and local
    flatness are derived internally. No
    connectedness, mass, normality, Hausdorff-finiteness
    or orientation-preservation premise is added.
    The stronger open-set statement also
    covers the printed bounded open set. *)
Theorem euclidean_characteristic_diffeomorphism : Image=s*:S.
Proof.
pose zeta := fun _ : set_type (A : set XT)=>(top : VT).
have hZeta := @euclidean_open_standard_orienting_field R h2 n A hOpen.
have hManifold := @euclidean_open_top_submanifold R h2 n hPositive A hOpen.
pose hBU := fun (x : X) (_ : A x)=>Logic.I.
pose hFinite := fun (K : set XT) (hK : compact K) (_ : K `<=` Full)=>
  @euclidean_top_local_hausdorff_finite R n A K hK.
have hAction := @euclidean_open_characteristic_orientation_action
  R h2 n hPositive A hOpen.
pose chi := @SubmanifoldDiffeomorphismOrientation.value R h2 n n
  Full Full A f g hD hBU hPositive zeta hZeta.
have hChi := @SubmanifoldDiffeomorphismOrientation.laws R h2 n n
  Full Full A f g hD hBU hPositive zeta hZeta.
have hImageActions := @submanifold_orientation_diffeomorphism_values R h2 n n
  Full Full A hFull hFull f g hD hBU hManifold hFinite hPositive
  zeta hZeta T hAction.
pose hOldFlat := @submanifold_orientation_current_locally_flat R h2 n n
  Full hFull A zeta T hBU hManifold hFinite hZeta hAction.
have hProofs := @current_lipschitz_pushforward_proof_independent R h2 n n n
  Full Full hFull hFull f hImage hLocal T hFlat hOldFlat hProper hProper.
have hActualImage : @is_submanifold_orientation_current R h2 n n
    Full hFull (f @` A) chi Image.
  rewrite hProofs; exact hImageActions.2.
have hField := @top_degree_diffeomorphism_image_field_sign R h2 n
  f A s chi hSign hChi.
rewrite hField in hActualImage.
have hTarget := @euclidean_open_characteristic_orientation_action R h2 n
  hPositive (f @` A) hOpenImage.
have hScaled := @submanifold_orientation_current_action_scale R h2 n n
  Full hFull (f @` A)
  (fun _ : set_type ((f @` A) : set XT)=>(top : VT)) S s hTarget.
exact: (@submanifold_orientation_current_unique R h2 n n Full hFull
  (f @` A) (fun _ : set_type ((f @` A) : set XT)=>s*:top)
  Image (s*:S) hActualImage hScaled).
Qed.
End TopCharacteristicImage.
