(** Federer (1969), 4.1.31, p. 391:
    a class-one diffeomorphism carries
    the original orientation current to
    the Hausdorff current of its
    image with the transported orientation.
    Work on one compact inverse
    test locus at a time.
    The whole source need not
    have finite Hausdorff measure or
    finite current mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormLocalLipschitzScalarProduct InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorMaps
  ExteriorNorm CurrentCoefficientNorms CurrentMapDifferential
  CurrentSpaces CurrentEvaluation CurrentSupportGeometry SmoothCompactSet
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationBasic
  SubmanifoldOrientationExtension SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldOrientationAmbientAction
  SubmanifoldOrientationCompactModel SubmanifoldOrientationCurrentLocallyFlat
  SubmanifoldDiffeomorphismDomain NormDiffeomorphismSubmanifoldImage
  SubmanifoldDiffeomorphismHausdorffFinite SubmanifoldDiffeomorphismCurrentProper
  SubmanifoldDiffeomorphismOrientationUP FlatCurrentsUP FlatCurrentScalarClosure
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardSealed CurrentDiffeomorphismLocalAgreement
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableSourceUP CurrentRectifiableSimpleDensityFlat
  CurrentRectifiableSourceLocalAgreement CurrentRectifiableImageAlmostAction
  CurrentRectifiableImageOpenAction CurrentUnitTangentDiffeomorphismImageDensity
  HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OrientationDiffeomorphismPushforward.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Vectors := (exterior_power X m).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variables U V B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hV : forall y,V y->norm_domain_interior NX V y.
Variables f g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hFinite : forall K : set XT,compact K->K `<=` U->
  (@hausdorff_measure R XT m (B `&` K)< +oo)%E.
Variable zeta : set_type (B : set XT) -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Local Notation C := (f @` B).
Variable chi : set_type (C : set XT) -> VT.
Hypothesis hChi : @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta chi.
Let hC := @norm_diffeomorphism_submanifold_image R n m U V B f g hD hBU hB.
Let hCV := @submanifold_diffeomorphism_image_in_domain R n U V B f g hD hBU.
Let hFiniteC := @submanifold_diffeomorphism_local_hausdorff_finite R n m
  U V B f g hD hBU hFinite.
Let hChiOrientation := submanifold_diffeomorphism_orientation_orients hChi.
Local Notation Target := (@SubmanifoldOrientationCurrent.value R h2 n m V hV C chi
  hCV hC hFiniteC hChiOrientation).
Let hImage := @norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD.
Let hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX U f
  ((@norm_class_firstP R X X NX NX hNX hNX U f).1
    (norm_diffeomorphism_forward_class hD)).
Local Notation Proper := (fun A => @submanifold_diffeomorphism_current_proper R h2 n m
  U V hU f g hD A).

(** Source for [submanifold_orientation_diffeomorphism_pushforward]:
    the complete original current identity
    in 4.1.31, p. 391.
    Source local Hausdorff finiteness is
    exactly that needed to define
    the preceding orientation current.
    Target local finiteness, local flatness
    and support properness are consequences.
    The transported field retains its
    all-point normalized differential values. *)
Theorem submanifold_orientation_diffeomorphism_pushforward
    (hPositive : (0<m)%N)
    (T : @current_space R h2 n U hU m)
    (hT : @is_submanifold_orientation_current R h2 n m U hU B zeta T) :
  @CurrentLipschitzPushforward.value R h2 n n m U V hU hV f hImage hLocal
    T (@submanifold_orientation_current_locally_flat R h2 n m U hU B zeta T
      hBU hB hFinite hZeta hT) (Proper T)=Target.
Proof.
pose hFlatT := @submanifold_orientation_current_locally_flat R h2 n m U hU B zeta T
  hBU hB hFinite hZeta hT.
have [a [hAOn [hAOff _]]] := @submanifold_orientation_measurable_extension R h2 n m
  C chi hC hChiOrientation.
have hTargetAction := @submanifold_orientation_current_ambient_action R h2 n m
  V hV C chi a Target hC hAOn hAOff
  (@SubmanifoldOrientationCurrent.laws R h2 n m V hV C chi
    hCV hC hFiniteC hChiOrientation).
apply: (@current_values_extensional R h2 n m V hV)=> phi.
have [JTarget hPhi] := smooth_test_support_bound
  (@current_smooth_space_laws R h2 n V hV m) phi.
have [hJCompact hJU] := @norm_diffeomorphism_inverse_compact R n U V f g hD
  (smooth_compact_carrier JTarget) (smooth_compact_is_compact JTarget)
  (smooth_compact_in_domain JTarget).
pose J := @Build_smooth_compact_set R X NX hNX U
  (g @` smooth_compact_carrier JTarget) hJU hJCompact.
have [K [xi [S [W [hXi [hS [hFlatS [hLocus [hOn [hW [hJW [hWK hAgree]]]]]]]]]]]] :=
  @submanifold_orientation_compact_model R h2 n m U B hU zeta hB hFinite
    hZeta T hT J.
pose hFlat := @current_rectifiable_simple_density_flat R h2 n m U hU K xi S hXi hS.
have hLocalS : @is_locally_flat_current R h2 n m U hU S.
  move=> gamma; exact: (@flat_current_scalar_multiplier R h2 n m U hU gamma S hFlat).
have hInverseSupport y : @current_test_support R h2 n m V hV phi y->W (g y).
  move=> hY; apply: (@hJW (g y)); exists y; first exact: (@hPhi y hY).
  reflexivity.
have hImageAgreement := @current_diffeomorphism_local_image_agreement R h2 n m U V
  hU hV f g hD T S hFlatT hLocalS phi W hW hAgree hInverseSupport.
have hCompactAgreement := @current_lipschitz_pushforward_compact R h2 n n m U V
  hU hV f hImage hLocal S hLocalS (Proper S) hFlat.
rewrite hCompactAgreement in hImageAgreement.
pose Locus := current_rectifiable_field_locus xi.
pose s := @CharacteristicFunction.value R X (f @` Locus).
pose hScalar := @CharacteristicFunction.laws R X (f @` Locus).
have hOne y (hy : (f @` Locus) y) : s y = 1 :=
  @characteristic_on_set R X (f @` Locus) s hScalar y hy.
have hZero y (hy : ~(f @` Locus) y) : s y = 0 :=
  @characteristic_off_set R X (f @` Locus) s hScalar y hy.
pose w (y : X) := s y*:a y.
have hUnit x : Locus x->EN (xi x) = 1.
  move=> hX; have hInside : (B `&` smooth_compact_carrier K) x by rewrite -hLocus.
  pose b : set_type (B : set XT) := exist _ x (mem_set hInside.1).
  rewrite (@hOn b hInside.2); exact: submanifold_orienting_unit hZeta b.
have hTransport x : Locus x->
    let v := exterior_power_map
      (hom_as_linear (@current_map_differential R n n U f x)) m (xi x) in
    w (f x)=(EN v)^-1*:v.
  move=> hX; have hInside : (B `&` smooth_compact_carrier K) x by rewrite -hLocus.
  pose b : set_type (B : set XT) := exist _ x (mem_set hInside.1).
  have hCPoint : C (f x) by exists x; first exact hInside.1.
  pose c : set_type (C : set XT) := exist _ (f x) (mem_set hCPoint).
  have hImageLocus : (f @` Locus) (f x) by exists x.
  rewrite /w (@hOne (f x) hImageLocus) scale1r (hAOn c)
    (@hOn b hInside.2).
  exact: (@submanifold_diffeomorphism_orientation_value R h2 n m U B f zeta chi
    hChi b c (erefl (f x))).
have hOff y : ~(f @` Locus) y->w y=0.
  move=> hY; by rewrite /w (@hZero y hY) scale0r.
have hAE := @current_unit_tangent_diffeomorphism_image_density R h2 n m
  U V hU f g hD K xi hXi w hUnit hTransport hOff.
have hAmbientImage := @current_rectifiable_image_almost_action R h2 n n m
  U hU K xi S hXi hS f hLocal w hAE.
have hOpenImage := @current_rectifiable_image_open_action R h2 n n m U V hU hV
  f hImage hLocal S hFlat w hAmbientImage.
have hFields y : @current_test_support R h2 n m V hV phi y->w y=a y.
  move=> hY.
  case: (pselect (C y))=> hCY.
  - have hBack : B (g y) := @submanifold_diffeomorphism_inverse_in_manifold
      R n U V B f g hD hBU y hCY.
    have hKBack := @hWK (g y) (@hInverseSupport y hY).
    have hLocusBack : Locus (g y) by rewrite /Locus hLocus; split.
    have hImageLocus : (f @` Locus) y.
      exists (g y); first exact hLocusBack.
      exact: (@norm_diffeomorphism_right_inverse R X X NX NX hNX hNX
        U V f g 1%N hD y hY.1).
    by rewrite /w (@hOne y hImageLocus) scale1r.
  - by rewrite /w (hAOff y hCY) scaler0.
have hFinal := @current_rectifiable_source_local_agreement R h2 n m V
  (@current_test_support R h2 n m V hV phi) hV w a
  (@CurrentFlatLipschitzPushforward.value R h2 n n m U V hU hV
    f hImage hLocal S hFlat) Target hOpenImage hTargetAction hFields phi
  (fun y hy=>hy).
exact: (eq_trans hImageAgreement hFinal).
Qed.
End OrientationDiffeomorphismPushforward.
