(** Federer (1969), 4.1.31, p. 391:
    the compact unit-orientation case of
    the original full-fibre density in
    4.1.30. Injectivity leaves one
    nonzero summand on the image
    of the original compact field.
    Source exceptions have a Hausdorff-null
    image. Their partial graph values
    are not filled in. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import AssociatedSubspace ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormClassOneCompactLipschitz NormLocalLipschitzScalarProduct
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorMaps ExteriorNorm
  CurrentCoefficientNorms CurrentMapDifferential SmoothCompactSet LipschitzUP
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureAlmostUP
  MeasureAlmostBasic HausdorffMeasure HausdorffRestrictedLipschitz
  MeasureApproximateTangentUP MeasureRestriction
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableImageDensity CurrentRectifiableImageDensityDomain
  CurrentRectifiableImageOutside CurrentAreaFibreSingleSupport
  CurrentUnitTangentDiffeomorphismSummand.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnitTangentImageDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R XI m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation Vector := (exterior_power X m).
Variables U V : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variables f g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Variable K : smooth_compact_set hNX U.
Variable xi : X -> Vector.
Hypothesis hXi : @is_current_rectifiable_field R h2 n m U K xi.
Local Notation W := (current_rectifiable_field_locus xi).
Local Notation u := (@CurrentRectifiableNormalisedImage.value R n n m W f xi).
Local Notation eta := (@current_rectifiable_image_density R h2 n n m W f xi).

(** Source for [current_unit_tangent_diffeomorphism_image_density]:
    the actual density of the
    compact image current in 4.1.31,
    p. 391. The target field
    is specified only on the
    image of the compact nonzero
    locus and is zero elsewhere.
    No global Lipschitz or global
    finite-mass hypothesis is added. *)
Theorem current_unit_tangent_diffeomorphism_image_density
    (w : X -> Vector) :
  (forall x,W x->EN (xi x) = 1) ->
  (forall x,W x->
    let v := exterior_power_map
      (hom_as_linear (@current_map_differential R n n U f x)) m (xi x) in
    w (f x)=(EN v)^-1*:v) ->
  (forall y,~(f @` W) y->w y=0) ->
  measure_almost_everywhere H [set y | exists v,
    partial_function_graph eta y v /\ w y=v].
Proof.
move=> hUnit hOn hOff.
pose Good := [set x | simple (xi x) /\
  measure_approximate_tangent_cone hNX (measure_restrict H W) m x=
    [set v | FedererSimple.T (xi x) v]].
pose Bad := W `\` Good.
have hBad : H Bad=0 := current_rectifiable_field_tangent hXi.
have hWK : W `<=` smooth_compact_carrier K :=
  @current_rectifiable_locus_in_compact R h2 n m U K xi hXi.
have hWU x : W x->U x.
  move=> hX; exact: (@smooth_compact_in_domain R X NX hNX U K x (@hWK x hX)).
have hClass := (@norm_class_firstP R X X NX NX hNX hNX U f).1
  (norm_diffeomorphism_forward_class hD).
have [L [hL hLip]] := @norm_class_one_compact_lipschitz R X X NX NX hNX hNX
  U (smooth_compact_carrier K) f hClass
  (smooth_compact_in_domain K) (smooth_compact_is_compact K).
have hLipInner : @is_metric_lipschitz_bound R XI XI
    (smooth_compact_carrier K) f L.
  split; first exact hLip.1.
  move=> x y hx hy.
  change (NX (f x-f y)<=L*NX (x-y)).
  exact: (hLip.2 x y hx hy).
have hImageBad : H (f @` Bad)=0.
  have hBound := @hausdorff_lipschitz_on_bound R XI XI
    (smooth_compact_carrier K) f L m Bad hLipInner
    (fun x hx => @hWK x hx.1).
  rewrite hBad mule0 in hBound.
  apply/eqP; rewrite eq_le (measure_nonnegative (@hausdorff_measure_is_measure R XI m)) andbT.
  exact hBound.
have hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX
  U f hClass.
have hDomain := @current_rectifiable_image_density_conull_domain R h2 n n m
  U hU K xi f hXi hLocal.
have hExceptional : H ((~` partial_function_domain eta) `|` (f @` Bad))=0.
  exact: (@measure_null_union R XI H (@hausdorff_measure_is_measure R XI m)
    (~` partial_function_domain eta) (f @` Bad) hDomain hImageBad).
apply: (@measure_null_subset R XI H (@hausdorff_measure_is_measure R XI m)
  (~` [set y | exists v,partial_function_graph eta y v /\ w y=v])
  ((~` partial_function_domain eta) `|` (f @` Bad)))=> //.
move=> y hNot.
apply: contrapT=> hOutside.
have hDomainY : partial_function_domain eta y.
  apply: contrapT=> hNo; apply: hOutside; by left.
have [v hEta] := hDomainY.
apply: hNot; exists v; split; first exact hEta.
case: (pselect ((f @` W) y))=> hImage.
- have [x hX hXY] := hImage.
  have hGood : Good x.
    apply: contrapT=> hBadX; apply: hOutside; right.
    exists x; first by split.
    exact hXY.
  pose z := exterior_power_map
    (hom_as_linear (@current_map_differential R n n U f x)) m (xi x).
  have hAt : partial_function_graph u x ((EN z)^-1*:z) :=
    @current_unit_tangent_diffeomorphism_summand R h2 n m U V W f g hD xi x
      hX (@hWU x hX) hGood.1 (@hUnit x hX) hGood.2.
  have hOther q a : f q=y->q!=x->partial_function_graph u q a->a=0.
    move=> hQ hDifferent hA.
    case: (pselect (W q))=> hQW.
    + have hEqual : q=x.
        have hImages : f q=f x := eq_trans hQ (esym hXY).
        have hInverse := congr1 g hImages.
        rewrite (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
          U V f g 1%N hD q (@hWU q hQW))
          (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
          U V f g 1%N hD x (@hWU x hX)) in hInverse.
        exact hInverse.
      exfalso; exact: (negP hDifferent) (introT eqP hEqual).
    + have hZero : partial_function_graph u q 0.
        apply: (@CurrentRectifiableNormalisedImage.laws R n n m W f xi q 0).2.
        left; by split.
      exact: (partial_function_single_valued hA hZero).
  have hSum := (@current_rectifiable_image_density_graph R h2 n n m W f xi y v).1 hEta.
  have hValue := @current_area_fibre_sum_single_support R h2 XI n m f u y v x
    ((EN z)^-1*:z) hSum hXY hAt hOther.
  rewrite hValue -hXY; exact: (@hOn x hX).
- have hZero := @current_rectifiable_image_density_outside R h2 n n m W f xi y hImage.
  have hValue : v=0 := partial_function_single_valued hEta hZero.
  by rewrite hValue (@hOff y hImage).
Qed.
End UnitTangentImageDensity.
