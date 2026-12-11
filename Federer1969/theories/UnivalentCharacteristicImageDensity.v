(** Federer (1969), 4.1.28, p. 386. On a measurable subset
    of a univalent chart, 4.1.25 gives the normalized actual
    differential word as the density of the characteristic image.
    All other points of the full fibre have zero summand. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps
  ExteriorGrading ExteriorMaps FiniteExteriorPowers EuclideanLinearJacobian
  EuclideanCartesianLinear EuclideanDifferentialOrientation
  EuclideanDifferentialOrientationContinuity InnerUnitNormalization
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentDensityAction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentBoundedCharacteristicFlat CurrentBoundedCharacteristicCurrent
  EuclideanCharacteristicCurrent CurrentLipschitzLebesgueActionDensity
  CompactSummableMultivectors CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentAreaFibreDensityMeasurable
  CurrentAreaFibreSingleSupport CurrentAreaFibreOutsideSupport CurrentLipschitzHausdorffAction
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionExtensionSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP HausdorffMeasure EuclideanLebesgueDimensions
  LipschitzUP LipschitzBasic CoveringFamilyUP RectifiableChartDifferentialSigns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnivalentDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation MX := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation MY := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation V := (exterior_power Y m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R MY m).
Variable (f : X -> Y) (A : set X).
Hypothesis hLip : @is_metric_lipschitz R MX MY setT f.
Hypothesis hInj : forall x z, A x -> A z -> f x = f z -> x = z.
Hypothesis hA : measure_measurable L A.
Hypothesis hBound : @metric_set_bounded R MX A.
Local Notation hLocal := (@metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT f hLip).
Local Notation push := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hX hY f (fun _ _ => Logic.I) hLocal).
Local Notation cell := (@euclidean_characteristic_current R h2 m A hA).
Local Notation hFlat := (@current_bounded_characteristic_flat R h2 m A hA hBound).

(** Source for [univalent_characteristic_image_density]: the
    characteristic image action used for each of the two signs in
    4.1.28, p. 386, from the full fibre formula of 4.1.25,
    p. 383. No lower Lipschitz bound on f is required. *)
Theorem univalent_characteristic_image_density :
  exists w : Y -> V,
    @is_current_density_action R h2 n m H w (push cell hFlat) /\
    measure_almost_everywhere H [set y |
      (~ (f @` A) y -> w y = 0) /\
      forall x, A x -> f x = y -> forall D : Hom X Y,
        has_norm_differential NX NY setT f x D -> injective D ->
        w y = euclidean_differential_orientation D].
Proof.
have [z [hz [hCell _]]] := @current_bounded_characteristic_current_exists
  R h2 m A hA hBound.
pose raw := @compact_summable_multivector_ambient_value R h2 m m FullX hX z.
pose input := @compact_summable_multivector_current R h2 m m FullX hX z.
pose hInput := @current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX z.
pose u := @CurrentAreaNormalisedImage.value R m n f raw.
pose eta := @CurrentAreaFibreDensity.value R h2 X n m f u.
pose w := @PartialFunctionExtension.value Y V eta 0%R.
have hw := @PartialFunctionExtension.laws Y V eta 0%R.
have hRaw x : raw x = @CharacteristicFunction.value R X A x *: top.
  pose xp : current_domain R m FullX := exist _ x (mem_set Logic.I).
  have hi := @compact_summable_multivector_ambient_inside R h2 m m FullX hX z xp.
  change (raw x = @compact_summable_multivector_value R h2 m m FullX hX z xp) in hi.
  rewrite hi (@hz xp); reflexivity.
have hOff x : ~ A x -> raw x = 0.
  move=> hx; by rewrite hRaw (characteristic_off_set (@CharacteristicFunction.laws R X A) hx) scale0r.
have hPush := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullX FullY hX hY f (fun _ _ => Logic.I) hLocal input cell hInput hFlat hCell.
exists w; split.
- rewrite -hPush; exact: (@current_lipschitz_hausdorff_action R h2 m n z f hLip w hw).
have hDomain := measurable_function_domain
  (@current_area_fibre_density_measurable R h2 m n z f hLip).
apply: (measure_almost_everywhere_mono (@hausdorff_measure_is_measure R MY m) _ hDomain)
  => y [v hv].
have hwv : w y = v := hw y v hv.
have hSum := (@CurrentAreaFibreDensity.laws R h2 X n m f u y v).1 hv.
split.
- move=> hy; rewrite hwv.
  exact: (@current_area_fibre_outside_support R h2 m n f raw A y v hOff hy hSum).
move=> x hx hxy D hD hi; rewrite hwv.
have hJ := (@euclidean_linear_jacobian_top_positive R m n D).2 hi.
have hAt : partial_function_graph u x (euclidean_differential_orientation D).
  apply: (@CurrentAreaNormalisedImage.laws R m n f raw x _).2.
  exists D; split; first exact: hD.
  split; first exact: lt0r_neq0 hJ.
  rewrite /current_area_normalised_image_coefficient hRaw
    (characteristic_on_set (@CharacteristicFunction.laws R X A) hx) scale1r.
  exact: esym (@rectifiable_chart_orientation_quotient R m n D).
apply: (@current_area_fibre_sum_single_support R h2 X n m f u
  y v x (euclidean_differential_orientation D) hSum hxy hAt).
move=> z' v' hz'y hzx hGraph.
have hz' : ~ A z'.
  move=> hzA; have heq := @hInj z' x hzA hx (eq_trans hz'y (esym hxy)).
  by rewrite heq eqxx in hzx.
have [D' [_ [_ hFormula]]] := (@CurrentAreaNormalisedImage.laws R m n f raw z' v').1 hGraph.
by rewrite -hFormula /current_area_normalised_image_coefficient (hOff z' hz') linear0 scaler0.
Qed.
End UnivalentDensity.
