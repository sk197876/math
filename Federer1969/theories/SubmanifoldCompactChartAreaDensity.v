(** Federer (1969), 4.1.25, p.383,
    in the proof of 4.1.31(1):
    on the interior of an injective
    compact coordinate chart the actual full-fibre
    density is the normalized actual differential
    top vector. Zero source terms outside
    the compact source remain in the
    original fibre and retain their partial domains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import ExteriorMapNormContinuity NormBoundedLinearTopology
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenTopology NormDifferentialLocal NormDifferentialEnlarge
  NormCoordinateSystemUP InnerNorm InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLinearJacobian EuclideanCartesianLinear ExteriorGrading ExteriorMaps FiniteExteriorPowers
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity InnerUnitNormalization
  CharacteristicFunctionUP CharacteristicFunctionSealed PartialFunctionUP
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed CurrentAreaNormalisedImageLaws
  CurrentAreaFibreSumUP CurrentAreaFibreDensitySealed CurrentAreaFibreSinglePoint
  MetricClosedBalls SubmanifoldCompactChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CompactChartAreaDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Variables U B : set X.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Local Notation A := (@metric_closed_ball R SI c r).
Local Notation V := ([set u : SI | @mdist R SI c u<r]).
Variable raw : S->exterior_power S m.
Hypothesis hRaw : forall u,raw u=@CharacteristicFunction.value R S A u*:
  e_lambda (@coordinate_basis R m) (ord_tuple m).
Variable D : S->Hom S X.
Hypothesis hD : is_norm_class_one_field NS NX V0 psi D.
Hypothesis hInjective : forall u,V0 u -> injective (D u).
Local Notation Summand := (@CurrentAreaNormalisedImage.value R m n F raw).
Local Notation Eta := (@CurrentAreaFibreDensity.value R h2 S n m F Summand).

(** Source for [submanifold_compact_chart_area_value]:
    every originally defined target value on
    the open chart image equals the
    same actual chart orientation. No
    undefined derivative is assigned a default value.
    See Federer 4.1.25, p. 383. *)
Theorem submanifold_compact_chart_area_value (a : S) (ha : V a) v :
  partial_function_graph Eta (F a) v ->
  v=euclidean_differential_orientation (D a).
Proof.
move=> hEta.
have haA : A a := ltW ha.
have haZ := compact_coordinate_source_compact_inside hPatch haA.
have haV0 := compact_coordinate_source_subset hPatch haZ.
have hV : @open (real_norm_metric_space hNS) V.
  apply: (@inner_norm_openP R S (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) V).1.
  exact (@metric_open_ball_open R SI c r).
have hInterior : norm_domain_interior NS V a.
  apply: (@norm_domain_interior_neighbourhood R S NS hNS V a).2.
  exact: (open_nbhs_nbhs (conj hV ha)).
have hVV0 : V `<=` V0.
  move=> u hu; exact: (compact_coordinate_source_subset hPatch
    (compact_coordinate_source_compact_inside hPatch (ltW hu))).
have hDerivativeLocal := @norm_differential_restrict R S X NS NX V0 V psi a (D a)
  hVV0 hInterior (norm_class_one_differential hD haV0).
have hDerivativeF := @norm_differential_domain_agreement R S X NS NX hNS V psi F a (D a)
  (fun u hu=>esym (compact_coordinate_inverse_extension_agreement hPatch (ltW hu))) hDerivativeLocal.
have hDerivative := @norm_differential_enlarge R S X NS NX V (fun _=>True) F a (D a)
  (fun _ _=>Logic.I) hDerivativeF.
have hJacPositive := (euclidean_linear_jacobian_top_positive (D a)).2 (@hInjective a haV0).
have hJacNonzero : euclidean_linear_jacobian m (D a)!=0 := lt0r_neq0 hJacPositive.
have hRawA : raw a=e_lambda (@coordinate_basis R m) (ord_tuple m).
  by rewrite hRaw (characteristic_on_set (@CharacteristicFunction.laws R S A) haA) scale1r.
have hCoefficient : current_area_normalised_image_coefficient raw a (D a)=
    euclidean_differential_orientation (D a).
  rewrite /current_area_normalised_image_coefficient hRawA exterior_power_map_e_lambda
    /euclidean_differential_orientation /inner_unit_normalization.
  rewrite euclidean_linear_jacobian_top_word.
  reflexivity.
have hTerm : partial_function_graph Summand a (euclidean_differential_orientation (D a)).
  rewrite -hCoefficient.
  exact: (@current_area_normalised_image_at_differential R m n F raw a (D a)
    hDerivative hJacNonzero).
have hRest : forall u w,F u=F a -> u!=a -> partial_function_graph Summand u w -> w=0.
  move=> u w hu hDifferent hValue.
  have huOutside : ~A u.
    move=> huA.
    have huV0 := compact_coordinate_source_subset hPatch
      (compact_coordinate_source_compact_inside hPatch huA).
    have hEqual := congr1 phi (eq_trans
      (esym (compact_coordinate_inverse_extension_agreement hPatch huA))
      (eq_trans hu (compact_coordinate_inverse_extension_agreement hPatch haA))).
    rewrite (norm_coordinate_cancel (compact_coordinate_original_chart hPatch) huV0)
      (norm_coordinate_cancel (compact_coordinate_original_chart hPatch) haV0) in hEqual.
    by move: hDifferent; rewrite hEqual eqxx.
  have [L [_ [_ hFormula]]] := (@CurrentAreaNormalisedImage.laws R m n F raw u w).1 hValue.
  rewrite -hFormula /current_area_normalised_image_coefficient hRaw
    (characteristic_off_set (@CharacteristicFunction.laws R S A) huOutside)
    scale0r linear0 scaler0.
  reflexivity.
exact: (@current_area_fibre_single_point R h2 S n m F Summand (F a) v a
  (euclidean_differential_orientation (D a))
  ((@CurrentAreaFibreDensity.laws R h2 S n m F Summand (F a) v).1 hEta)
  (erefl (F a)) hTerm hRest).
Qed.
End CompactChartAreaDensity.
