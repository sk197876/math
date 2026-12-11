(** Federer (1969), 4.1.25, p.383,
    supporting the compact chart in 4.1.31:
    the original unsigned compact source has
    an actual compact summable representative,
    and its actual image has the
    preceding full-fibre Hausdorff action. Every
    representative and flatness witness is internal. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CoveringFamilyUP
  Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers CurrentSpaces CurrentDomain
  EuclideanCharacteristicCurrent EuclideanLebesgueDimensions MetricDiameter
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  CurrentLipschitzLebesgueActionDensity CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic FlatCurrentsUP LipschitzUP LipschitzBasic
  CurrentBoundedCharacteristicCurrent CurrentBoundedCharacteristicFlat
  CharacteristicFunctionSealed CurrentAreaNormalisedImageSealed CurrentAreaFibreDensitySealed
  CurrentAreaFibreDensityMeasurable CurrentLipschitzHausdorffAction CurrentDensityAction
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionExtensionUP PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CharacteristicChartHausdorffAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation S := (R_n R m).
Local Notation X := (R_n R n).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullS := (fun _ : S=>True).
Local Notation FullX := (fun _ : X=>True).
Local Notation hFullS := (fun (u : S) (_ : True)=>norm_full_domain_interior NS u).
Local Notation hFullX := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation W := (@compact_summable_multivector_space R h2 m m FullS hFullS).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m FullS hFullS).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Variable A : set S.
Hypothesis hA : measure_measurable (@euclidean_lebesgue_measure R m) A.
Hypothesis hBound : @metric_set_bounded R (inner_metric_space (@euclidean_inner_productP R m)) A.
Variable F : S->X.
Hypothesis hLip : @is_metric_lipschitz R
  (inner_metric_space (@euclidean_inner_productP R m))
  (inner_metric_space (@euclidean_inner_productP R n)) setT F.
Local Notation Source := (@euclidean_characteristic_current R h2 m A hA).
Local Notation hFlat := (@current_bounded_characteristic_flat R h2 m A hA hBound).
Local Notation hLocal := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNS) (real_norm_metric_space hNX) FullS F hLip).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullS FullX hFullS hFullX F (fun _ _=>Logic.I) hLocal Source hFlat).
Local Notation Eta := (fun xi : W => @CurrentAreaFibreDensity.value R h2 S n m F
  (@CurrentAreaNormalisedImage.value R m n F (raw xi))).

(** Source for [characteristic_chart_hausdorff_action]:
    original Ω and density-image laws yield
    the full-fibre action for the same
    actual unsigned characteristic current. Undefined
    fibre terms retain the original partial domain.
    See Federer 4.1.25, p. 383. *)
Theorem characteristic_chart_hausdorff_action :
  exists xi : W,
    (forall u,raw xi u=@CharacteristicFunction.value R S A u*:
      e_lambda (@coordinate_basis R m) (ord_tuple m)) /\
    exists w : X->exterior_power X m,
      is_partial_function_total_extension (Eta xi) w /\
      measure_almost_everywhere H [set x | partial_function_domain (Eta xi) x] /\
      @is_current_density_action R h2 n m H w Q.
Proof.
have [xi [hValues [hSource hSize]]] := @current_bounded_characteristic_current_exists
  R h2 m A hA hBound.
have hRaw : forall u,raw xi u=@CharacteristicFunction.value R S A u*:
    e_lambda (@coordinate_basis R m) (ord_tuple m).
  move=> u.
  pose q : current_domain R m FullS := exist _ u (mem_set Logic.I).
  have hInside := @compact_summable_multivector_ambient_inside R h2 m m FullS hFullS xi q.
  change (raw xi u=@compact_summable_multivector_value R h2 m m FullS hFullS xi q) in hInside.
  exact: (eq_trans hInside (hValues q)).
pose w := @PartialFunctionExtension.value X (exterior_power X m) (Eta xi) 0%R.
have hW := @PartialFunctionExtension.laws X (exterior_power X m) (Eta xi) 0%R.
have hDomain := measurable_function_domain
  (@current_area_fibre_density_measurable R h2 m n xi F hLip).
pose hXi := @current_lipschitz_lebesgue_action_density_flat R h2 m m FullS hFullS xi.
have hSame := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullS FullX hFullS hFullX F (fun _ _=>Logic.I) hLocal
  (@compact_summable_multivector_current R h2 m m FullS hFullS xi) Source hXi hFlat hSource.
have hAction := @current_lipschitz_hausdorff_action R h2 m n xi F hLip w hW.
rewrite hSame in hAction.
exists xi; split; first exact: hRaw.
exists w; split; first exact: hW.
split; first exact: hDomain.
exact: hAction.
Qed.
End CharacteristicChartHausdorffAction.
