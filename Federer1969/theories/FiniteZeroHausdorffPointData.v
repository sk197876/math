(** Zero-degree extension checks for Federer (1969),
    4.1.28, pp. 384–385. The printed
    approximate tangent in 3.2.16 is introduced
    for positive degree. These supporting laws
    concern the project's existing exact zero-degree
    extension and do not remove that original
    range convention. Use the preceding counting
    measure and zero-rectifiability laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ZeroDimensionalCoefficients
  ExteriorGrading ExteriorPowers ExteriorNorm SimpleZeroDegree GrassmannSubspaces
  GrassmannSimpleUnitRepresentative AssociatedSubspace CurrentCoefficientNorms
  CurrentDiracDensity CurrentZeroDegreeExteriorLaws CurrentSimpleVectorEuclideanNorm
  RectifiableSetUP RectifiableDensityTangent RectifiableTangentPlaneUP
  MeasureApproximateTangentUP HausdorffMeasure HausdorffCountingMeasure
  CountingMeasure CountingPair PointMassMeasure CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureCharacteristicIntegral SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hausdorff_zero_every_set_measurable]:
    the actual H^0 is counting measure,
    2.10.2(1), p. 171, supporting the
    zero-degree boundary tests of 4.1.28. *)
Lemma hausdorff_zero_every_set_measurable (R : realType) (X : metricType R) (A : set X) :
  measure_measurable (@hausdorff_measure R X 0%N) A.
Proof.
have hMeasure : @hausdorff_measure R X 0%N=@counting_measure R X.
  apply: funext=> S; exact: hausdorff_zero_counting_measure.
rewrite hMeasure; exact: counting_measure_measurable.
Qed.

(** Source for [hausdorff_zero_distinct_pair_integral]:
    integrate an arbitrary actual scalar function
    on two distinct unit atoms, using
    only the original characteristic and signed
    integral arithmetic, 2.4.4–5, pp. 82–83. *)
Theorem hausdorff_zero_distinct_pair_integral (R : realType) (X : metricType R)
    (a b : X) (f : X -> R) :
  a!=b -> is_measure_integral
    (measure_restrict (@hausdorff_measure R X 0%N) ([set a] `|` [set b]))
    (real_total_integrand f) (f a+f b)%R%:E.
Proof.
move=> hAB.
pose H := @hausdorff_measure R X 0%N.
pose B := [set a] `|` [set b].
pose gamma := measure_restrict H B.
have hH := @hausdorff_measure_is_measure R X 0%N.
have hGamma : is_measure gamma := measure_restrict_is_measure hH B.
pose ca := @CharacteristicFunction.value R X [set a].
pose cb := @CharacteristicFunction.value R X [set b].
have hCA := @CharacteristicFunction.laws R X [set a].
have hCB := @CharacteristicFunction.laws R X [set b].
have hMassA : gamma [set a]= 1%E.
  rewrite /gamma /measure_restrict.
  have hSet : B `&` [set a]=[set a].
    apply/seteqP; split=> x; first by move=> [_ hx].
    by move=> hx; split; first left.
  rewrite hSet; exact: (@hausdorff_zero_singleton R X a).
have hMassB : gamma [set b]= 1%E.
  rewrite /gamma /measure_restrict.
  have hSet : B `&` [set b]=[set b].
    apply/seteqP; split=> x; first by move=> [_ hx].
    by move=> hx; split; first right.
  rewrite hSet; exact: (@hausdorff_zero_singleton R X b).
have hIA := @measure_characteristic_integral R X gamma hGamma [set a] ca hCA
  (@measure_restrict_measurable R X H B [set a]
    (@hausdorff_zero_every_set_measurable R X [set a])).
have hIB := @measure_characteristic_integral R X gamma hGamma [set b] cb hCB
  (@measure_restrict_measurable R X H B [set b]
    (@hausdorff_zero_every_set_measurable R X [set b])).
rewrite hMassA in hIA; rewrite hMassB in hIB.
have hA := @real_total_integral_scale R X gamma hGamma ca 1 (f a) hIA.
have hB := @real_total_integral_scale R X gamma hGamma cb 1 (f b) hIB.
rewrite mulr1 in hA; rewrite mulr1 in hB.
have hSum := real_total_integral_add hGamma hA hB.
have hInside : measure_almost_everywhere gamma B.
  exact: (@measure_restrict_outside_null R X H hH B (~` B) (fun x hx => hx)).
apply: (measure_integral_almost_equal hGamma hSum).
apply: (measure_almost_everywhere_mono hGamma _ hInside)=> x hX.
have hValue : f a*ca x+f b*cb x=f x.
  case: hX=> hXA.
  - change (x = a) in hXA; subst x.
    have hNot : ~[set b] a.
      move=> h; apply: (negP hAB); apply/eqP; exact: h.
    by rewrite /ca /cb (characteristic_on_set hCA erefl) (characteristic_off_set hCB hNot)
      mulr1 mulr0 addr0.
  - change (x = b) in hXA; subst x.
    have hNot : ~[set a] b.
      move=> h; apply: (negP hAB); apply/eqP; exact: (esym h).
    by rewrite /ca /cb (characteristic_off_set hCA hNot) (characteristic_on_set hCB erefl)
      mulr0 mulr1 add0r.
exists (f x)%:E; split.
- apply/real_total_integrand_graph.
  change ((f a * ca x + f b * cb x)%R%:E = (f x)%:E).
  by rewrite hValue.
- by apply/real_total_integrand_graph.
Qed.

(** Source for [zero_dimensional_hausdorff_point_mass]:
    the entire original R^0 consists of
    its sole point. Its H^0 is
    exactly the existing unit point measure,
    supporting actual zero-degree endpoint checks.
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Lemma zero_dimensional_hausdorff_point_mass (R : realType) :
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R 0%N)) 0%N=
    @point_mass R (R_n R 0%N) 0.
Proof.
apply: funext=> A; case: (pselect (A 0))=> hA.
- have hSet : A=[set (0 : R_n R 0%N)].
    apply/seteqP; split=> x; rewrite (zero_coordinate_vector x); by [].
  rewrite (@point_mass_in R (R_n R 0%N) 0 A hA) hSet.
  exact: hausdorff_zero_singleton.
- have hSet : A=set0.
    apply/seteqP; split=> x; last by case.
    rewrite (zero_coordinate_vector x)=> hx; exact: False_ind _ (hA hx).
  rewrite (@point_mass_out R (R_n R 0%N) 0 A hA) hSet.
  exact: (measure_empty (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R 0%N)) 0%N)).
Qed.

(** Source for [finite_zero_carrier_unit_tangent]:
    the existing zero-degree tangent extension
    of the finite rectifiable-set theorem has
    the exterior unit as its associated
    vector. This supports the zero-extension tests
    and makes no claim that 3.2.16
    originally introduced zero tangents.
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Theorem finite_zero_carrier_unit_tangent (R : realType) (h2 : (1+1:R)!=0) n
    (B : set (R_n R n)) :
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) 0%N) B ->
  @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R n))
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) 0%N) 0%N B ->
  measure_almost_everywhere_on (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) 0%N) B [set x |
    measure_approximate_tangent_cone
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (measure_restrict (@hausdorff_measure R
        (inner_metric_space (@euclidean_inner_productP R n)) 0%N) B) 0%N x=
      [set z | FedererSimple.T (@current_scalar_multivector_unit R n) z]].
Proof.
move=> hB hRect.
have hFull := (@federer_3_2_19 R 0%N n B hRect hB).1.
have hH := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) 0%N.
rewrite /measure_almost_everywhere_on in hFull *.
apply: (@measure_null_subset R _ _ hH _ _ _ hFull)=> x [hBX hNot].
split; first exact: hBX.
move=> [_ [P hPlane]]; apply: hNot.
have [v [hSimple [_ hAssociated]]] := @grassmann_simple_unit_representative R h2
  (R_n R n) (@euclidean_inner_product R n) (@euclidean_inner_productP R n) 0%N P.
have hUnit : v=@current_scalar_multivector_unit R n := (simple_zero_iff v).1 hSimple.
have hSets : [set z | grassmann_val P z] =
    [set z | FedererSimple.T (@current_scalar_multivector_unit R n) z].
  subst v; apply: funext=> z; apply: propext.
  exact: (iff_sym (hAssociated z)).
exact: (eq_trans hPlane hSets).
Qed.
