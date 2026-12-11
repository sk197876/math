(** Giusti (2003), section 8.5, p. 284, and equations (10.4)
    and (10.61). Restrict the original weak volume equation
    to the physical part of the chart by using the same
    compact test on the larger domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity NormRegularityOperations CurrentMapDifferential
  Hom Bilinear SymmetricForms EllipticSystemForms EllipticTestExtension
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP TotalScalarCutoff RestrictedTotalLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeEquationRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U V : set E).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hVU : V `<=` U) (hV : measure_measurable Leb V).
Local Notation mu := (measure_restrict Leb U).
Local Notation nu := (measure_restrict Leb V).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation hn := (measure_restrict_is_measure hLeb V).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation d W theta := (@current_map_differential R m k W theta).
Variables (A : X -> S_m H R^o 2) (Du : X -> H) (g : X -> Y).
Local Notation pair W theta := (fun x => elliptic_form_value (A x) (Du x) (d W theta x)).
Local Notation load theta := (fun x => dotY (g x) (theta x)).

Local Lemma giusti_10_3_supported_integral_restrict (f : E -> R) b :
  (forall x, ~ V x -> f x = 0) -> I mu f b -> I nu f b.
Proof.
move=> hOff hf.
have e : measure_restrict mu V = nu.
  have eUV : U `&` V = V.
    apply/seteqP; split=> x; first by move=> [_ hx].
    by move=> hx; split; [exact: @hVU x hx | exact: hx].
  by apply: funext=> S; rewrite /measure_restrict setIA eUV.
have eCut : total_scalar_cutoff V f = f.
  apply: funext=> x; case: (pselect (V x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hOff.
rewrite -e.
apply: (@restricted_real_integral_cutoff_iff R E mu hm V f b%:E
  (@measure_restrict_measurable R E Leb U V hV)).2.
by rewrite eCut.
Qed.

Theorem giusti_10_3_weak_volume_equation_restrict :
  (forall theta, is_elliptic_system_test U theta -> exists a : R,
    I mu (pair U theta) a /\ I mu (load theta) a) ->
  forall theta, is_elliptic_system_test V theta -> exists a : R,
    I nu (pair V theta) a /\ I nu (load theta) a.
Proof.
move=> hWeak theta hTheta.
have [hWhole _] := @elliptic_test_whole_extension R m k V theta hTheta.
have hLarge : is_elliptic_system_test U theta.
  split.
  - move=> l.
    exact: (@norm_class_open_restriction R X Y NX NY GX GY setT U theta l
      (fun _ _ => Logic.I) hU (hWhole l)).
  have [K [hK [hKV hOff]]] := hTheta.2.
  by exists K; split=> //; split; first exact: subset_trans hKV hVU.
have [a [ha hb]] := hWeak theta hLarge.
have [hOnV hOffD] := @elliptic_test_restricted_gradient R m k V theta hTheta.
have [hOnU _] := @elliptic_test_restricted_gradient R m k U theta hLarge.
exists a; split.
- have h0 : I mu (pair setT theta) a.
    apply: (@measure_integral_almost_equal R E mu hm _ _ _ ha).
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
    exists ((pair setT theta x)%:E); rewrite !real_total_integrand_graph.
    by rewrite hOnU.
  have h1 : I nu (pair setT theta) a.
    apply: giusti_10_3_supported_integral_restrict h0=> x hx.
    by rewrite hOffD // (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
  apply: (@measure_integral_almost_equal R E nu hn _ _ _ h1).
  apply: (@measure_almost_everywhere_mono R E nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb V))=> x hx.
  exists ((pair setT theta x)%:E); rewrite !real_total_integrand_graph.
  by rewrite hOnV.
have [K [_ [hKV hOff]]] := hTheta.2.
apply: giusti_10_3_supported_integral_restrict hb=> x hx.
have h0 := hOff x (fun h => hx (@hKV x h)).
by rewrite h0 (bil0r (inner_bilinear hY)).
Qed.

Theorem giusti_10_3_volume_equation_on_test_patch :
  (forall theta, is_elliptic_system_test V theta -> exists a : R,
    I mu (load theta) a /\ I mu (pair setT theta) a) ->
  forall theta, is_elliptic_system_test V theta -> exists a : R,
    I nu (pair V theta) a /\ I nu (load theta) a.
Proof.
move=> hWeak theta hTheta.
have [a [hb ha]] := hWeak theta hTheta.
have [hOnV hOffD] := @elliptic_test_restricted_gradient R m k V theta hTheta.
exists a; split.
- have h1 : I nu (pair setT theta) a.
    apply: giusti_10_3_supported_integral_restrict ha=> x hx.
    by rewrite hOffD // (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
  apply: (@measure_integral_almost_equal R E nu hn _ _ _ h1).
  apply: (@measure_almost_everywhere_mono R E nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb V))=> x hx.
  exists ((pair setT theta x)%:E); rewrite !real_total_integrand_graph.
  by rewrite hOnV.
have [K [_ [hKV hOff]]] := hTheta.2.
apply: giusti_10_3_supported_integral_restrict hb=> x hx.
have h0 := hOff x (fun h => hx (@hKV x h)).
by rewrite h0 (bil0r (inner_bilinear hY)).
Qed.
End BoundaryVolumeEquationRestriction.
