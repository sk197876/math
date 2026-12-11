(** Giusti (2003), section 10.4, equation (10.57).
    Restrict the divergence equation to an open subdomain. The
    gradients of its compact tests vanish off that subdomain. *)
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

Section BoundaryDivergenceEquationRestriction.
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
Local Lemma giusti_10_57_supported_integral_restrict (f : E -> R) b :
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

Local Notation pair A F W theta := (fun x => elliptic_form_value (A x) (F x) (d W theta x)).

Local Lemma giusti_10_57_pairing_restrict (A : X -> S_m H R^o 2) (F : X -> H) theta a :
  is_elliptic_system_test U theta -> is_elliptic_system_test V theta ->
  I mu (pair A F U theta) a -> I nu (pair A F V theta) a.
Proof.
move=> hLarge hTheta ha.
have [hOnV hOffD] := @elliptic_test_restricted_gradient R m k V theta hTheta.
have [hOnU _] := @elliptic_test_restricted_gradient R m k U theta hLarge.
have h0 : I mu (pair A F setT theta) a.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ ha).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exists ((pair A F setT theta x)%:E); rewrite !real_total_integrand_graph.
  by rewrite hOnU.
have h1 : I nu (pair A F setT theta) a.
  apply: giusti_10_57_supported_integral_restrict h0=> x hx.
  by rewrite hOffD // (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
apply: (@measure_integral_almost_equal R E nu hn _ _ _ h1).
apply: (@measure_almost_everywhere_mono R E nu hn _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb V))=> x hx.
exists ((pair A F setT theta x)%:E); rewrite !real_total_integrand_graph.
by rewrite hOnV.
Qed.

Theorem giusti_10_57_weak_divergence_equation_restrict
    (A B : X -> S_m H R^o 2) (F f : X -> H) :
  (forall theta, is_elliptic_system_test U theta -> exists a : R,
    I mu (pair A F U theta) a /\ I mu (pair B f U theta) a) ->
  forall theta, is_elliptic_system_test V theta -> exists a : R,
    I nu (pair A F V theta) a /\ I nu (pair B f V theta) a.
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
exists a; split.
- exact: giusti_10_57_pairing_restrict hLarge hTheta ha.
exact: giusti_10_57_pairing_restrict hLarge hTheta hb.
Qed.
End BoundaryDivergenceEquationRestriction.
