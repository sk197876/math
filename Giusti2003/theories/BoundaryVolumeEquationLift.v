(** Giusti (2003), section 8.5 and equations (10.4), (10.61).
    A compact patch test gives the same signed equation on the full
    half-space when the fields agree on the patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP CurrentMapDifferential Hom Bilinear
  SymmetricForms EllipticSystemForms EllipticTestExtension
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction FiniteBorelProductRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP TotalScalarCutoff RestrictedTotalLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeEquationLift.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U V : set E).
Hypotheses (hVU : V `<=` U) (hV : measure_measurable Leb V).
Local Notation mu := (measure_restrict Leb U).
Local Notation nu := (measure_restrict Leb V).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation hn := (measure_restrict_is_measure hLeb V).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation d W theta := (@current_map_differential R m k W theta).
Variables (A A' : X -> S_m H R^o 2) (Du Du' : X -> H) (g g' : X -> Y).
Hypothesis hOn : forall x, V x -> A x = A' x /\ Du x = Du' x /\ g x = g' x.
Local Notation pair A G W theta := (fun x => elliptic_form_value (A x) (G x) (d W theta x)).
Local Notation load g theta := (fun x => dotY (g x) (theta x)).

Local Lemma giusti_10_3_supported_integral_extend (f : E -> R) b :
  (forall x, ~ V x -> f x = 0) -> I nu f b -> I mu f b.
Proof.
move=> hOff hf.
have e : measure_restrict mu V = nu :=
  @measure_restrict_nested_subset R E Leb U V hVU.
have eCut : total_scalar_cutoff V f = f.
  apply: funext=> x; case: (pselect (V x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hOff.
rewrite -e in hf.
have h := (@restricted_real_integral_cutoff_iff R E mu hm V f b%:E
  (@measure_restrict_measurable R E Leb U V hV)).1 hf.
by rewrite eCut in h.
Qed.

Theorem giusti_10_3_weak_volume_equation_extend_test :
  (forall theta, is_elliptic_system_test V theta -> exists a : R,
    I nu (pair A Du V theta) a /\ I nu (load g theta) a) ->
  forall theta, is_elliptic_system_test V theta -> exists a : R,
    I mu (load g' theta) a /\ I mu (pair A' Du' setT theta) a.
Proof.
move=> hWeak theta hTheta.
have [a [ha hb]] := hWeak theta hTheta.
have [K [_ [hKV hOff]]] := hTheta.2.
have [hOnV hOffD] := @elliptic_test_restricted_gradient R m k V theta hTheta.
have agree (f f' : E -> R) : (forall x, V x -> f x = f' x) -> I nu f a -> I nu f' a.
  move=> hEq hI.
  apply: (@measure_integral_almost_equal R E nu hn _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R E nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb V))=> x hx.
  exists ((f' x)%:E); rewrite !real_total_integrand_graph.
  by rewrite hEq.
exists a; split.
- apply: giusti_10_3_supported_integral_extend _ (agree _ _ _ hb).
  + move=> x hx.
    by rewrite (hOff x (fun h => hx (@hKV x h))) (bil0r (inner_bilinear hY)).
  by move=> x hx; rewrite (@hOn x hx).2.2.
apply: giusti_10_3_supported_integral_extend _ (agree _ _ _ ha).
- by move=> x hx; rewrite hOffD // (bil0r (elliptic_form_symmetric_bilinear (A' x)).1).
by move=> x hx; rewrite (@hOn x hx).1 (@hOn x hx).2.1 hOnV.
Qed.
End BoundaryVolumeEquationLift.
