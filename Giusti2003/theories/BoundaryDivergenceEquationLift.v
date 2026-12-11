(** Giusti (2003), section 10.4, equation (10.57).
    Write the divergence identity for a test supported on a
    smaller patch using the measure of the larger patch. *)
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

Section BoundaryDivergenceEquationLift.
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
Local Lemma giusti_10_57_supported_integral_extend (f : E -> R) b :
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

Local Notation pair A G W theta := (fun x => elliptic_form_value (A x) (G x) (d W theta x)).

Local Lemma giusti_10_57_pairing_extend (A A' : X -> S_m H R^o 2) (F F' : X -> H) theta a :
  (forall x, V x -> A x=A' x /\ F x=F' x) ->
  is_elliptic_system_test V theta ->
  I nu (pair A F V theta) a -> I mu (pair A' F' setT theta) a.
Proof.
move=> hAgree hTheta hI.
have [hOn hOff] := @elliptic_test_restricted_gradient R m k V theta hTheta.
have hJ : I nu (pair A' F' setT theta) a.
  apply: (@measure_integral_almost_equal R E nu hn _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R E nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb V))=> x hx.
  have [hA hF] := hAgree x hx.
  exists ((pair A' F' setT theta x)%:E); rewrite !real_total_integrand_graph.
  by rewrite hOn // hA hF.
apply: giusti_10_57_supported_integral_extend _ hJ=> x hx.
by rewrite hOff // (bil0r (elliptic_form_symmetric_bilinear (A' x)).1).
Qed.

Theorem giusti_10_57_weak_divergence_equation_extend_test
    (A A' B B' : X -> S_m H R^o 2) (F F' f f' : X -> H) :
  (forall x, V x -> A x=A' x /\ F x=F' x) ->
  (forall x, V x -> B x=B' x /\ f x=f' x) ->
  (forall theta, is_elliptic_system_test V theta -> exists a : R,
    I nu (pair A F V theta) a /\ I nu (pair B f V theta) a) ->
  forall theta, is_elliptic_system_test V theta -> exists a : R,
    I mu (pair A' F' setT theta) a /\ I mu (pair B' f' setT theta) a.
Proof.
move=> hAF hBf hWeak theta hTheta.
have [a [ha hb]] := hWeak theta hTheta.
exists a; split.
- exact: giusti_10_57_pairing_extend hAF hTheta ha.
exact: giusti_10_57_pairing_extend hBf hTheta hb.
Qed.
End BoundaryDivergenceEquationLift.
