(** MK2, Lemma 7.6. The stationary distribution gives the
    test integral on each open domain of the differentiable representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormClassOneUP Bilinear CurrentMapDifferential EllipticSystemForms
  MeasureUP MeasureSubsetIntegral AdmissibleDeformationRectifiableRestriction MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality RestrictedIntegralIdentity
  SummableRealFunctionUP.
From MK2 Require Import EllipticOperators EllipticRestriction DirichletSystemStationarity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RepresentativeStationarity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation D := (@current_map_differential R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U V : set X).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x)
  (hUmeas : measure_measurable Leb (U : set T)) (hUV : U `<=` V).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb U).

Theorem mk2_7_6_representative_stationarity (dG : H -> Hom H R^o)
    (F Df : X -> H) (f : X -> Y) :
  @mk2_6_2_L_action R m k V hV V dG F 0 ->
  is_norm_class_one_field NX NY U f Df ->
  measure_almost_everywhere mu [set x : T | Df x=F x] ->
  forall theta, is_elliptic_system_test U theta ->
    is_measure_subset_integral Leb U
      (real_total_integrand (fun x => dG (D U f x) (D U theta x))) 0%:E.
Proof.
move=> hSta hF hAE theta hTheta.
have hLocal := @mk2_6_3_L_restrict R m k U V hU hV hUV V dG F 0 hSta.
rewrite (lin0 (hom_linear _)) in hLocal.
have hLocal' : @mk2_6_2_L_action R m k U hU U dG F 0.
  apply: (@mk2_6_3_L_common_domain R m k U hU V U dG F F 0 _ _ hLocal).
  - apply/seteqP; split=> x hx; last by split; [exact: hUV hx.1|exact: hx.1].
    by split; exact: hx.2.
  by move=> x hx.
have hI := @mk2_7_6_distribution_stationarity_system_test R m k U hU hUmeas
  dG F hLocal' theta hTheta.
apply: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hUmeas).1.
apply: (@measure_integral_almost_equal R T mu hm _ _ _ hI).
have hOn := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have hBoth := @measure_almost_everywhere_and R T mu hm _ _ hAE hOn.
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hBoth)=> x [he hx].
have eD := @current_map_differential_unique R m k U f x (Df x)
  (norm_class_one_differential hF hx).
exists (dG (F x) (D U theta x))%:E.
by rewrite !real_total_integrand_graph eD he.
Qed.
End RepresentativeStationarity.
