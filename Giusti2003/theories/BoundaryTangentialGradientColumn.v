(** Giusti (2003), section 10.2, equation (10.21). The value of a
    tangential derivative agrees almost everywhere with the corresponding
    column of the preceding gradient. Its square moment is bounded by the
    full gradient square moment on the same patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates InnerNorm InnerMetric RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP EuclideanLebesgueDimensions RegularityHomColumns
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryLocalWeakDerivativeUnique.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialGradientColumn.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation W s := (has_weak_derivative hU (gt_one_coordinate_multiindex s)).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma giusti_10_21_weak_gradient_column (s : 'I_m) (u v : X -> Y) (F : X -> H) :
  (forall j, W s (fun x => u x j) (fun x => v x j)) ->
  (forall j, W s (fun x => u x j) (fun x => F x (e s) j)) ->
  measure_almost_everywhere mu [set x : T | v x=F x (e s)].
Proof.
move=> hv hF.
have hEq j := @giusti_10_3_local_weak_derivative_unique R m U hU hUM 1%N
  (gt_one_coordinate_multiindex s) (fun x => u x j) (fun x => v x j) (fun x => F x (e s) j) (hv j) (hF j).
have hAll := @measure_almost_everywhere_countable R T 'I_k mu hm setT
    (fun j => [set x : T | v x j = F x (e s) j]) (@countableP _ setT) (fun j _ => hEq j).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAll)=> x hx.
change (v x=F x (e s)); apply/ffunP=> j; exact: hx j Logic.I.
Qed.

Theorem giusti_10_21_weak_gradient_column_square (s : 'I_m) (u v : X -> Y) (F : X -> H) a b :
  (forall j, W s (fun x => u x j) (fun x => v x j)) ->
  (forall j, W s (fun x => u x j) (fun x => F x (e s) j)) ->
  I (fun x => (NY (v x))^+2) a -> I (fun x => (NH (F x))^+2) b -> a <= b.
Proof.
move=> hv hF ha hb.
have hEq := @giusti_10_21_weak_gradient_column s u v F hv hF.
rewrite -lee_fin.
apply: (@measure_integral_monotone R T mu hm _ _ _ _ ha hb).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
exists ((NY (v x))^+2)%:E,((NH (F x))^+2)%:E.
rewrite !real_total_integrand_graph; split=> //; split=> //; rewrite lee_fin.
change (v x=F x (e s)) in hx.
rewrite hx (ler_sqr (inner_norm_nonnegative hY _) (inner_norm_nonnegative hH _)).
exact: (@regularity_hom_column_le_norm R m k (F x) s).
Qed.
End BoundaryTangentialGradientColumn.
