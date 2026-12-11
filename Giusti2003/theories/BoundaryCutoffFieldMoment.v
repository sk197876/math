(** Giusti (2003), section 8.5, p. 284, and (10.8).
    The actual value and product-rule gradient of a scalar
    cutoff have quadratic moments on the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology
  Hom HomCompositionDeterminant NormHigherCurveDerivativeUP FiniteNormMetricPolish
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext MeasureUP MeasureRestriction
  MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic MeasurableIdentityCriterion
  BorelFunctionBasic TopologicalBorel BorelRegularMeasureUP TotalScalarLpUP RealMetricBackground ScalarNormExtendedEmbedding.
From Federer Require Import MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  EllipticL2SquaredIntegral VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundarySingleCutoffLimit.
From Giusti2003 Require Import BoundaryLocalisedFieldMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCutoffFieldMoment.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation ST := (real_norm_metric_space GS).
Local Notation RT := (real_line_metric R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable P : set E.
Local Notation mu := (measure_restrict Leb P).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation M T f := (@is_measure_measurable_function R E [the topologicalType of T]
  mu (partial_function_total (f : E -> T))).
Variable eta : X -> R^o.
Variable J : X -> Hom X R^o.
Hypothesis hEta : is_norm_class_one_field NX NS setT eta J.
Variables (v : X -> Y) (F : X -> H).
Local Notation Z := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).
Local Notation e := (@coordinate_basis R m).

Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation C := (fun x => eta x*:v x).
Local Notation G := (@giusti_10_1_cutoff_gradient R E H eta F Z).
Variable L : R.
Hypotheses (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).

Theorem giusti_10_1_cutoff_field_square_moment a b :
  M YT v -> I (SqY v) a -> M HT F -> I (SqH F) b ->
  M YT C /\ M HT G /\  exists p q, I (SqY C) p /\ 0 <= p <= a /\    I (SqH G) q /\ 0 <= q <= 2*(b+L^+2*a).
Proof.
move=> hv ha hF hb.
have [hCM hGM] := @giusti_10_3_localised_field_measurable R m k P eta J hEta v F hv hF.
split=> //; split=> //.
have hMS := (@elliptic_total_l2_squared_integral R E mu Y (@euclidean_inner_product R k) hY C hm hCM).1.
have hGS := (@elliptic_total_l2_squared_integral R E mu H (@euclidean_hom_inner_product R m k) hH G hm hGM).1.
have [p [hp hP]] : exists p, I (SqY C) p /\ `|p| <= a.
  apply: (@real_total_dominated_integral R E mu hm _ _ _ hMS ha)=> x.
  rewrite ger0_norm ?sqr_ge0 // inner_normZ exprMn.
  have hChiSq : `|eta x|^+2 <= 1.
    by move: (hEtaB x); rewrite -(ler_sqr (normr_ge0 _) (@ler01 R)) expr1n.
  have h := @ler_wpM2r R _ (sqr_ge0 (NY (v x))) _ _ hChiSq.
  by rewrite mul1r in h.
have hmj := @real_total_integral_scale R E mu hm _ _ 2
  (real_total_integral_add hm hb (@real_total_integral_scale R E mu hm _ _ (L^+2) ha)).
have [q [hq hQ]] := @real_total_dominated_integral R E mu hm _ _ _ hGS hmj
  (fun x => ltac:(rewrite ger0_norm ?sqr_ge0 //;
    exact: (@giusti_10_1_single_cutoff_gradient_error R m k E eta J L hL hEtaB hJ v F x))).
have hp0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NY (C x))) hp.
have hq0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (G x))) hq.
have hp0R : 0 <= p by move: hp0; rewrite lee_fin.
have hq0R : 0 <= q by move: hq0; rewrite lee_fin.
exists p,q; split=> //; split; first by rewrite hp0R (le_trans (ler_norm p) hP).
split.
- exact: hq.
by rewrite hq0R (le_trans (ler_norm q) hQ).
Qed.
End BoundaryCutoffFieldMoment.
