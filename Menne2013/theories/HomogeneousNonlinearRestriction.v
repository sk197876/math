(** Menne (2013), Lemma 3.6, p. 725. Localize the original
    homogeneous equation to interior comparison balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP MetricProductBackground RealMetricBackground
  CurrentMapDifferential Bilinear SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP RegularityOmega MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic MeasureConullZeroIntegral MeasureIntegralUniqueness PartialFunctionUP.
From Giusti2003 Require Import BoundaryDivergenceEquationRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HomogeneousNonlinearRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product E E).
Local Notation RT := (real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation V := (@elliptic_form_value R H).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).

Lemma menne_3_6_homogeneous_nonlinear_equation_restrict (U W : set T) (A0 : A)
    (DG : H -> Hom H R^o) (F : X -> H) :
  (forall x, U x -> norm_domain_interior NX U x) ->
  W `<=` U -> measure_measurable Leb W ->
  (forall v w, V A0 v w=dot v w) ->
  (forall phi, is_elliptic_system_test U phi -> I U (fun x => DG (F x) (d U phi x)) 0) ->
  forall phi, is_elliptic_system_test W phi -> I W (fun x => DG (F x) (d W phi x)) 0.
Proof.
move=> hU hWU hW hA0 hEq.
pose flux x := @regularity_riesz R m k (DG (F x)).
have hFlux x u : dot (flux x) u=DG (F x) u.
  apply: (@regularity_rieszE R m k (DG (F x)) u)=> c a b.
  by rewrite -!hom_as_linearE linearP.
have hZero Q phi : I Q (fun x => V A0 0 (d Q phi x)) 0.
  apply: (@measure_almost_zero_integral R T (mu Q) (hm Q)).
  apply: (@measure_almost_everywhere_mono R T (mu Q) (hm Q) _ _ _ (measure_almost_everywhere_true (hm Q)))=> x _.
  change (partial_function_graph (real_total_integrand (fun x => V A0 0 (d Q phi x))) x (0:R)%:E).
  apply/(real_total_integrand_graph _ _ _).
  by rewrite (bil0l (elliptic_form_symmetric_bilinear A0).1).
have hPair phi : is_elliptic_system_test U phi -> exists c : R,
    I U (fun x => V A0 (flux x) (d U phi x)) c /\ I U (fun x => V A0 0 (d U phi x)) c.
  move=> hPhi; exists 0; split; last exact: hZero.
  apply: (measure_integral_graph_equivalent _ (hEq phi hPhi))=> x y.
  by rewrite !real_total_integrand_graph hA0 hFlux.
move=> phi hTest.
have [c [hc hZeroC]] := @giusti_10_57_weak_divergence_equation_restrict R m k U W hU hWU hW
  (fun _ => A0) (fun _ => A0) flux (fun _ => 0) hPair phi hTest.
have e := EFin_inj (measure_integral_unique hZeroC (hZero W phi)).
rewrite e in hc.
apply: (measure_integral_graph_equivalent _ hc)=> x y.
by rewrite !real_total_integrand_graph hA0 hFlux.
Qed.
End HomogeneousNonlinearRestriction.
