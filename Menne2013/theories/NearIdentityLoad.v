(** Menne (2013), Theorem 3.2, p. 722. The frozen Laplace
    operator acts on the same candidate with the divergence datum
    corrected by the coefficient difference. This is the operator
    identity used by the Neumann reduction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerProductUP CurrentMapDifferential
  SymmetricForms EllipticSystemForms EllipticEnergyComparison Bilinear MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearIdentityLoad.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation D theta := (@current_map_differential R m k U theta).
Local Notation pair A F theta := (fun x => elliptic_form_value (A x) (F x) (D theta x)).
Local Notation load g theta := (fun x => dot (g x) (D theta x)).

Theorem menne_3_2_laplace_equation_with_corrected_load (A0 : A) (a : X -> A)
    (F g : X -> H) :
  (forall v w, elliptic_form_value A0 v w = dot v w) ->
  (forall theta, is_elliptic_system_test U theta -> exists c : R,
    Int (pair a F theta) c /\ Int (load g theta) c) ->
  (forall theta, is_elliptic_system_test U theta -> exists c : R,
    Int (pair (fun x => A0-a x) F theta) c) ->
  let G x := g x + @giusti_10_42_divergence_flux R m k (A0-a x) (F x) in
  forall theta, is_elliptic_system_test U theta -> exists c : R,
    Int (load F theta) c /\ Int (load G theta) c.
Proof.
move=> hA0 hEq hDiff G theta hTheta.
have [c [hc hg]] := hEq theta hTheta.
have [d hd] := hDiff theta hTheta.
exists (c+d); split.
- have h := @real_total_integral_add R E mu hm _ _ _ _ hc hd.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph elliptic_form_value_sub addrC subrK hA0.
have h := @real_total_integral_add R E mu hm _ _ _ _ hg hd.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite !real_total_integrand_graph /G (bilDl (inner_bilinear hH)) giusti_10_42_divergence_flux_pairing.
Qed.
End NearIdentityLoad.
