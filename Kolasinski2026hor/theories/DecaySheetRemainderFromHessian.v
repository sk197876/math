(** Kolasiński, Lemma 9.19, equation (decay:remainders).
    The averaged and frozen Hessian pairings are measurable on
    each sheet base. Their difference represents the actual
    quadratic remainder after zero extension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP RealMetricBackground MetricProductBackground
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanLebesgueDimensions
  BorelFunctionUP ExtendedRealOrderTopology MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalBasic RestrictedFunctionMeasurability
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedArithmetic
  ExtendedRealPartial MeasurableExtendedArithmetic SummableRealFunctionUP RealSubsetIntegralGraph.
From MK2 Require Import EnergyHessianMeasuredFields.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetRemainderFromHessian.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm IP).
Local Notation W := (inner_metric_space IP).
Local Notation P := (metric_product W W).
Local Notation T := (real_line_metric R).
Local Notation A := (S_m H R^o 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (E : set X) (Df Du Z : X -> W) (dG : H -> Hom H R^o) (Hess : H -> A) (B : P -> A).
Local Notation mu := (measure_restrict Leb E).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total f)).
Local Notation w x := (Df x-Du x).
Local Notation frozen x := (elliptic_form_value (Hess (Du x)) (Z x) (w x)).
Local Notation avg x := (elliptic_form_value (B (Du x,w x)) (Z x) (w x)).
Local Notation remainder x := (frozen x-(dG (Df x) (Z x)-dG (Du x) (Z x))).
Local Notation cutoff := (fun x : X => if pselect (E x) then remainder x else 0).

Theorem mk2_9_19_measurable_sheet_remainder :
  measure_measurable Leb E -> M Df -> M Du -> M Z ->
  (forall z s t, elliptic_form_value (B (z,0)) s t=elliptic_form_value (Hess z) s t) ->
  (forall s t, is_borel_function (fun p : P => (elliptic_form_value (B p) s t : T))) ->
  (forall x, E x -> dG (Df x) (Z x)-dG (Du x) (Z x)=avg x) ->
  is_measure_measurable_function Leb (real_total_integrand cutoff).
Proof.
move=> measured measured_Df measured_Du measured_Z diagonal borel_B segment.
have measured_w := @mk2_6_16_measurable_hom_subtract R m k X mu measure_mu Df Du measured_Df measured_Du.
have measured_zero : M (fun _ : X => (0:W)) := measurable_total_constant measure_mu _.
have measured_avg := @mk2_6_16_measurable_averaged_hessian_pairing R m k X mu measure_mu B
  Du (fun x => (w x : W)) Z (fun x => (w x : W)) borel_B measured_Du measured_w measured_Z measured_w.
have measured_frozen := @mk2_6_16_measurable_averaged_hessian_pairing R m k X mu measure_mu B
  Du (fun _ => (0:W)) Z (fun x => (w x : W)) borel_B measured_Du measured_zero measured_Z measured_w.
have equals : (fun x : X => elliptic_form_value (B (Du x,0)) (Z x) (w x)) = (fun x => frozen x).
  by apply: funext=> x; exact: diagonal.
rewrite equals in measured_frozen.
pose f := real_total_integrand (fun x => frozen x).
pose g := real_total_integrand (fun x => avg x).
pose diff := partial_extended_function_subtract f g.
have graph x t : partial_function_graph diff x t <-> (frozen x-avg x)%:E=t.
  rewrite /diff /partial_extended_function_subtract partial_extended_function_add_graph.
  split.
  - move=> [a [b [ha [[c [hc hb]] ht]]]].
    move/real_total_integrand_graph: ha=> ha; move/real_total_integrand_graph: hc=> hc.
    by move: ht; rewrite -ha -hb -hc -EFinN /extended_add /= -EFinD=> [[]].
  move=> <-; exists (frozen x)%:E,(-(avg x)%:E)%E; split.
  - by apply/real_total_integrand_graph.
  split; [by exists (avg x)%:E; split=> //; apply/real_total_integrand_graph | by rewrite -EFinN].
have domain : measure_almost_everywhere mu (partial_function_domain diff).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
  by exists (frozen x-avg x)%:E; apply/graph.
have actual := @measurable_extended_function_subtract R X mu measure_mu f g measured_frozen measured_avg domain.
have integrand : is_measure_measurable_function mu (real_total_integrand (fun x => frozen x-avg x)).
  by apply: (measurable_function_graph_equivalent _ actual)=> x t; rewrite graph real_total_integrand_graph.
have extended := @restricted_measurable_zero_extension R X (extended_real_line R) Leb measure_Leb 0%E E _ measured integrand.
apply: (measurable_function_graph_equivalent _ extended).
apply: (@real_subset_total_graph R X E (fun x => frozen x-avg x) cutoff).
- move=> x Ex.
  change ((if pselect (E x) then remainder x else 0) = frozen x-avg x).
  by case: (pselect (E x))=> on_E; [rewrite (segment x Ex)|exfalso; exact: on_E Ex].
move=> x Ex.
change ((if pselect (E x) then remainder x else 0)=0).
by case: (pselect (E x)).
Qed.

End DecaySheetRemainderFromHessian.
