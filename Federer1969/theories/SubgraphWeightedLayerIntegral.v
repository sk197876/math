(** Federer (1969), 4.5.9(31), pp. 504–505. Integrating a
    nonnegative weight over the superlevels gives the integral
    of that weight times the function. This is the change of
    order in the passage from characteristic functions to functions,
    by 2.6.2(4), p. 115. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets set_interval reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci MeasureNonnegativeIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed TotalScalarCutoff
  SummableRealFunctionUP ProductMeasure CountablyMeasurableUP CountablyMeasurableFunctions
  ProductFunctionFubini PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  TotalNonnegativeProductIntegral MeasureExtendedCharacteristicIntegral ExtendedRealOrderTopology
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphWeightedLayerIntegral.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables u v : X -> R.
Hypotheses (hu : forall x, 0<=u x) (hv : forall x, 0<=v x).
Local Notation Layer t := [set x : X | 0<t /\ t<u x].
Local Notation F := (real_total_integrand (fun p : X*R => total_scalar_cutoff (Layer p.2) v p.1)).
Hypothesis hF : is_countably_measure_measurable_function (product_measure hm hL)
  (0 : extended_real_line R) F.

(** Source for [subgraph_weighted_layer_integral]: the
    weighted superlevel integration in the proof of Federer
    4.5.9(31), pp. 504–505. *)
Theorem subgraph_weighted_layer_integral a :
  is_measure_integral mu (real_total_integrand (fun x => u x*v x)) a ->
  is_measure_integral L
    (parameterized_integral mu (fun t => real_total_integrand (total_scalar_cutoff (Layer t) v))) a.
Proof.
move=> hUV.
have hProd := product_measure_is_measure hm hL.
have hPositive : measure_almost_everywhere (product_measure hm hL) (partial_extended_nonnegative_locus F).
  apply: (@measure_almost_everywhere_mono R [the choiceType of (X * R)%type]
    _ hProd setT _ _ (measure_almost_everywhere_true hProd)).
  move=> [x t] _; exists (total_scalar_cutoff (Layer t) v x)%:E; split.
  - exact/real_total_integrand_graph.
  - rewrite lee_fin; case: (pselect (Layer t x))=> hx.
    + by rewrite total_scalar_cutoff_on.
    + by rewrite total_scalar_cutoff_off.
have [b hB] := nonnegative_measurable_function_integrable hProd
  (countably_measurable_function_measurable hF) hPositive.
have [hV hH] := @product_function_fubini R X R mu L hm hL F b hB hF.
have hUT : is_measure_integral mu (partial_function_total (fun x => (u x*v x)%:E)) a.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hUV)=> x z.
  exact: real_total_integrand_graph.
have hVert : is_measure_integral mu (parameterized_integral L (partial_product_vertical_section F)) a.
  apply: (@parameterized_integral_total_outer_transfer R X R mu L hm _
    (fun x => (u x*v x)%:E) _ _ hUT).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  pose A : set R := (`]0,u x[)%classic.
  pose chi := @CharacteristicFunction.value R R A.
  have hChi := @CharacteristicFunction.laws R R A.
  have hA := @lebesgue_scalar_open_interval_measurable R 0 (u x).
  have hW : (0 <= (v x)%:E)%E by rewrite lee_fin; exact: hv x.
  have hI := @measure_nonnegative_extended_characteristic_integral R R L hL A chi (v x)%:E hChi hA hW.
  rewrite (@lebesgue_scalar_open_interval R 0 (u x) (hu x)) subr0 -EFinM mulrC in hI.
  apply: (@measure_integral_graph_equivalent R R L _ _ _ _ hI)=> t z.
  change (((v x)%:E * (chi t)%:E)%E=z <->
    partial_function_graph (real_total_integrand (fun y => total_scalar_cutoff (Layer y) v x)) t z).
  rewrite real_total_integrand_graph.
  have eA : A t <-> Layer t x.
    by rewrite /A set_itvoo; split=> [/andP h|h]; [exact h|apply/andP].
  case: (pselect (Layer t x))=> ht.
  - have hOne : chi t = 1 := characteristic_on_set hChi (eA.2 ht).
    by rewrite hOne mule1 (@total_scalar_cutoff_on R X (Layer t) v x ht).
  - have hOut : ~A t := fun ht' => ht (eA.1 ht').
    have hZ : chi t = 0 := characteristic_off_set hChi hOut.
    by rewrite hZ mule0 (@total_scalar_cutoff_off R X (Layer t) v x ht).
rewrite (measure_integral_unique hV hVert) in hH.
apply: (@measure_integral_graph_equivalent R R L _ _ _ _ hH).
apply: parameterized_integral_graph_equivalent=> t x z.
by [].
Qed.
End SubgraphWeightedLayerIntegral.
