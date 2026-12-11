(** Federer (1969), 5.2.1, p. 532. The mean of the
    squared local norms is the global squared norm times the
    volume of the ball. The Fubini step uses a measurable
    relation with constant measure of the sets of centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureNonnegativeIntegral MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  MeasureExtendedCharacteristicIntegral MeasureTotalPositiveScale
  CharacteristicFunctionUP CharacteristicFunctionSealed TotalScalarCutoff RestrictedTotalLone
  SummableRealFunctionUP ProductFunctionFubini ProductMeasure
  PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  CountablyMeasurableFunctions CountablyMeasurableUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_average_of_restrictions_fubini]: Federer
    5.2.1, p. 532, third display. Integrate over the pairs (centre,
    point) for which the point is in the neighbourhood of the centre.
    The reverse order gives the constant volume of the possible centres. *)
Theorem elliptic_average_of_restrictions_fubini (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (B : X -> set X) (u : X -> R) (c : R) (a : \bar R) :
  (0 < c)%R ->
  (forall x, (0 <= u x)%R) ->
  (forall x, measure_measurable mu [set b | B b x] /\ mu [set b | B b x] = c%:E) ->
  is_measure_integral mu (real_total_integrand u) a ->
  is_countably_measure_measurable_function (product_measure hm hm)
    (0 : extended_real_line R)
    (real_total_integrand (fun p : X * X => total_scalar_cutoff (B p.1) u p.2)) ->
  is_measure_integral mu
    (parameterized_integral mu (fun b => real_total_integrand (total_scalar_cutoff (B b) u)))
    (c%:E * a).
Proof.
move=> hc hu hCentres hGlobal hMeas.
pose F : partial_function (X * X) (extended_real_line R) :=
  real_total_integrand (fun p : X * X => total_scalar_cutoff (B p.1) u p.2).
have hProd := product_measure_is_measure hm hm.
have hPositive : measure_almost_everywhere (product_measure hm hm)
    (partial_extended_nonnegative_locus F).
  apply: (@measure_almost_everywhere_mono R [the choiceType of (X * X)%type]
    _ hProd setT _ _ (measure_almost_everywhere_true hProd)).
  move=> [b x] _; exists (total_scalar_cutoff (B b) u x)%:E; split.
  - by apply/real_total_integrand_graph.
  - rewrite lee_fin; case: (pselect (B b x))=> hx.
    + by rewrite total_scalar_cutoff_on.
    + by rewrite total_scalar_cutoff_off.
have [e hE] := nonnegative_measurable_function_integrable hProd
  (countably_measurable_function_measurable hMeas) hPositive.
have [hVert hHoriz] := @product_function_fubini R X X mu mu hm hm F e hE hMeas.
have hTotal : is_measure_integral mu (partial_function_total (fun x => (u x)%:E)) a.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hGlobal)=> x z.
  exact: real_total_integrand_graph.
have hKnown := @measure_total_positive_scale_integral R X mu hm
  (fun x => (u x)%:E) c a hc hTotal.
have hOpposite : is_measure_integral mu
    (parameterized_integral mu (partial_product_horizontal_section F)) (c%:E*a).
  apply: (@parameterized_integral_total_outer_transfer R X X mu mu hm _
    (fun x => c%:E*(u x)%:E) _ _ hKnown).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm)).
  move=> x _.
  have [hMeasX hVolume] := hCentres x.
  pose C := [set b | B b x].
  pose chi := @CharacteristicFunction.value R X C.
  have hu0 : 0 <= (u x)%:E by rewrite lee_fin; exact: hu x.
  have hSection := @measure_nonnegative_extended_characteristic_integral R X
    mu hm C chi (u x)%:E (@CharacteristicFunction.laws R X C)
    hMeasX hu0.
  rewrite hVolume [(u x)%:E*c%:E]muleC in hSection.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hSection)=> b z.
  rewrite real_total_integrand_graph.
  change ((u x)%:E*(chi b)%:E = z <-> (total_scalar_cutoff (B b) u x)%:E = z).
  case: (pselect (B b x))=> hx.
  - have hChi := characteristic_on_set (@CharacteristicFunction.laws R X C) hx.
    by rewrite (total_scalar_cutoff_on u hx) /chi hChi mule1.
  - have hChi := characteristic_off_set (@CharacteristicFunction.laws R X C) hx.
    by rewrite (total_scalar_cutoff_off u hx) /chi hChi mule0.
have hValue := measure_integral_unique hHoriz hOpposite.
rewrite hValue in hVert.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hVert).
apply: parameterized_integral_graph_equivalent=> b x z.
by [].
Qed.
