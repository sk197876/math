(** Grafakos (2014), Example 2.2.9, p. 109.
    The integral of the contour function is constant in the
    vertical parameter. Integrate the parameter derivative
    over a closed interval and apply Fubini in the two orders. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  RealClassOneSegmentIntegral LebesgueScalarMeasure EuclideanLebesgueBoxes StieltjesBorelRegularity
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralGraphEquivalence MeasureAbsoluteSummability
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci PartialAbsolutePartsGraph
  ProductMeasure ProductBorelRegularity ProductFunctionFubini PartialProductSections
  BorelRegularMeasureUP BorelRegularRestriction BorelFunctionBasic TopologicalProductMaps TopologicalBorel
  CountablyMeasurableUP CountablyMeasurableBasic CountablyMeasurableProduct CountablyMeasurableFunctions
  LebesgueProductIntegrands ExtendedRealOrderTopology EuclideanCartesianAlmost
  NonnegativeSeparatedIntegral FiniteMeasureBoundedNorm
  SummableRealFunctionUP SummableRealArithmetic EllipticEnergySums
  VectorDaniellPairingMeasurability SobolevTaylorMeasurability
  ParameterizedIntegralLaws RestrictedIntegralIdentity AdmissibleDeformationRectifiableRestriction.
From Grafakos2014 Require Import GaussianContourBounds GaussianContourDerivativeIntegral.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftIntegral.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation M := (real_line_metric R).
Local Notation P := [the topologicalType of (M*M)%type].
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (@grafakos_gaussian_contour_envelope R).
Local Notation K := (@grafakos_gaussian_contour_derivative_envelope R).
Local Notation Int f a := (is_measure_integral L (real_total_integrand f) a%:E).
Variables (u ds : P -> M) (a b B : R).
Local Notation I := [set s : R | s \in `[a,b]].
Local Notation time := (measure_restrict L I).
Local Notation ht := (measure_restrict_is_measure hL I).
Local Notation pair := (product_measure hL ht).
Local Notation hm := (product_measure_is_measure hL ht).
Local Notation J := (real_total_integrand ds).

Local Lemma contour_slice_continuous (f : P -> M) x :
  continuous f -> continuous (fun s : M => f (x,s)) /\ continuous (fun t : M => f (t,x)).
Proof.
move=> hf.
have hL := @topological_pair_continuous M M M (fun _ => x) id
  (fun t => @cst_continuous M M x t) (fun _ => cvg_id).
have hR := @topological_pair_continuous M M M id (fun _ => x)
  (fun _ => cvg_id) (fun t => @cst_continuous M M x t).
split=> z.
- exact: (continuous_comp (@hL z) (@hf (x,z))).
exact: (continuous_comp (@hR z) (@hf (z,x))).
Qed.

Theorem grafakos_2_2_9_contour_shift_integral :
  a <= b -> (forall s, I s -> `|s| <= B) ->
  continuous u -> continuous ds ->
  (forall t s, has_norm_differential NS NS setT (fun q : R^o => u (t,q)) s
    (@scalar_coefficient_linear_map R R^o (ds (t,s)))) ->
  (forall t s, I s -> `|u (t,s)| <= E B t) ->
  (forall t s, I s -> `|ds (t,s)| <= K B t) ->
  (forall s, I s -> Int (fun t => ds (t,s)) 0) ->
  exists c : R, Int (fun t => u (t,a)) c /\ Int (fun t => u (t,b)) c.
Proof.
move=> hab hB hu hds hd hUB hDB hZero.
have ha : I a by rewrite /I /mkset in_itv; change (a <= a <= b); rewrite lexx hab.
have hb : I b by rewrite /I /mkset in_itv; change (a <= b <= b); rewrite hab lexx.
have hI : @borel_set M I by apply: closed_borel_set; exact: interval_closed.
have hIM := lebesgue_scalar_borel_measurable hI.
have hMass : time setT = (b-a)%:E.
  rewrite /measure_restrict setIT.
  exact: lebesgue_scalar_segment hab.
have hT := @borel_regular_restrict_borel R M L hL (@lebesgue_scalar_borel_regular R) I hI.
have [V hV] := @real_line_countable_open_base_exists R.
have hReg := @product_measure_borel_regular R M M L time hL ht V V hV hV (@lebesgue_scalar_borel_regular R) hT.
have hMeas := @sobolev_borel_scalar_integrand_measurable R P pair hm
  (borel_regular_borel_measurable hm hReg) ds (continuous_borel_function hds).
have hCountT : measure_countably_measurable time setT.
  apply: finite_measurable_set_countably_measurable; first exact: measure_measurable_whole ht.
  by rewrite hMass ltry.
have hCount := @product_whole_countably_measurable R R R L time hL ht
  (lebesgue_scalar_countably_measurable R) hCountT.
have hFunCount := @countably_measurable_function_on_countable_source R [the choiceType of (R*R)%type]
  (extended_real_line R) pair hm 0 J (@extended_real_zero_closed R) hCount hMeas.
pose H := real_total_integrand (fun p : M*M => K B p.1*1).
have hK t : 0 <= K B t := le_trans (normr_ge0 _) (hDB t a ha).
have hKH := @grafakos_gaussian_contour_derivative_envelope_integral R B.
have hOne := @finite_measure_constant_integral R R time ht (b-a) 1 hMass.
have hOne' : is_measure_integral time (real_total_integrand (fun _ : M => 1)) (b-a)%:E.
  rewrite -{1}(mul1r (b-a)).
  by apply: (measure_integral_graph_equivalent _ hOne)=> s z; rewrite real_total_integrand_graph.
have hH := @nonnegative_separated_integral R M M L time hL ht (K B)
  (fun _ => 1) _ _ hK (fun _ => ler01) hKH hOne'.
have hTAll := @measure_restrict_almost_everywhere_set R R L hL I.
have hProd := @product_measure_almost_everywhere_factors R R R L time hL ht _
  _ (measure_almost_everywhere_true hL) hTAll.
have hDom : measure_almost_everywhere pair (partial_extended_le_locus (partial_extended_function_absolute_value J) H).
  apply: (@measure_almost_everywhere_mono R _ pair hm _ _ _ hProd)=> -[t s] [_ hI_s].
  exists (`|ds (t,s)|)%:E,(K B t)%:E; split.
  - exists (ds (t,s))%:E; split; first by rewrite real_total_integrand_graph.
    exact: abse_EFin.
  by split; [rewrite real_total_integrand_graph mulr1 | rewrite lee_fin; exact: hDB].
have hHS : is_measure_summable pair H by eexists; exact: hH.
have [[c hc] _] := @measure_dominated_summable R _ pair hm J H hMeas hHS hDom.
have [hRows hCols] := @product_function_fubini R R R L time hL ht J c%:E hc hFunCount.
have hFun t : is_measure_integral time (partial_product_vertical_section J t) (u (t,b)-u (t,a))%:E.
  have hi := @real_class_one_segment_integral R (fun s => u (t,s)) (fun s => ds (t,s)) a b hab (hd t)
    (@grafakos_scalar_continuous_class_zero R _ (@contour_slice_continuous ds t hds).1).
  have h := (@restricted_integral_zero_extension_iff R R L hL I _ _ hIM).2 hi.
  by apply: (measure_integral_graph_equivalent _ h).
have hSliceVal t : I t -> exists w : R, Int (fun x => u (x,t)) w.
  move=> ht'.
  have hBorel := continuous_borel_function (@contour_slice_continuous u t hu).2.
  have hM := @sobolev_borel_scalar_integrand_measurable R M L hL
    (@lebesgue_scalar_borel_measurable R) (fun x => u (x,t)) hBorel.
  have [w [hw _]] := @real_total_dominated_integral R R L hL _ _ _ hM
    (@grafakos_gaussian_contour_envelope_integral R B) (fun x => hUB x t ht').
  by exists w.
have [U hU] := hSliceVal a ha.
have [Vb hVb] := hSliceVal b hb.
have hDiff := @real_total_integral_subtract R R L hL _ _ _ _ hVb hU.
have hTot : is_measure_integral L (partial_function_total (fun t : R => (u (t,b)-u (t,a))%:E)) (Vb-U)%:E.
  by apply: (measure_integral_graph_equivalent _ hDiff)=> t z; rewrite real_total_integrand_graph.
have hAE : measure_almost_everywhere L [set t |
    is_measure_integral time (partial_product_vertical_section J t) (u (t,b)-u (t,a))%:E].
  apply: (@measure_almost_everywhere_mono R R L hL _ _ _ (measure_almost_everywhere_true hL))=> t _.
  exact: hFun t.
have hP := @parameterized_integral_total_outer_transfer R R R L time hL _
  (fun t => (u (t,b)-u (t,a))%:E) _ hAE hTot.
have hZero' : measure_almost_everywhere time
    [set s | is_measure_integral L (partial_product_horizontal_section J s) (0:R)%:E].
  apply: (@measure_almost_everywhere_mono R R time ht _ _ _ hTAll)=> s hIs.
  by apply: (measure_integral_graph_equivalent _ (hZero s hIs)).
have hZTot : is_measure_integral time (partial_function_total (fun _ : R => (0 : extended_real_line R))) 0.
  apply: (measure_integral_graph_equivalent _ (@elliptic_zero_total_integral R R time ht))=> y z.
  by rewrite real_total_integrand_graph.
have hZ := @parameterized_integral_total_outer_transfer R R R time L ht _
  (fun _ => 0%:E) _ hZero' hZTot.
have eC := EFin_inj (measure_integral_unique hRows hP).
have eZ := EFin_inj (measure_integral_unique hCols hZ).
have e : Vb = U by apply/eqP; rewrite -subr_eq0 -eC eZ.
exists U; split=> //.
by rewrite -e.
Qed.
End ShiftIntegral.
