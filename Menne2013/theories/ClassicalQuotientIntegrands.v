(** Menne (2013), Lemma 3.6, p. 726. The actual scalar
    integrands of the classical difference quotient bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanLebesgueHaar Hom InnerNorm InnerNormDifferential
  InnerMetric InnerNormedTopology InnerNormTopologyAdapters FiniteNormEquivalence HilbertFormCompactness RealNormUP NormMetric
  NormClassOneUP NormClassOneLaws NormClassZeroTopology NormOperatorNormUP EuclideanHomOperator
  EuclideanHomCompositionBound HomOperatorNorm ContinuousOperatorUP EuclideanDistributionMeasureContext
  ScalarNormExtendedEmbedding RealMetricBackground LebesgueScalarMeasure
  IntervalBumpFunctions StieltjesBorelRegularity StieltjesSubstitution SegmentRetractionTopology
  ContinuousCommonPair TopologicalProductMaps TopologicalBorel BorelFunctionUP
  BorelContinuousRegion ContinuousBorelPreimages BorelRegularMeasureUP BorelRegularRestriction
  ProductMeasure ProductRectangleValue ProductBorelRegularity EuclideanCartesianAlmost
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP MeasurableAlmostModification ExtendedRealOrderTopology MeasureIntegralUP
  MeasureIntegralAlmostEquality SummableRealFunctionUP CountablyMeasurableUP
  CountablyMeasurableFunctions CountablyMeasurableBasic CountablyMeasurableNullModification SobolevTaylorSegment SobolevTaylorMeasurability.
From Menne2013 Require Import SmoothDifferenceQuotientLone.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ClassicalQuotientIntegrands.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation V := (inner_metric_space hY).
Local Notation RT := (real_line_metric R).
Local Notation J := [set t : RT | t \in `[0,1]].
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation nu := (measure_restrict L1 J).
Local Notation hn := (measure_restrict_is_measure (@lebesgue_scalar_is_measure R) J).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Variables (U : set T) (u : X -> Y) (F : X -> H).
Hypothesis hu : is_norm_class_one_field NX NY U u F.

Lemma menne_3_6_classical_gradient_length_continuous (x : T) : U x ->
  {for x, continuous (fun y : T => (NH (F y) : RT))}.
Proof.
move=> hx.
pose op := @euclidean_operator_norm R m k.
have hOp y a : U y -> U a -> is_norm_operator_norm NX NY (F y-F a) (op (F y-F a)).
  move=> _ _.
  have h := continuous_operator_norm_laws (@euclidean_hom_operator_space R m k) (F y-F a).
  change (is_norm_operator_norm NX NY (F y-F a) (op (F y-F a))) in h.
  exact h.
have hControl := (@norm_field_continuous_operator R X Y NX NY GX U F
  (fun y a => op (F y-F a)) hOp).1 (norm_class_one_continuity hu).
have hC : norm_class_zero NX (fun a : R^o => `|a|) U (fun y => NH (F y)).
  move=> a ha.
  have hZero := @norm_class_one_zero R X Y NX NY U u F hu a ha.
  split; first exact hZero.1.
  move=> e he.
  pose c : R := Num.sqrt m%:R + 1.
  have hc : 0 < c.
    apply: (lt_le_trans (@ltr01 R)); by rewrite /c addrC lerDl sqrtr_ge0.
  have hec : 0 < e/c by rewrite divr_gt0.
  have [d [hd hD]] := hControl a ha _ hec.
  exists d; split=> // z hz hzd.
  apply: le_lt_trans (inner_norm_reverse_triangle hH (F (a+z)) (F a)) _.
  apply: le_lt_trans (euclidean_hilbert_le_dimension_operator_norm (F (a+z)-F a)) _.
  have hNon : 0 <= op (F (a+z)-F a) :=
    real_seminorm_nonnegative (@euclidean_operator_norm_is_norm R m k).1 (F (a+z)-F a).
  have hFac : Num.sqrt (m%:R : R) <= c by rewrite /c lerDl ler01.
  apply: le_lt_trans (ler_wpM2r hNon hFac) _.
  rewrite mulrC -ltr_pdivlMr //; exact: hD.
have h1 := @euclidean_distribution_inner_to_norm R m x.
have h2 := @norm_class_zero_continuous_at R X R^o NX (fun a => `|a|) GX
  (@scalar_absolute_value_norm R) U (fun y => NH (F y)) x hC hx.
have h3 := @scalar_norm_real_identity_continuous R (NH (F x)).
exact: continuous_comp h1 (continuous_comp h2 h3).
Qed.

Variable z : X.
Local Notation P := (fun p : T*RT => (p.1+p.2*:z : T)).

Lemma menne_3_6_segment_map_continuous : continuous P.
Proof.
pose E := [the normedModType R of T].
pose S := [the topologicalType of (T*RT)%type].
move=> p; apply: (@continuousD R E S fst (fun q : S => q.2*:z) p).
- exact: first_projection_continuous.
apply: (@continuousZ R E S snd (fun _ => z) p); last exact: cst_continuous.
exact: second_projection_continuous.
Qed.

Lemma menne_3_6_classical_gradient_length_segment (x : T) :
  (forall t : RT, J t -> U (x+t*:z)) ->
  exists c, I nu (fun t => NH (F (x+t*:z))) c.
Proof.
move=> hPath.
pose clamp := (@segment_retraction R 0 1 : RT -> RT).
pose segment t := P (x,clamp t).
have hSeg : continuous segment.
  have hPair : continuous (fun t : RT => (x,clamp t)).
    apply: continuous_common_domain_pair; first exact: cst_continuous.
    exact: segment_retraction_continuous.
  move=> t.
  exact (@continuous_comp RT (T*RT)%type T (fun y : RT => (x,clamp y)) P t
    (hPair t) (@menne_3_6_segment_map_continuous (x,clamp t))).
have hIn t : U (segment t).
  have ht : J (clamp t) by rewrite /= in_itv /=; exact: (@segment_retraction_bounds R 0 1 t ler01).
  exact: (hPath (clamp t) ht).
pose g (t : RT) : RT := NH (F (segment t)).
have hg : continuous g.
  move=> t; exact: continuous_comp (hSeg t)
    (menne_3_6_classical_gradient_length_continuous (hIn t)).
have [c [_ hc]] := @sobolev_continuous_segment_scalar_integral R g hg.
exists c.
apply: (@measure_integral_almost_equal R RT nu hn _ _ _ hc).
apply: (@measure_almost_everywhere_mono R RT nu hn _ _ _
  (@measure_restrict_almost_everywhere_set R RT L1 (@lebesgue_scalar_is_measure R) J))=> t ht.
have ht' : 0 <= t <= 1 by move: ht; rewrite /= in_itv /=.
exists (g t)%:E; split; first by rewrite real_total_integrand_graph.
by rewrite real_total_integrand_graph /g /segment /clamp segment_retraction_id.
Qed.

Variable W : set T.
Hypotheses (hWB : borel_set W) (hWF : (mu W setT < +oo)%E).
Hypothesis hPath : forall t : RT, J t -> forall x, W x -> U (x+t*:z).
Local Notation joint := (product_measure (hm W) hn).
Local Notation hjoint := (product_measure_is_measure (hm W) hn).

Lemma menne_3_6_classical_gradient_length_joint :
  @is_countably_measure_measurable_function R (T*RT)%type (extended_real_line R)
    joint 0%E (real_total_integrand (fun p : T*RT => NH (F (P p)))).
Proof.
have hU : open U.
  have hOpen := @norm_class_zero_domain_open R X Y NX NY GX U u (norm_class_one_zero hu).
  exact: (@inner_norm_openP R X _ hX U).2 hOpen.
have hJB : borel_set J := closed_borel_set (@segment_closed_real R 0 1).
have [B hB] := @euclidean_countable_open_base R m.
have [C hC] := @real_line_countable_open_base_exists R.
have hRegW := borel_regular_restrict_borel hLeb (euclidean_lebesgue_borel_regular R m) hWB.
have hRegJ := borel_regular_restrict_borel (lebesgue_scalar_is_measure R)
  (lebesgue_scalar_borel_regular R) hJB.
have hReg := @product_measure_borel_regular R T RT (mu W) nu (hm W) hn B C hB hC hRegW hRegJ.
have hTot : (joint (setT : set (T*RT)) < +oo)%E.
  have hWhole := @product_measure_rectangle_value R T RT (mu W) nu (hm W) hn setT setT
    (measure_measurable_whole (hm W)) (measure_measurable_whole hn).
  by rewrite setXTT menne_3_6_unit_time_mass mule1 in hWhole; rewrite hWhole.
pose g (p : T*RT) : RT := NH (F (P p)).
pose D := P @^-1` U.
pose G (p : T*RT) : RT := if pselect (D p) then g p else 0.
have hBorelD : borel_set D.
  exact: (@continuous_borel_preimage (T*RT)%type T P
    (@menne_3_6_segment_map_continuous) U (open_borel_set hU)).
have hBorelG : is_borel_function G.
  apply: borel_continuous_region_extension hBorelD _=> p hp.
  exact: continuous_comp (@menne_3_6_segment_map_continuous p)
    (menne_3_6_classical_gradient_length_continuous hp).
have hG := @sobolev_borel_scalar_integrand_measurable R (T*RT)%type joint hjoint
  (borel_regular_borel_measurable hjoint hReg) G hBorelG.
have hAE := @product_measure_almost_everywhere_factors R T RT (mu W) nu (hm W) hn W J
  (@measure_restrict_almost_everywhere_set R T Leb hLeb W)
  (@measure_restrict_almost_everywhere_set R RT L1 (@lebesgue_scalar_is_measure R) J).
have hMeas : is_measure_measurable_function joint (real_total_integrand g).
  apply: (@measurable_function_almost_equal R (T*RT)%type (extended_real_line R) joint hjoint _ _ hG).
  apply: (@measure_almost_everywhere_mono R (T*RT)%type joint hjoint _ _ _ hAE)=> [[x t] [hx ht]].
  have hD : D (x,t) := @hPath t ht x hx.
  exists (g (x,t))%:E; rewrite !real_total_integrand_graph /G.
  by case: pselect=> // hNot; exact: False_rect _ (hNot hD).
apply: (countably_measurable_function_on_countable_source hjoint).
- exact: extended_real_zero_closed.
- exact: finite_measurable_set_countably_measurable (measure_measurable_whole hjoint) hTot.
exact: hMeas.
Qed.

Lemma menne_3_6_classical_quotient_length_measurable h :
  is_measure_measurable_function (mu W)
    (real_total_integrand (fun x => NY (h^-1*:(u (x+z)-u x)))).
Proof.
pose Len (x : T) : RT := NY (h^-1*:(u (x+z)-u x)).
have hCont (x : T) : U x -> {for x, continuous (fun y : T => (u y : V))}.
  move=> hx.
  have h1 := @euclidean_distribution_inner_to_norm R m x.
  have h2 := @norm_class_zero_continuous_at R X Y NX NY GX GY U u x
    (norm_class_one_zero hu) hx.
  have h3 := @euclidean_distribution_norm_to_inner R k (u x).
  exact: continuous_comp h1 (continuous_comp h2 h3).
have hContL x : W x -> {for x, continuous Len}.
  move=> hx.
  have h0 : J 0 by rewrite /= in_itv /= lexx ler01.
  have h1 : J 1 by rewrite /= in_itv /= lexx ler01.
  have hX0 := @hPath 0 h0 x hx; rewrite scale0r addr0 in hX0.
  have hX1 := @hPath 1 h1 x hx; rewrite scale1r in hX1.
  have hZ : continuous (fun y : T => (y+z : T)).
    move=> y; apply: (@continuousD R [the normedModType R of T] T (fun y => y) (fun _ => z) y).
    - exact: cvg_id.
    exact: cst_continuous.
  have hUZ := continuous_comp (hZ x) (hCont (x+z) hX1).
  have hB := @continuousB R [the normedModType R of V] T
    (fun y => (u (y+z) : V)) (fun y => (u y : V)) x hUZ (hCont x hX0).
  have hScale := @continuousZ R [the normedModType R of V] T
    (fun _ => h^-1) (fun y => (u (y+z)-u y : V)) x (@cst_continuous T RT h^-1 x) hB.
  have hNorm := @norm_continuous R [the pseudoMetricNormedZmodType R of V] (h^-1*:(u (x+z)-u x) : V).
  exact: continuous_comp hScale hNorm.
pose G (x : T) : RT := if pselect (W x) then Len x else 0.
have hBG : is_borel_function G := @borel_continuous_region_extension T RT W Len 0 hWB hContL.
have hRegW := borel_regular_restrict_borel hLeb (euclidean_lebesgue_borel_regular R m) hWB.
have hG := @sobolev_borel_scalar_integrand_measurable R T (mu W) (hm W)
  (borel_regular_borel_measurable (hm W) hRegW) G hBG.
apply: (@measurable_function_almost_equal R T (extended_real_line R) (mu W) (hm W) _ _ hG).
apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb W))=> x hx.
exists (Len x)%:E; rewrite !real_total_integrand_graph /G.
by case: pselect=> // hNot; exact: False_rect _ (hNot hx).
Qed.
End ClassicalQuotientIntegrands.
