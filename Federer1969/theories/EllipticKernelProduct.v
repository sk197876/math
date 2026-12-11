(** Federer (1969), 5.2.6, p. 541. The joint integrand
    for the square estimate is countably measurable.
    Its nonzero locus is contained in a finite-measure
    rectangle of compact supports. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import ExtendedRealOrderTopology GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric InnerNormedTopology EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueCompactInner
  RealMetricBackground BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  TopologicalProductMaps TopologicalBorel BorelRegularMeasureUP RadonMeasureUP
  MeasureUP MeasureBasic ProductMeasure ProductRectangleValue ProductBorelRegularity
  CountablyMeasurableUP CountablyMeasurableBasic SummableRealFunctionUP
  SobolevTaylorMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_compact_kernel_square_measurable]:
    the Fubini integrand in Federer 5.2.6, p. 541, is
    Borel and has a finite-measure support bound in
    the product of the actual Lebesgue measures. *)
Theorem elliptic_compact_kernel_square_measurable (R : realType) m
    (k w : inner_metric_space (@euclidean_inner_productP R m) -> real_line_metric R)
    (C K : set (inner_metric_space (@euclidean_inner_productP R m))) :
  is_borel_function k -> is_borel_function w -> compact C -> compact K ->
  (forall x y, k (x-y)*w y^+2 <> 0 -> C x /\ K y) ->
  is_countably_measure_measurable_function
    (product_measure (euclidean_lebesgue_is_measure R m) (euclidean_lebesgue_is_measure R m))
    (0 : extended_real_line R) (real_total_integrand (fun p => k (p.1-p.2)*w p.2^+2)).
Proof.
move=> hk hw hC hK hSupport.
pose X := inner_metric_space (@euclidean_inner_productP R m).
pose T := real_line_metric R.
pose mu := @euclidean_lebesgue_measure R m.
pose hm := euclidean_lebesgue_is_measure R m.
pose nu := product_measure hm hm.
have hn := product_measure_is_measure hm hm.
have [D hD] := @euclidean_countable_open_base R m.
have hReg := @product_measure_borel_regular R X X mu mu hm hm D D hD hD
  (euclidean_lebesgue_borel_regular R m) (euclidean_lebesgue_borel_regular R m).
pose F (p : X*X) := (k (p.1-p.2)*w p.2^+2 : T).
have hDifference : continuous (fun p : X*X => (p.1-p.2 : X)).
  move=> p; exact: (@continuousB R X [the topologicalType of (X*X)%type]
    fst snd p (@first_projection_continuous X X p) (@second_projection_continuous X X p)).
have hBK := borel_function_composition (continuous_borel_function hDifference) hk.
have hBW := borel_function_composition (continuous_borel_function (@second_projection_continuous X X)) hw.
have hBF : is_borel_function F.
  have he : F = (fun p : X*X => (k (p.1-p.2)*(w p.2*w p.2) : T)).
    by apply: funext=> p; rewrite /F expr2.
  rewrite he.
  have h := borel_finite_real_product hBK (borel_finite_real_product hBW hBW).
  exact: h.
have hMeas := @sobolev_borel_scalar_integrand_measurable R (X*X)%type nu hn
  (borel_regular_borel_measurable hn hReg) F hBF.
constructor; first exact: hMeas.
pose A := [set p : X*X | F p <> 0].
have hA : borel_set A.
  change (borel_set (F @^-1` (~` [set (0 : T)]))).
  apply: hBF.
  apply: closed_openC; apply: accessible_closed_set1; apply: hausdorff_accessible.
  exact: (@metric_hausdorff R [the metricType R of T]).
have hLocus : partial_function_nonzero_locus (0 : extended_real_line R) (real_total_integrand F) = A.
  apply/seteqP; split=> p.
  - move=> [z [/real_total_integrand_graph <- hz]] hp.
    apply: hz; by rewrite hp.
  - move=> hp; exists (F p)%:E; split; first exact/real_total_integrand_graph.
    move=> h; apply: hp; exact: (congr1 (@fine R) h).
rewrite hLocus.
change (measure_countably_measurable nu A).
apply: finite_measurable_set_countably_measurable.
- exact: (@borel_regular_borel_measurable R [the topologicalType of (X*X)%type]
    nu hn hReg A hA).
- have hSub : A `<=` C `*` K by move=> [x y]; exact: hSupport.
  apply: le_lt_trans (measure_mono hn hSub) _.
  have hCM := borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)
    (closed_borel_set (compact_closed (@metric_hausdorff R X) hC)).
  have hKM := borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)
    (closed_borel_set (compact_closed (@metric_hausdorff R X) hK)).
  rewrite (@product_measure_rectangle_value R X X mu mu hm hm C K hCM hKM).
  have hCF := radon_compact_finite (euclidean_lebesgue_radon R m) hC.
  have hKF := radon_compact_finite (euclidean_lebesgue_radon R m) hK.
  have hCn : mu C \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hm C)).
  have hKn : mu K \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hm K)).
  by rewrite -(fineK hCn) -(fineK hKn) -EFinM ltry.
Qed.
