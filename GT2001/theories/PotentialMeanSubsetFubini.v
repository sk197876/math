(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163.
    Average the signed segment identity over a measurable subset of
    the convex domain, as required in Menne (2012), Lemma 6.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP LocalUniquenessExample NormClassOneUP
  Hom InnerConvex EuclideanLebesgueDimensions LebesgueScalarMeasure EuclideanLebesgueBoxes RealMetricBackground
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  TaggedStepMeasurability TopologicalBorel BorelRegularMeasureUP
  ProductMeasure ProductFunctionFubini PartialProductSections
  ParameterizedIntegralLaws CountablyMeasurableUP
  ExtendedRealOrderTopology PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm.
From GT2001 Require Import PotentialMeanRay.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanSubsetFubini.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation I := [set t : R | t \in `[0,1]].
Local Notation time := (measure_restrict L1 I).
Local Notation ht := (measure_restrict_is_measure hL1 I).
Variable U : set T.
Hypothesis hU : is_inner_convex U.
Variable A : set T.
Hypothesis hA_U : A `<=` U.
Local Notation space := (measure_restrict Leb A).
Local Notation hs := (measure_restrict_is_measure hLeb A).
Local Notation It f a := (is_measure_integral space (real_total_integrand f) a%:E).
Variables (u : T -> R^o) (D : T -> Hom T R^o).
Hypothesis hD : is_norm_class_one_field NX NS U u D.
Variable x : T.
Hypothesis hx : U x.
Local Notation joint := (real_total_integrand (fun p : R*T => D (x+p.1*:(p.2-x)) (p.2-x))).

Theorem gt_7_16_mean_subset_fubini (mass a b : R) :
  space setT = mass%:E -> It u a ->
  is_measure_integral (product_measure ht hs) joint b%:E ->
  is_countably_measure_measurable_function (product_measure ht hs)
    (0 : extended_real_line R) joint ->
  b = a-mass*u x.
Proof.
move=> hMass hA hB hCount.
have hI : measure_measurable L1 I.
  apply: lebesgue_scalar_borel_measurable.
  apply: (@closed_borel_set [the topologicalType of real_line_metric R] I).
  exact: interval_closed.
have hLine y : A y -> is_measure_integral time (partial_product_horizontal_section joint y)
    (u y-u x)%:E.
  move=> Ay.
  have hy := @hA_U y Ay.
  have hy' : U (x+1*:(y-x)) by rewrite scale1r addrCA subrr addr0.
  have hi := @gt_7_16_segment_integral R n U u D x (y-x) 1 hU hD (@ler01 R) hx hy'.
  rewrite scale1r addrCA subrr addr0 in hi.
  have h := (@restricted_integral_zero_extension_iff R R L1 hL1 I _ _ hI).2 hi.
  apply: (measure_integral_graph_equivalent _ h)=> t z.
  by [].
have hPart : measure_almost_everywhere space
    [set y | is_measure_integral time (partial_product_horizontal_section joint y) (u y-u x)%:E].
  apply/(restricted_almost_everywhere_iff Leb A).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb)).
  by move=> y _ hy; exact: hLine.
have hC := @finite_measure_constant_integral R T space hs mass (u x) hMass.
have hC' : It (fun _ => u x) (mass*u x).
  rewrite mulrC.
  apply: (@measure_integral_graph_equivalent R T space _ _ _ _ hC)=> y z.
  by rewrite real_total_integrand_graph.
have hOuter := @real_total_integral_subtract R T space hs _ _ _ _ hA hC'.
have hOutT : is_measure_integral space (partial_function_total (fun y : T => (u y-u x)%:E))
    (a-mass*u x)%:E.
  apply: (@measure_integral_graph_equivalent R T space _ _ _ _ hOuter)=> y z.
  by rewrite real_total_integrand_graph.
have hSub := @parameterized_integral_total_outer_transfer R T R space time hs
  (partial_product_horizontal_section joint) (fun y => (u y-u x)%:E) _ hPart hOutT.
have hF := (@product_function_fubini R R T time space ht hs joint b%:E hB hCount).2.
exact: EFin_inj (measure_integral_unique hF hSub).
Qed.
End MeanSubsetFubini.
