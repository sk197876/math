(** Menne (2010), proof of Lemma 3.15(7)(a)(b), p. 399.
    Rademacher's theorem supplies ordinary derivatives of the
    extended sheets. On the sheet domains these agree with the
    approximate derivatives in Theorem 2.5(2). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom LipschitzUP NormDifferentialUP Rademacher HilbertFormCompactness ApproximateDifferentialUP
  ApproximateDifferentialUniqueness OrdinaryDifferentialOnDensityDomain EuclideanApproximateContext
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  MeasureSetDensity MeasureDensityPoints DensityMeasurableSets CenteredBallRelations PartialFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrdinarySheetDerivative.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n.+1).
Local Notation IQ := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space IQ).
Local Notation H := (Hom (R_n R n.+1) (R_n R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation Dens := (measure_set_density Leb
  (@centered_closed_ball_relation R [the metricType R of X])).
Variables (A : set X) (u : X -> Y).

(** The extension is ordinarily differentiable at almost every point
    of the sheet domain, and its derivative is the only approximate
    differential there. *)
Theorem menne_3_15_ordinary_sheet_derivative :
  measure_measurable Leb A -> is_metric_lipschitz setT u ->
  exists D : X -> H, measure_almost_everywhere_on Leb A [set y |
    partial_function_graph (Dens (~` A)) y 0%E /\
    has_norm_differential (inner_norm IP) (inner_norm IQ) setT u y (D y) /\
    forall L, has_approximate_differential (inner_norm IQ) A u y L -> L = D y].
Proof.
move=> measurable_A lip.
have rademacher := @federer_3_1_6 R n.+1 m u lip.
pose differentiable := [set y | norm_differentiable_at (inner_norm IP) (inner_norm IQ) setT u y].
pose core := measure_density_complement_zero_points Leb
  (@centered_closed_ball_relation R [the metricType R of X]) A.
have density_A : measure_almost_everywhere_on Leb A core.
  exact: ((density_complement_zero_points_conclusions A
    (euclidean_approximate_context R n.+1)).2.2.2.1 measurable_A).
have choose_derivative y : exists L : H, differentiable y ->
    has_norm_differential (inner_norm IP) (inner_norm IQ) setT u y L.
  case: (pselect (differentiable y))=> [[L law]|outside].
  - by exists L.
  - by exists 0; move=> Dy; exfalso; exact: outside Dy.
have [D D_law] := choice choose_derivative.
exists D.
have measure_L := @euclidean_lebesgue_is_measure R n.+1.
have density_on := (measure_almost_everywhere_on_implication _ _ _).1 density_A.
have both := measure_almost_everywhere_and measure_L rademacher density_on.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono measure_L _ both)=> y [differentiated density] Ay.
have density_y := density Ay.
have derivative_y := D_law y differentiated.
split; first exact: density_y.
split; first exact: derivative_y.
move=> L approximate.
have agrees := @ordinary_differential_on_density_domain R n (R_n R m) (inner_norm IQ)
  (inner_norm_real_norm IQ) A u u y (D y) (fun _ _ => erefl _) Ay density_y derivative_y.
exact: (@approximate_differential_unique R n.+1 (R_n R m) (inner_norm IQ)
  (inner_norm_real_norm IQ) A u y L (D y) approximate agrees).
Qed.

End OrdinarySheetDerivative.
