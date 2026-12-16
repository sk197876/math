(** Menne (2010), 3.1, p. 379.
    In a local product rectangle, the positive
    natural density of an integral varifold forces
    concentration on transverse atoms of positive
    natural mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality finmap reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanBlockCoordinates EuclideanLebesgueDimensions EuclideanLebesgueCompactInner MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity MetricClosedBalls
  MetricDensities PartialFunctionUP MeasureFiniteClosure
  ProductMeasure ProductRectangleValue.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardRectifiableStructure AllardIntegralDensity AllardFirstVariationFunctional.
From Menne2010 Require Import LayerProductDensity TransverseAtomicSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_integral_density_positive_natural (R : realType) (n k : nat)
    (V : set (grassmann_bundle R n k) -> \bar R) :
  is_integral_varifold V ->
  measure_almost_everywhere (varifold_weight V) [set z |
    exists q : nat, (0 < q)%N /\ partial_function_graph (metric_density k (varifold_weight V)) z (q%:R)%:E].
Proof.
move=> integral_V.
have rectifiable_V := integral_varifold_rectifiable integral_V.
have measure_V := (allard_3_1 rectifiable_V.1).1.
have natural := allard_3_5_1_c_only_if integral_V.
have positive := allard_3_5_1_a_only_if rectifiable_V.
apply: (measure_almost_everywhere_mono measure_V _ (measure_almost_everywhere_and measure_V natural positive)).
move=> z [[q at_q] [[t [positive_t at_t]] _]].
have q_value := EFin_inj (partial_function_single_valued at_q at_t).
exists q; split; last exact: at_q.
by rewrite -(ltr_nat R 0 q) q_value.
Qed.

Section LayerNaturalMultiplicities.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P k)).
Local Notation Y := (inner_metric_space (P l)).
Local Notation Z := (inner_metric_space (P (k+l))).
Local Notation join := (@euclidean_block_join R k l).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation measure_L := (@euclidean_lebesgue_is_measure R k).
Variables (mu : set Z -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Local Notation product := (product_measure measure_L measure_nu).
Local Notation natural_atoms := [set y : Y | exists q : nat, (0 < q)%N /\ nu [set y] = (q%:R)%:E].
Local Notation natural_density := [set z : Z | exists q : nat, (0 < q)%N /\
  partial_function_graph (metric_density k mu) z (q%:R)%:E].

Theorem menne_layer_natural_multiplicities (A : set X) (B : set Y) :
  compact A -> compact B -> (0 < L A)%E ->
  (forall z, (join @` (A `*` B)) z ->
    exists d : R, 0 < d /\ forall r : R, 0 < r -> r < d ->
      mu (@metric_closed_ball R Z z r) = product (join @^-1` (@metric_closed_ball R Z z r))) ->
  (forall C, C `<=` B -> mu (join @` (A `*` C)) = product (A `*` C)) ->
  measure_almost_everywhere_on mu (join @` (A `*` B)) natural_density ->
  nu (B `\` natural_atoms) = 0%E.
Proof.
move=> compact_A compact_B positive_A local_ball local_rectangle integral_density.
pose good := B `&` natural_atoms.
have finite_good : finite_set good.
  apply: sub_finite_set (menne_transverse_atoms_locally_finite measure_nu radon_nu compact_B).
  move=> y [hy [q [positive_q mass_q]]]; split; first exact: hy.
  change (((((1%N)%:R : R))%:E <= nu [set y])%E).
  by rewrite mass_q lee_fin ler_nat.
have compact_good : compact good := finite_compact finite_good.
have measurable_B := @radon_compact_measurable R Y nu measure_nu radon_nu B compact_B.
have measurable_good := @radon_compact_measurable R Y nu measure_nu radon_nu good compact_good.
pose bad := B `\` natural_atoms.
have badE : bad = B `\` good.
  apply/seteqP; split=> y [hy outside]; split=> //.
  - by move=> [_ h]; apply: outside.
  - by move=> h; apply: outside; split.
have measurable_bad : measure_measurable nu bad.
  rewrite badE.
  exact: (measure_measurable_difference measure_nu measurable_B measurable_good).
have bad_null : mu (join @` (A `*` bad)) = 0%E.
  apply: (@measure_null_subset R Z mu measure_mu _ ((join @` (A `*` B)) `\` natural_density) _ integral_density).
  move=> z [[x y] [hx [hy outside]] <-].
  have in_rectangle : (join @` (A `*` B)) (join (x,y)) by exists (x,y).
  split; first exact: in_rectangle.
  move=> [q [positive_q density_q]].
  have [d [positive_d all_small]] := local_ball _ in_rectangle.
  have density_y := @menne_layer_product_density R k l nu mu measure_nu radon_nu x y d positive_d all_small.
  apply: outside; exists q; split; first exact: positive_q.
  exact: (partial_function_single_valued density_y density_q).
have measurable_A := @radon_compact_measurable R X L measure_L (@euclidean_lebesgue_radon R k) A compact_A.
rewrite (local_rectangle bad (fun _ hz => hz.1))
  (product_measure_rectangle_value measure_L measure_nu measurable_A measurable_bad) in bad_null.
have nonnegative := @measure_nonnegative R Y nu measure_nu bad.
apply/le_anti/andP; split; last exact: nonnegative.
rewrite leNgt; apply/negP=> positive_bad.
have h := mule_gt0 positive_A positive_bad.
by rewrite bad_null ltxx in h.
Qed.

End LayerNaturalMultiplicities.
