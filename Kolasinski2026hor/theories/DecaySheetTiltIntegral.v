(** Kolasiński, Lemma 9.17, eq:dg:sheets. Use the sheet area
    formula and the lower bound one for the projected Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable HausdorffMeasure LipschitzUP
  EuclideanExteriorGramRank MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralComparison
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction RestrictedAlmostEverywhere RestrictedIntegralIdentity
  PartialFunctionUP PartialExtendedOrderLoci SummableRealFunctionUP SummableRealArithmetic.
From Simon1983 Require Import ChartAreaPullback.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetTiltIntegral.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Variables (A : set (X k)) (w : X k -> X n) (D : X k -> Hom (E k) (E l)).
Variables (f : X k -> R) (g : X n -> R).
Local Notation J x := (area (D x)).
Local Notation base := (measure_restrict L A).

Lemma mk2_9_17_sheet_jacobian_ge_one (F : Hom (E k) (E l)) : 1 <= area F.
Proof.
have at_least_one : 1 <= \sum_(i : 'I_k.+1) euclidean_exterior_gram (val i) F.
  rewrite big_ord_recl area_exterior_gram_zero_degree lerDl.
  by apply: sumr_ge0=> i _; exact: euclidean_exterior_gram_nonnegative.
have nonnegative := le_trans (@ler01 R) at_least_one.
by rewrite /mk2_7_2_area_integrand -[leLHS]sqrtr1 ler_sqrt ?ler01.
Qed.

Theorem mk2_9_17_sheet_integral_le_tilt (a b c : R) :
  0 <= c -> is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x y, A x -> A y -> w x = w y -> x = y) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (J x)%:E) ->
  (forall z, 0 <= g z) -> measure_almost_everywhere_on L A [set x | f x <= c*g (w x)] ->
  is_measure_subset_integral L A (real_total_integrand f) a%:E ->
  is_measure_subset_integral H (w @` A) (real_total_integrand g) b%:E -> a <= c*b.
Proof.
move=> c0 lips measurable_A injective_w jacobian g0 bound I_f I_g.
have measure_L := euclidean_lebesgue_is_measure R k.
have measure_base := measure_restrict_is_measure measure_L A.
have pulled := (@simon_7_1_chart_area_pullback R k n w A (fun x => J x) g b%:E
  lips measurable_A injective_w jacobian).1 I_g.
have restricted h a' := (@restricted_integral_zero_extension_iff R (X k) L measure_L A
  (real_total_integrand h) a'%:E measurable_A).2.
have scaled := @real_total_integral_scale R (X k) base measure_base _ _ c (restricted _ _ pulled).
have ordered : (a%:E <= (c*b)%:E)%E.
  apply: (@measure_integral_monotone R (X k) base measure_base _ _ _ _ (restricted _ _ I_f) scaled).
  apply/(restricted_almost_everywhere_iff L A).
  have bound' := (measure_almost_everywhere_on_implication L A _).1 bound.
  apply: (measure_almost_everywhere_mono measure_L _ bound')=> x hx Ax.
  exists (f x)%:E, (c*(g (w x)*J x))%:E; split; first by rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin.
  have larger : g (w x) <= g (w x)*J x.
    have h := @ler_wpM2l R (g (w x)) (g0 (w x)) _ _ (mk2_9_17_sheet_jacobian_ge_one (D x)).
    by rewrite mulr1 in h.
  exact: le_trans (hx Ax) (@ler_wpM2l R c c0 _ _ larger).
by rewrite lee_fin in ordered.
Qed.

End DecaySheetTiltIntegral.
