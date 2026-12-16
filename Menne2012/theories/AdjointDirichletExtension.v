(** Menne (2012), Lemmas 7.6 and 7.8, pp. 41–42.
    The zero extensions of the value and weak gradient of the
    Dirichlet solution have the bounds used in the contraction
    argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionBasic MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  RestrictedTotalLone TotalScalarCutoff RealPower RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryZeroExtendedField StampacchiaFiniteMeasureInclusion.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointDirichletExtension.
Variables (R : realType) (E : choiceType) (mu : set E -> \bar R).
Hypothesis hm : is_measure mu.
Variable B : set E.
Hypothesis hB : measure_measurable mu B.
Local Notation nu := (measure_restrict mu B).
Local Notation hn := (measure_restrict_is_measure hm B).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).

Lemma menne_7_8_dirichlet_extension_summable_norm
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (f : E -> V) a m :
  0 <= m -> nu setT = m%:E ->
  M nu (inner_metric_space hV) f -> I nu (fun x => (inner_norm hV (f x))^+2) a ->
  M mu (inner_metric_space hV) (giusti_10_1_zero_field B f) /\
  exists b, I mu (fun x => inner_norm hV (giusti_10_1_zero_field B f x)) b.
Proof.
move=> hm0 hMass hf ha.
split.
- exact: (@giusti_10_1_zero_field_square_moment R E V dot hV mu hm B hB f a hf ha).1.
pose g x := inner_norm hV (f x).
have hN x : 0 <= g x := inner_norm_nonnegative hV _.
have eSq : (fun x => real_power (g x) 2) = fun x => (g x)^+2.
  by apply: funext=> x; exact: (@real_power_natural_exponent R (g x) 2 (hN x)).
have [b [_ [hb _]]] := @giusti_2_14_lower_moment_bound R E nu hn g m 1 2 a
  hm0 hMass ltr01 (ltr1n R 2) hN ltac:(by rewrite eSq).
have eG : (fun x => real_power (g x) 1) = g.
  by apply: funext=> x; rewrite (@real_power_natural_exponent R (g x) 1 (hN x)) expr1.
rewrite eG in hb.
exists b.
have h := (@restricted_real_integral_cutoff_iff R E mu hm B g b%:E hB).1 hb.
have eCut : total_scalar_cutoff B g = fun x => inner_norm hV (giusti_10_1_zero_field B f x).
  apply: funext=> x; case: (pselect (B x))=> hx.
  - by rewrite total_scalar_cutoff_on // giusti_10_1_zero_field_on.
  by rewrite total_scalar_cutoff_off // giusti_10_1_zero_field_off // inner_norm0.
by rewrite eCut in h.
Qed.

Lemma menne_7_8_dirichlet_extension_essential_norm
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (J : finType) (f : E -> V) (w : J -> E -> R) :
  (forall x, (inner_norm hV (f x))^+2 = \sum_j (w j x)^+2) ->
  (forall j, exists K, measure_almost_everywhere nu [set x | `|w j x| <= K]) ->
  exists C, 0 <= C /\
    measure_almost_everywhere mu [set x | inner_norm hV (giusti_10_1_zero_field B f x) <= C].
Proof.
move=> hSq hBnd.
have [K hK] := choice hBnd.
pose C := Num.sqrt (\sum_j (K j)^+2).
have hC : 0 <= C := sqrtr_ge0 _.
exists C; split=> //.
have hAll := @measure_almost_everywhere_countable R E J nu hn setT
  (fun j => [set x | `|w j x| <= K j]) (finite_set_countable (@finite_finset J setT)) (fun j _ => hK j).
have h' := (@restricted_almost_everywhere_iff R E mu B _).1 hAll.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ h')=> x hx.
change (is_true (inner_norm hV (giusti_10_1_zero_field B f x) <= C)).
case: (pselect (B x))=> hxB; last by rewrite giusti_10_1_zero_field_off // inner_norm0.
rewrite giusti_10_1_zero_field_on // -(ler_sqr (inner_norm_nonnegative hV _) hC) hSq.
rewrite /C sqr_sqrtr ?sumr_ge0 //; last by move=> j _; rewrite sqr_ge0.
apply: ler_sum=> j _.
have hj : `|w j x| <= K j := hx hxB j Logic.I.
have h : `|w j x|^+2 <= (K j)^+2.
  by rewrite (ler_sqr (normr_ge0 _) (le_trans (normr_ge0 _) hj)).
by rewrite -normrX (ger0_norm (sqr_ge0 _)) in h.
Qed.
End AdjointDirichletExtension.
