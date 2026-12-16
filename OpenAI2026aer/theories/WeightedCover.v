(** OpenAI (2026), Corollary 2.8. Summation of a local mass
    inequality with a varying density. See blueprint lt:weightedballs. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp cardinality classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit.

From Federer Require Import MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureUpperIntegralMonotone
  PartialZeroExtension PartialFunctionBasic SummableRealFunctionUP
  RealTotalCharacteristicBounds.

From OpenAI2026aer Require Import WeightedBounds BoundedMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope card_scope.
Section WeightedCover.
Variables (R : realType) (X : choiceType) (mu nu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (mn : is_measure nu).
Variables (f : X -> R) (L D : R).
Local Notation wt m := (measure_with_density m (real_total_integrand f)).
Hypotheses (ln : 0 <= L) (dp : 0 < D).

(** Source for [aer_weighted_patch]: blueprint eq:lt:weighted-scalar.
    The upper and lower bounds for the density each cost
    one factor D. *)
Lemma aer_weighted_patch (I O : set X) (v : R) :
  measure_measurable mu I -> measure_measurable nu O ->
  0 < v -> (forall z, I z -> f z <= D*v) ->
  (forall z, O z -> v <= D*f z) ->
  (mu I <= L%:E * nu O)%E ->
  (wt mu I <= (D^+2*L)%:E * wt nu O)%E.
Proof.
move=> mi mo vp upper lower le.
have high := aer_weighted_upper mm mi (mulr_gt0 dp vp) upper.
have low z (oz : O z) : v/D <= f z.
  by rewrite ler_pdivrMr // mulrC; exact (lower _ oz).
have small := aer_weighted_lower mn mo (divr_gt0 vp dp) low.
have dn : (0 <= (D*v)%:E)%E by rewrite lee_fin; exact (ltW (mulr_gt0 dp vp)).
have nn : (0 <= (D^+2*L)%:E)%E by rewrite lee_fin; exact (mulr_ge0 (sqr_ge0 D) ln).
apply: (le_trans high); apply: (le_trans (lee_wpmul2l dn le)).
apply: (le_trans _ (lee_wpmul2l nn small)).
rewrite !muleA -!EFinM.
have eq : D*v*L = D^+2*L*(v/D) by field; rewrite gt_eqF.
by rewrite eq.
Qed.

Variables (J : choiceType) (S : set J) (A B : J -> set X) (T U : set X).
Local Notation F := (fset_set S).
Local Notation hit z := (S `&` [set i | B i z]).

(** Source for [aer_cover_comparison]: blueprint eq:lt:weighted-scalar.
    The coefficient is multiplied by the number of enlarged
    balls through a point, independently of the size of the cover. *)
Theorem aer_cover_comparison (K : R) :
  0 < K -> finite_set S -> measure_measurable nu U ->
  (forall z, T z -> exists i, S i /\ A i z) ->
  (forall i, S i -> B i `<=` U) ->
  (forall i, S i -> measure_measurable nu (B i)) ->
  (forall z, ((#|` fset_set (hit z)|)%:R : R) <= K) ->
  (forall i, S i -> (mu (A i) <= L%:E * nu (B i))%E) ->
  (mu T <= (L*K)%:E * nu U)%E.
Proof.
move=> kp fs mt cover sub meas overlap local.
have total := aer_finite_subcover_bound fs mm cover.
have high := aer_overlap_measure_bound fs mn mt kp sub meas overlap.
have nn : (0 <= L%:E)%E by rewrite lee_fin.
rewrite EFinM -muleA; apply: (le_trans total).
apply: (le_trans _ (lee_wpmul2l nn high)).
rewrite ge0_sume_distrr; last exact (fun i _ => measure_nonnegative mn (B i)).
rewrite [leLHS]big_seq_cond [leRHS]big_seq_cond.
apply: lee_sum=> i /andP[fi _]; apply: local.
by move: fi; rewrite in_fset_set //; exact: set_mem.
Qed.
End WeightedCover.
