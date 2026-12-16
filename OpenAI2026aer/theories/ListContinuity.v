(** OpenAI (2026), Lemma 2.7. Continuity of the distance
    and integrability of its powers on the inner patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealMetricBackground NormMetricScaleContinuity
  RealPower RealPowerContinuity.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP
  MeasureAlmostBasic SummableRealFunctionUP MeasureRestriction MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralGraph BorelFunctionUP BorelFunctionBasic
  BorelContinuousRegion BVCurveMeasurable BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic.
From OpenAI2026aer Require Import NormalList ConfigurationSupport RealIntegrals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ListContinuity.
Variables (R : realType) (j q : nat).
Local Notation hJ := (@euclidean_inner_productP R j).
Local Notation Y := (inner_metric_space hJ).
Local Notation line := (real_line_metric R).
Variable qp : (0 < q)%N.
Variable l : 'I_q -> R_n R j.
Local Notation dist := (aer_list_distance qp l).
Local Notation pow := (@real_power R).

(** Source for [aer_list_continuous]: blueprint eq:lt:config-moment.
    The distance is Lipschitz even where nearest entries tie. *)
Lemma aer_list_continuous : continuous (dist : Y -> line).
Proof.
apply: (@metric_fixed_lipschitz_continuous R Y line dist 1 ler01)=> x y.
rewrite real_line_metric_distanceE mul1r inner_metric_distanceE ler_norml.
apply/andP; split.
- rewrite lerNl opprB lerBlDr addrC.
  by have := aer_list_triangle qp l y x; rewrite -[y-x]opprB inner_normN.
by rewrite lerBlDr addrC; exact (aer_list_triangle qp l x y).
Qed.

Variables (X : topologicalType) (mu : set X -> \bar R) (I : set X).
Hypotheses (mm : is_measure mu) (br : is_borel_regular_measure mu)
  (bi : borel_set I) (finite : (mu I < +oo)%E).
Variable g : X -> Y.
Hypothesis cg : forall x, I x -> {for x, continuous g}.

(** Source for [aer_list_moment_exists]: blueprint eq:lt:config-moment.
    Extend the pth power of the distance by zero and integrate
    with respect to the restricted weight. *)
Lemma aer_list_moment_exists (P C : R) :
  0 < P -> (forall x, I x -> dist (g x) <= C) ->
  exists a : R, is_measure_integral (measure_restrict mu I)
    (real_total_integrand (fun x => pow (dist (g x)) P)) a%:E.
Proof.
move=> pp bound.
have nn y : 0 <= dist y by rewrite /aer_list_distance inner_norm_nonnegative.
have cp := @real_power_continuous_comp R Y dist P aer_list_continuous nn pp.
pose f (x : X) := pow (dist (g x)) P.
pose h (x : X) := if pselect (I x) then f x else 0.
have on x (ix : I x) : h x = f x by rewrite /h; case: pselect.
have off x (ix : ~ I x) : h x = 0 by rewrite /h; case: pselect.
have cf x (ix : I x) : {for x, continuous (f : X -> line)}.
  exact (continuous_comp (@cg x ix) (cp (g x))).
have bh := @borel_continuous_region_extension X line I f 0 bi cf.
have mh := borel_map_measure_measurable mm br bh.
have mi := borel_regular_borel_measurable mm br bi.
have hi x (ix : I x) : `|h x| <= pow C P.
  rewrite (on x ix) /f (ger0_norm (real_power_nonnegative _ _)).
  exact (real_power_monotone (nn _) (bound x ix) pp).
have [a integral] := aer_bounded_supported mm mi finite (real_power_nonnegative C P) mh hi off.
exists a; apply: (@restricted_integral_zero_extension_iff R X mu mm I _ _ mi).2.
exact ((@real_subset_integral_total R X mu I f h a%:E on off).2 integral).
Qed.
End ListContinuity.
