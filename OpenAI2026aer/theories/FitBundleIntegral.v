(** OpenAI (2026), Lemma 7.1. Passing between the bundle and the initial cylinder *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward
  MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  SummableRealFunctionUP RadonWeightedPushforwardIntegral.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalIntegralDensity.
From OpenAI2026aer Require Import RealIntegrals MassLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBundleIntegral.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Hypothesis var : allard_local_varifold V.
Local Notation mu := (@local_varifold_weight R n m U V).
Variables D W : set X.
Local Notation cut := (pos @^-1` D).
Local Notation bundle := (measure_restrict V cut).
Local Notation mass := (measure_restrict mu W).
Local Notation int mu0 f a := (is_measure_integral mu0 (real_total_integrand f) a%:E).


(** Source for [aer_fit_bundle_integral]: blueprint eq:ce:moment.
    Projection onto the point commutes with the restriction
    of the varifold to a cylinder. *)
Lemma aer_fit_bundle_integral (g : X -> R) a :
  int bundle (fun x => g (pos x)) a -> int (measure_restrict mu D) g a.
Proof.
have hm := measure_restrict_is_measure var.1 cut.
have eqn : measure_restrict mu D = measure_pushforward pos bundle by [].
rewrite eqn; exact (@aer_real_pushforward R L bundle hm X pos g a).
Qed.

Hypotheses (dw : D `<=` W) (md : measure_measurable mu D) (mw : measure_measurable mu W).

(** Source for [aer_fit_bundle_extend]: blueprint eq:ce:moment.
    A test supported in the smaller cylinder can equally
    well be integrated over the original cylinder. *)
Theorem aer_fit_bundle_extend (g : X -> R) a :
  (forall z, W z -> ~ D z -> g z = 0) ->
  int bundle (fun x => g (pos x)) a -> int mass g a.
Proof.
move=> off ib; move: (aer_fit_bundle_integral ib).
have hm := local_varifold_weight_is_measure var.
rewrite (@restricted_integral_zero_extension_iff R X mu hm D _ _ md)
  (@restricted_integral_zero_extension_iff R X mu hm W _ _ mw).
change (is_measure_subset_integral mu D (real_total_integrand g) a%:E ->
  is_measure_subset_integral mu W (real_total_integrand g) a%:E).
have eqn : @aer_restricted_real R X D g = @aer_restricted_real R X W g.
  apply: funext=> x; rewrite /aer_restricted_real.
  case: asboolP=> [dx|nd]; first by rewrite (asboolT (@dw x dx)).
  by case: asboolP=> // wx; rewrite (off x wx nd).
by rewrite (@aer_restricted_integral R X D mu g a) (@aer_restricted_integral R X W mu g a) eqn.
Qed.
End FitBundleIntegral.
