(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    Passing from a majority in the base to a set in the bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground HausdorffMeasure PositiveMetricDensityCarrier
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureSupport
  MetricDensities PartialFunctionUP Hom InnerNorm NormDifferentialUP NormClassOneUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity.
From OpenAI2026aer Require Import ProjectionMass DensityCount MatchedVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MatchedEntry.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Variables (p : X -> X) (F : E -> Hom E E) (S K : set X).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E)
  (dp : is_norm_class_one_field N N U p F)
  (proper : @aer_proper_on_support R n m U V p S)
  (ck : compact K) (ks : K `<=` S).
Local Notation L := (@metric_subset R G (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation counted := (@aer_counted_points R n m U V F).
Local Notation length := (fun x : X => N (x-p x)).

(** Source for [aer_counted_support]: blueprint lt:jacobian, the set W
    in Lemma 2.3. Each point counted in the fibre has positive density. *)
Lemma aer_counted_support : counted `<=` U `&` measure_support weight.
Proof.
move=> x [ux [q [T [qp density _ _]]]]; split=> //.
rewrite measure_support_formula=> -[O [oo null] ox].
have positive : positive_metric_density_carrier m weight x.
  by exists (q%:R)%:E; split=> //; rewrite lte_fin ltr0n.
have mw := local_varifold_weight_is_measure integral.1.
exact (@positive_metric_density_carrier_closed_support R X m weight (~` O) mw
  (open_closedC oo) (ltac:(by rewrite /measure_almost_everywhere setCK)) x positive ox).
Qed.

(** Source for [aer_matched_entry]: blueprint in:finish, paragraph
    preceding eq:in:highermoment. Here d measures the size of the
    majority, a the length of one entry and e the matching error. *)
Theorem aer_matched_entry (d : R) :
  0 < d -> exists v : R, 0 < v /\
    forall (Y A : set X) (r a e : R), A `<=` K -> A `<=` Y ->
    ((d*r^+m)%:E <= H A)%E ->
    (forall y, A y -> exists x, [/\ counted x, p x = y & a <= length x+e]) ->
    ((v*r^+m)%:E <= measure_restrict V [set z | Y (p (pos z))]
      [set z | (a <= length (pos z)+e)%R])%E.
Proof.
move=> dp0.
have [C [cp compare]] := aer_matched_volume ou integral stationary dp proper ck ks.
exists (d/C); split; first by rewrite divr_gt0.
move=> Y A r a e ak ay low matches.
pose B := [set x : X | Y (p x) /\ a <= length x + e].
have cover y : A y -> exists x, [/\ U x, measure_support weight x, B x & p x = y].
  move=> ha; have [x [cx xy bound]] := matches y ha.
  have [ux sx] := aer_counted_support cx.
  exists x; split=> //; split=> //; by rewrite xy; exact: ay.
have high := le_trans low (@compare A B ak cover).
have inv : (0 <= C^-1%:E)%E by rewrite lee_fin invr_ge0 ltW.
have result := lee_wpmul2l inv high.
rewrite muleA -!EFinM mulVf ?(gt_eqF cp) // mul1e in result.
rewrite [d/C]mulrC -mulrA; exact result.
Qed.

End MatchedEntry.
