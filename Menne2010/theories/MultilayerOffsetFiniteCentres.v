(** Menne (2010), proof of Lemma 3.11, p. 384. Restrict to
    at most Q centres in the weight support. The lower density
    bound is obtained from Lemma 3.4 on the outer ball about each
    centre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureSupport MetricDensities
  MeasureUP MeasureBasic NonnegativeSum ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements MultilayerSupportDensity MultilayerCounterexampleRestriction
  MultilayerCentreSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetFiniteCentres.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation power := (1-k.+1%:R^-1).

Lemma menne_3_11_local_support_density (d : R) :
  0 < d -> exists epsilon : R, 0 < epsilon /\
  forall (W : set X) (V : set (L W) -> \bar R) (T : projection_grassmann R n k.+1) (a : X) (r : R),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R n k.+1 W V in
    is_local_integral_varifold V -> 0 < r -> B a r `<=` W -> (mu (B a r) < +oo)%E ->
    measure_support mu a ->
    (forall p, 0 < p < r -> menne_good_ball mu variation (menne_local_tilt T V) epsilon a p) ->
    ((1-d)%:E <= lower_metric_density k.+1 mu a)%E.
Proof.
move=> d0.
have [epsilon [eps0 bound]] := @menne_3_6_support_density R k l d d0.
exists epsilon; split=> // W V T a r mu variation integral_V r0 inside finite supported small.
pose O := B a r.
pose A := @allard_local_to_ambient R n k.+1 O (@allard_local_open_restrict R n k.+1 W O V).
have open_O := @metric_open_ball_open R X a r.
have a_O : O a by rewrite /O /metric_open_ball /mkset mdistxx.
have integral_A := @menne_3_6_restricted_counterexample_integral R k.+1 l O W V inside open_O integral_V finite.
have finite_A : (A setT < +oo)%E.
  by rewrite /A (@menne_3_6_restricted_counterexample_total R k.+1 l O W V).
have supported_A := (menne_3_6_restricted_counterexample_support open_O integral_V a_O).2 supported.
rewrite -(@menne_3_6_restricted_counterexample_lower_density R k.+1 l O W V open_O a a_O).
apply: (@bound A a r integral_A finite_A r0 supported_A)=> p pr.
exact: (@menne_3_6_restricted_counterexample_good_ball R k.+1 l O W V inside open_O integral_V finite
  T a p r epsilon pr (subset_refl _) (small p pr)).1.
Qed.

Theorem menne_3_11_finite_supported_centres (mu : set X -> \bar R) (S : set X) (Q : nat) (c h : R) :
  is_measure mu -> 0 <= c -> c < h*Q%:R ->
  (forall x, S x -> measure_support mu x -> (h%:E <= lower_metric_density k.+1 mu x)%E) ->
  (c%:E < nonnegative_sum S (lower_metric_density k.+1 mu))%E ->
  exists F : {fset X},
    [ /\ F != fset0, (#|`F| <= Q)%N, (forall x, x \in F -> S x /\ measure_support mu x) &
      (c%:E < nonnegative_sum [set` F] (lower_metric_density k.+1 mu))%E ].
Proof.
move=> measure_mu c0 card_threshold individual sum_threshold.
have [F [b [centres cardinal comparison lower]]] :=
  @menne_3_6_select_bounded_centres R X k.+1 mu S Q c h measure_mu c0 card_threshold individual sum_threshold.
have compared_sum : ((\sum_(i : F) b i)%:E <= \sum_(i : F) lower_metric_density k.+1 mu (val i))%E.
  rewrite -sumEFin.
  by apply: lee_sum=> i _; exact: comparison.
have finite_upper := @nonnegative_sum_upper R X [set` F] (lower_metric_density k.+1 mu) F (fun _ inside => inside).
rewrite big_seq_fsetE in finite_upper.
have lower_F : (c%:E < nonnegative_sum [set` F] (lower_metric_density k.+1 mu))%E.
  by apply: lt_le_trans _ (le_trans compared_sum finite_upper); rewrite lte_fin.
have nonempty : F != fset0.
  apply/eqP=> empty_F.
  have zero_sum : nonnegative_sum [set` (fset0 : {fset X})] (lower_metric_density k.+1 mu) = 0%E.
    apply: nonnegative_sum_zero=> x.
    by change (is_true (x \in (fset0 : {fset X})) -> lower_metric_density k.+1 mu x = 0%E); rewrite in_fset0.
  move: lower_F; rewrite empty_F zero_sum.
  by change ((c%:E < (0:R)%:E)%E -> False); rewrite lte_fin ltNge c0.
by exists F; split.
Qed.

End MultilayerOffsetFiniteCentres.
