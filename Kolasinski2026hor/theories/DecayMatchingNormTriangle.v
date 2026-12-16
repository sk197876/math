(** Kolasiński, Lemma 9.22, immediately before the final
    interpolation combination. Pass the pointwise matching
    distance estimate to the actual L2 seminorm on the good base.
    The closed-ball domain can be used because its sphere is null. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanSphereNull
  InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpFiniteSeminorm PositiveFiniteLpStrictOrder LinfinitySequenceEnvelope FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingNormTriangle.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m.+1).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m.+1).
Local Notation LM := (@euclidean_lebesgue_is_measure R m.+1).
Variables (s : R) (E : set X).
Local Notation U := (@metric_open_ball R X 0 s).
Local Notation C := (@metric_closed_ball R X 0 s).
Local Notation nu := (measure_restrict Leb E).
Local Notation mu := (measure_restrict Leb U).
Local Notation L2 mu := (total_scalar_lp mu (2:R)%:E).
Local Notation N2 mu := (finite_total_scalar_lp_norm mu (2:R)%:E).

Lemma mk2_9_22_closed_base_restriction :
  0 < s -> E `<=` C -> measure_restrict mu E = nu.
Proof.
move=> s0 EC; apply: funext=> S.
rewrite /measure_restrict setIA.
have sphere := @euclidean_sphere_null R m s s0.
have include : E `&` S `<=` (U `&` E `&` S) `|` [set x : X | NX x=s].
  move=> x [Ex Sx].
  case: (pselect (U x))=> [Ux|outside]; first by left; split; [split|].
  right; apply/eqP; rewrite eq_le; apply/andP; split.
  - have h := EC x Ex; by move: h; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  rewrite leNgt; apply/negP=> small.
  apply: outside.
  by rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
have upper := measure_binary_cover LM include.
rewrite sphere adde0 in upper.
apply/eqP; rewrite eq_le upper andbT.
exact: (@measure_mono R X Leb LM (U `&` E `&` S) (E `&` S) (fun x hx => conj hx.1.2 hx.2)).
Qed.

Theorem mk2_9_22_matching_ltwo_triangle (k extension difference : X -> R) (factor : R) :
  0 < s -> E `<=` C -> measure_measurable Leb E -> 0 <= factor ->
  L2 nu k -> L2 mu extension -> L2 mu difference ->
  (forall x, 0 <= k x) -> (forall x, 0 <= difference x) ->
  (forall x, E x -> k x <= `|extension x|+factor*difference x) ->
  N2 nu k <= N2 mu extension+factor*N2 mu difference.
Proof.
move=> s0 EC measured factor0 Lk Le Ld k0 d0 pointwise.
have measure_nu := measure_restrict_is_measure LM E.
have measure_mu := measure_restrict_is_measure LM U.
have same := mk2_9_22_closed_base_restriction s0 EC.
have p1 : 1 <= (2:R) by rewrite ler1n.
have local g : L2 mu g -> L2 nu g /\ N2 nu g <= N2 mu g.
  move=> g_lp.
  have h := @gt_7_2_restriction_lp_bound R X mu measure_mu 2 p1 E (measure_restrict_measurable _ measured) g g_lp.
  by rewrite same in h.
have [e_lp e_bound] := local extension Le.
have [d_lp d_bound] := local difference Ld.
pose a x := `|extension x|.
pose b x := factor*difference x.
have a_lp := @total_scalar_lp_absolute R X nu measure_nu (2:R)%:E extension e_lp.
have b_lp := @total_scalar_lp_scale R X nu measure_nu (2:R)%:E factor difference d_lp.
have sum_lp := @total_scalar_lp_add R X nu measure_nu (2:R)%:E a b a_lp b_lp.
have ae : measure_almost_everywhere nu [set x | k x <= a x+b x].
  apply: (@measure_almost_everywhere_mono R X nu measure_nu E _ _
    (@measure_restrict_outside_null R X Leb LM E (~` E) (fun _ hx => hx))).
  exact: pointwise.
have order := @positive_finite_lp_norm_almost_order R X nu measure_nu 2 k (fun x => a x+b x) Lk sum_lp
  k0 (fun x => addr_ge0 (normr_ge0 _) (mulr_ge0 factor0 (d0 x))) ae.
have norm_laws := finite_total_scalar_lp_norm_laws measure_nu (2:R)%:E.
have triangle := function_seminorm_triangle norm_laws a_lp b_lp.
have absolute := @finite_total_scalar_lp_norm_order R X nu measure_nu (2:R)%:E a extension a_lp e_lp
  (fun x => ltac:(by rewrite /a normr_id)).
have b_norm := function_seminorm_scale norm_laws factor d_lp.
rewrite (ger0_norm factor0) in b_norm.
apply: le_trans order (le_trans triangle _).
fold b; rewrite b_norm; apply: lerD.
- exact: le_trans absolute e_bound.
exact: (@ler_wpM2l R factor factor0 _ _ d_bound).
Qed.

End DecayMatchingNormTriangle.
