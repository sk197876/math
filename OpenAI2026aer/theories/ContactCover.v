(** OpenAI (2026), proof of Proposition 4.3.
    Cover the contact centres by the original balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp cardinality functions classical_sets reals constructive_ereal ereal
  topology normedtype ring lra.
From Federer Require Import RealMetricBackground GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric InnerNormedTopology
  MetricSubsetBackground MetricSubsetSeparability EuclideanMetricSeparability
  MetricClosedBalls CountablyClosedFamilyUP DirectionalLimitationUP
  DirectionalLimitationLaws EuclideanDirectionalLimitation
  CenteredBallCoverUP CenteredBallCover SmallRadiusNeighborhood
  DisjointDenseBallFamilies NonnegativeSum NonnegativeSumScale
  MeasureUP MeasureBasic MeasureDisjointSupport FiniteCoverMeasureBounds
  TopologicalBorel.
From OpenAI2026aer Require Import ContactBorelSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Cover.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation measure := (set X -> \bar R).
Local Notation ball := (@metric_closed_ball R V).

(** Source for [aer_contact_colour_bound]: blueprint eq:ct:good-total
    and eq:ct:bad-total. It suffices to estimate each disjoint
    subfamily of the original closed balls. *)
Definition aer_contact_colour_bound (C : R) :=
  forall (h : measure) (T : set X) (F : set (set X)) (r b : R),
    is_measure h -> 0 < r ->
    @is_small_closed_ball_family R V r F ->
    @has_small_centered_balls R V r F T ->
    (forall G, G `<=` F -> set_family_disjoint G ->
      (nonnegative_sum G h <= b%:E)%E) -> (h T <= (C*b)%:E)%E.

(** Source for [aer_contact_covering]: blueprint eq:ct:good-total.
    Federer 2.8.9 and 2.8.14 give a number of colours
    depending only on the dimension. Separability gives
    countability in each colour. *)
Theorem aer_contact_covering :
    exists C : R, 0 < C /\ aer_contact_colour_bound C.
Proof.
have third : (0 : R) < 1/3 by lra.
have [z limit] := @euclidean_directional_limitation R n (1/3)
  (introT andP (conj third (lexx _))).
pose N := (2*z+1)%N.
exists N%:R; split; first by rewrite ltr0n /N addn1.
move=> h T F r b hm rp small cent cost.
have lim := @directional_limit_subset R V T setT +oo%E (1/3) z
  (subsetT T) limit.
have cap : (r%:E < (1/2 : R)%:E * +oo)%E.
  rewrite extended_half_radius_boundE; exact: ltry.
have [G sel] := @federer_2_8_14 R V T +oo%E (1/3) r z F lim rp cap small cent.
have sep := @metric_subset_separable R V setT (@euclidean_metric_separable R n).
pose U i := \bigcup_(B in G i) B.
have colour i : (h (U i) <= b%:E)%E.
  have sub := @finite_ball_cover_members X F T N G sel i.
  have dis := @finite_ball_cover_disjoint X F T N G sel i.
  have count : countable (G i).
    apply: (@separable_centered_disjoint_balls_countable R V setT (G i) sep _ dis).
    move=> B gb; have [x [s [/andP[sp _] eq]]] := small B (sub B gb).
    by exists x,s; split=> //; split.
  exact (le_trans (@measure_countable_cover R X h hm (U i) (G i)
    count (fun _ hx => hx)) (cost (G i) sub dis)).
have hT := @measure_finite_indexed_cover R X [the finType of 'I_N] h hm T U
  (@finite_ball_cover_covers X F T N G sel).
have cmp : (\sum_i h (U i) <= \sum_(i : 'I_N) b%:E)%E.
  by apply: lee_sum=> i _; exact: colour.
have le := le_trans hT cmp.
by rewrite sumEFin sumr_const card_ord -mulr_natl in le.
Qed.

Variable C : R.
Hypothesis cover : aer_contact_colour_bound C.
Variables h nu : measure.
Hypotheses (mh : is_measure h) (fn : @aer_contact_finite_measure R V nu).
Let mn := aer_contact_is_measure fn.

(** Source for [aer_contact_good_total]: blueprint eq:ct:good-total.
    No measurability of the set of centres is required.
    Each chosen ball lies wholly in the event E. *)
Theorem aer_contact_good_total (T E : set X) (a r : R) :
    0 <= a -> 0 < r ->
    (forall x, T x -> exists s, 0 < s <= r /\ ball x s `<=` E /\
      (h (ball x s) <= a%:E * nu (ball x s))%E) ->
    (h T <= (C*(a*fine (nu E)))%:E)%E.
Proof.
move=> ap rp good.
pose F := [set B : set X | B `<=` E /\ (h B <= a%:E * nu B)%E /\
  exists x s, 0 < s < r+1 /\ B = ball x s].
have small : @is_small_closed_ball_family R V (r+1) F by move=> B [_ [_ b]].
have cent : @has_small_centered_balls R V (r+1) F T.
  move=> x tx; have [s [/andP[sp sr] [inE cmp]]] := good x tx.
  have bound : 0 < s < r+1 by apply/andP; split; lra.
  exists s; split=> //; split=> //; split=> //; by exists x,s.
have rp' : 0 < r+1 by lra.
apply: (@cover h T F (r+1) (a*fine (nu E)) mh rp' small cent)=> G sub dis.
have meas B : G B -> measure_measurable nu B.
  move=> gb; have [x [s [_ ->]]] := (sub B gb).2.2.
  apply: (@aer_contact_borel_sets R V _ fn).
  apply: closed_borel_set; exact: metric_closed_ball_closed.
have le := @measure_disjoint_sum_bound R X [the choiceType of set X]
  nu mn E G id (fun B gb => (sub B gb).1) meas dis.
have cmp := @nonnegative_sum_mono R [the choiceType of set X] G h
  (fun B => (a%:E * nu B)%E) (fun B gb => (sub B gb).2.1).
rewrite nonnegative_sum_scale // in cmp; last by move=> B _; exact: measure_nonnegative.
rewrite EFinM fineK; last first.
  rewrite (ge0_fin_numE (measure_nonnegative mn E)).
  exact (le_lt_trans (@measure_mono R X _ mn E setT (subsetT _))
    (aer_contact_finite fn)).
by apply: (le_trans cmp); apply: lee_wpmul2l.
Qed.
End Cover.
