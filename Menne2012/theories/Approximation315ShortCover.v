(** Menne (2010), proof of Lemma 3.15(3), p. 394.
    Apply Federer 2.8.5 to the balls associated with density
    points of the short-fibre set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanMetricSeparability
  EuclideanLebesgueDimensions MetricClosedBalls
  MeasureUP MeasureBasic MeasureSplit MeasureIndexedCover MeasureCountableAdditivity
  NonnegativeSum NonnegativeSumScale.
From Menne2012 Require Import Approximation315BallSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShortCover.
Variables (R : realType) (n : nat).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation B := (@metric_closed_ball R Y).
Variable nu : set Y -> \bar R.
Variables (Z good base : set Y) (r : R).

(** Source for [menne_3_15_short_cover_bound]: Menne (2010),
    3.15(3), p. 394. Choose a disjoint subfamily, use its
    fivefold enlargement to cover the density points, and sum. *)
Theorem menne_3_15_short_cover_bound :
  is_measure nu -> (forall a t, measure_measurable nu (B a t)) ->
  L (Z `\` good) = 0%E ->
  (forall z, good z -> exists a t, 0 < t <= r /\ B a t z /\ B a t `<=` base /\
    (L (B a (5*t)) <= (6*(5:R)^+n)%:E * nu (B a t))%E) ->
  (L Z <= (6*(5:R)^+n)%:E * nu base)%E.
Proof.
move=> measure_nu meas_ball null_bad witness.
pose K := (6*(5:R)^+n).
have K0 : 0 <= K by rewrite /K mulr_ge0 ?ler0n ?exprn_ge0.
pose valid (S : set Y) (u : Y * R) :=
  0 < u.2 <= r /\ S = B u.1 u.2 /\ S `<=` base /\
  (L (B u.1 (5*u.2)) <= K%:E * nu S)%E.
pose family := [set S | exists u, valid S u].
have inside_family : good `<=` \bigcup_(S in family) S.
  move=> z Gz; have [a [t [range [inside [Tbase comparison]]]]] := witness z Gz.
  by exists (B a t)=> //; exists (a,t).
have choices S : exists u : Y * R, family S -> valid S u.
  case: (pselect (family S))=> [[u law]|not_S]; first by exists u.
  by exists (0,1).
have [ball ball_law] := choice choices.
pose a S := (ball S).1.
pose t S := (ball S).2.
have positive S : family S -> 0 < t S.
  by move=> hS; exact: (andP (ball_law S hS).1).1.
have represents S : family S -> S = B (a S) (t S).
  by move=> hS; exact: (ball_law S hS).2.1.
have radius_bound S : family S -> t S <= r.
  by move=> hS; exact: (andP (ball_law S hS).1).2.
have [D [D_family [D_count [D_disjoint D_cover]]]] :=
  @menne_3_15_disjoint_fivefold_balls R n family a t r positive radius_bound represents.
have covers_good : good `<=` \bigcup_(S in D) B (a S) (5*t S).
  exact: subset_trans inside_family D_cover.
have measure_L := @euclidean_lebesgue_is_measure R n.
have good_bound := @measure_indexed_cover R Y (set Y) L measure_L good D
  (fun S => B (a S) (5*t S)) D_count covers_good.
have sum_bound : (nonnegative_sum D (fun S => L (B (a S) (5*t S))) <=
    nonnegative_sum D (fun S => K%:E * nu S))%E.
  by apply: nonnegative_sum_mono=> S hD; exact: (ball_law S (D_family S hD)).2.2.2.
have scale := @nonnegative_sum_scale R (set Y) D nu K K0 (fun S _ => measure_nonnegative measure_nu _).
have disjoint_balls x y : D x -> D y -> x != y -> forall z, x z -> y z -> False.
  move=> Dx Dy xy z zx zy.
  have different : x <> y by move=> eq; move: xy; rewrite eq eqxx.
  have both : (x `&` y) z by split.
  by move: both; rewrite (D_disjoint _ _ Dx Dy different).
have D_meas S : D S -> measure_measurable nu S.
  by move=> hD; rewrite (represents S (D_family S hD)); apply: meas_ball.
have mass := @measure_countable_disjoint_additivity R Y (set Y) nu measure_nu D id
  D_count D_meas disjoint_balls.
have union_sub : (\bigcup_(S in D) S) `<=` base.
  by move=> x [S Ds Sx]; exact: (ball_law S (D_family S Ds)).2.2.1 x Sx.
have Z_good : Z `<=` good `|` (Z `\` good).
  by move=> z Zz; case: (pselect (good z))=> hz; [left | right].
have Z_mass := @measure_binary_cover R Y L measure_L _ _ _ Z_good.
rewrite null_bad adde0 in Z_mass.
apply: le_trans Z_mass (le_trans good_bound _).
apply: le_trans sum_bound _.
rewrite scale -mass.
apply: lee_wpmul2l; first by rewrite lee_fin.
exact: (@measure_mono R Y nu measure_nu _ _ union_sub).
Qed.

End ShortCover.
