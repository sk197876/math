(** OpenAI (2026), Propositions 7.3 and 8.4.
    A covering estimate for mass above the region of influence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import IndexedBallSelection EuclideanMetricSeparability
  MeasureIndexedCover MeasureDisjointSupport
  NonnegativeSum NonnegativeSumScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfluenceCover.
Variables (R : realType) (m : nat) (X : choiceType).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation B := (@metric_closed_ball R Y).
Variables (mu : set X -> \bar R) (vol : set Y -> \bar R).
Hypotheses (mm : is_measure mu) (mv : is_measure vol)
  (meas : forall y r, measure_measurable vol (B y r)).
Variables (f : X -> Y) (d : X -> R) (A : set X) (I : set Y).
Local Notation base x := (B (f x) (d x)).
Local Notation lift x := (A `&` (f @^-1` B (f x) (5*d x))).

(** Source for [aer_influence_lift_cover]: blueprint ce:center,
    eq:ce:influence, and in:finish, eq:in:influencemass. Index the
    base balls by the points above them. Compare the masses on the
    two spaces before summing over the disjoint balls. *)
Theorem aer_influence_lift_cover (C : R) :
  0 <= C -> (forall x, A x -> 0 < d x) ->
  (exists M, forall x, A x -> d x <= M) ->
  (forall x, A x -> base x `<=` I) ->
  (forall x, A x -> (mu (lift x) <= C%:E * vol (base x))%E) ->
  (mu A <= C%:E * vol I)%E.
Proof.
move=> cp pos bound inside cell.
have [J [sub [count [dis [_ cover]]]]] :=
  @indexed_bounded_radius_disjoint_fivefold_cover R Y X A f d
    (euclidean_metric_separable R m) pos bound.
have inc : A `<=` (\bigcup_(x in J) lift x)%classic.
  move=> x ax.
  have img : (f @` A) (f x) by exists x.
  have [y jy near] := cover (f x) img.
  by exists y=> //; split.
have sum := @measure_indexed_cover R X X mu mm A J (fun x => lift x) count inc.
have cmp : (nonnegative_sum J (fun x => mu (lift x)) <=
    nonnegative_sum J (fun x => C%:E * vol (base x)))%E.
  apply: nonnegative_sum_mono=> x jx; exact (cell x (sub x jx)).
have scale := @nonnegative_sum_scale R X J (fun x => vol (base x)) C cp
  (fun x _ => measure_nonnegative mv _).
have high := @measure_disjoint_sum_bound R Y X vol mv I J (fun x => base x)
  (fun x jx => inside x (sub x jx)) (fun x _ => meas _ _) dis.
have ce : (0 <= C%:E)%E by rewrite lee_fin.
rewrite scale in cmp.
exact (le_trans sum (le_trans cmp (lee_wpmul2l ce high))).
Qed.

End InfluenceCover.
