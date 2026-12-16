(** OpenAI (2026), Propositions 7.3 and 8.4.
    Vanishing mass density above the region of influence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import IndexedBallSelection EuclideanMetricSeparability
  MeasureIndexedCover MeasureDisjointSupport
  NonnegativeSum NonnegativeSumScale.
From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  LipschitzUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InfluenceCover.
From OpenAI2026aer Require Import InfluenceLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftDensity.
Variables (R : realType) (m n : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation N k := (inner_norm (IP k)).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation B := (@metric_closed_ball R Y).
Local Notation ball := (@metric_closed_ball R X).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (T : Y -> R) (f : X -> Y) (g : Y -> X) (G : set Y).
Variables (A : R -> set X) (C L P D a : R) (b : X).
Local Notation d := (fun x => T (f x)/2).
Local Notation K := (9*C+5*L).
Local Notation I := [set y | 0 < T y].
Variables (mu : set X -> \bar R) (M : R).
Hypotheses (mm : is_measure mu) (mp : 0 < M) (ap : 0 < a)
  (cp : 0 < C) (lp : 0 < L) (pp : 0 < P) (dp : 0 < D)
  (tent : forall y z, `|T y-T z| <= N m (y-z))
  (origin : forall y, T y <= N m y)
  (lip : is_metric_lipschitz_bound G g L)
  (growth : forall x s, ball b a x -> 0 < s <= a ->
    (mu (ball x s) <= (M*s^+m)%:E)%E)
  (density : forall e, 0 < e -> exists delta, 0 < delta /\
    forall r, 0 < r <= delta -> (vol (I `&` B 0%R r) <= (e*r^+m)%:E)%E)
  (data : forall r, 0 < r <= a -> forall x, A r x ->
    [ /\ G (f x), N n (x-g (f x)) <= C*T (f x),
      0 < T (f x), N m (f x) <= P*r & N n (x-b) <= D*r ]).

(** Source for [aer_lift_density]: blueprint in:finish,
    eq:in:influencemass. Apply the mass bound only after placing
    the enlarged balls inside the initial range of radii. *)
Theorem aer_lift_density (e : R) :
  0 < e -> exists delta, 0 < delta /\
    forall r, 0 < r <= delta -> (mu (A r) <= (e*r^+m)%:E)%E.
Proof.
move=> ep.
pose Q := M*K^+m/omega.
have op := (euclidean_unit_ball_volumeE R m).2.
have kp : 0 < K by rewrite addr_gt0 ?mulr_gt0.
have qp : 0 < Q by rewrite /Q divr_gt0 ?mulr_gt0 ?exprn_gt0.
have tp := mulr_gt0 (ltr0n R 2) pp.
have ep' := divr_gt0 (divr_gt0 ep qp) (exprn_gt0 m tp).
have [delta [pos small]] := density ep'.
exists (Num.min a (Num.min (a/D) (Num.min (a/(K*P)) (delta/(2*P))))).
split; first by rewrite !lt_min ap !divr_gt0 ?mulr_gt0.
move=> r; rewrite !le_min=> /andP[rp /andP[ra /andP[rr /andP[kr dr]]]].
have rr0 := andb_true_intro (conj rp ra).
have far x (ax : A r x) : G (f x) by have [gx _ _ _ _] := data rr0 ax.
have ht x (ax : A r x) : N n (x-g (f x)) <= C*T (f x).
  by have [_ low _ _ _] := data rr0 ax.
have pt x (ax : A r x) : 0 < T (f x) by have [_ _ low _ _] := data rr0 ax.
have sz x (ax : A r x) : N m (f x) <= P*r by have [_ _ _ le _] := data rr0 ax.
have grow x (ax : A r x) : (mu (ball x (K*d x)) <= (M*(K*d x)^+m)%:E)%E.
  apply: growth.
  - have [_ _ _ _ le] := data rr0 ax.
    rewrite /metric_closed_ball /= inner_metric_distanceE -opprB inner_normN.
    apply: (le_trans le); by rewrite mulrC -ler_pdivlMr.
  have /andP[dpos le] := (aer_influence_radius tent origin pt sz ax).1.
  rewrite (mulr_gt0 kp dpos) /=.
  apply: (le_trans (ler_wpM2l (ltW kp) le)).
  by rewrite mulrA mulrC -ler_pdivlMr ?mulr_gt0.
have compare := aer_influence_lift cp lp tent origin lip far ht pt sz mm mp grow.
rewrite setIC [2*(P*r)]mulrA in compare.
have good : 0 < 2*P*r <= delta by rewrite (mulr_gt0 tp rp) /= mulrC -ler_pdivlMr.
have qp' : (0 <= Q%:E)%E by rewrite lee_fin ltW.
apply: (le_trans compare (le_trans (lee_wpmul2l qp' (small _ good)) _)).
rewrite -EFinM lee_fin [(2*P*r)^+m]exprMn [e/Q/_*_]mulrA divfK
  ?(gt_eqF (exprn_gt0 m tp)) //.
by rewrite mulrA [Q*_]mulrC divfK ?(gt_eqF qp).
Qed.

End LiftDensity.
