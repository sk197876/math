(** OpenAI (2026), Propositions 7.3 and 8.4.
    A fivefold covering on the initial plane and its lift to the tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfluenceLift.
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
Variables (A : set X) (C L r : R).
Local Notation d := (fun x => T (f x)/2).
Local Notation K := (9*C+5*L).
Local Notation I := [set y | 0 < T y].
Hypotheses (cp : 0 < C) (lp : 0 < L)
  (tent : forall y z, `|T y-T z| <= N m (y-z))
  (origin : forall y, T y <= N m y)
  (lip : is_metric_lipschitz_bound G g L)
  (range0 : forall x, A x -> G (f x))
  (height : forall x, A x -> N n (x-g (f x)) <= C*T (f x))
  (pos : forall x, A x -> 0 < T (f x))
  (size : forall x, A x -> N m (f x) <= r).

(** Source for [aer_influence_radius]: blueprint ce:center,
    eq:ce:tent and eq:ce:influence. Half the value of the tent
    gives a closed ball inside its positive set. *)
Lemma aer_influence_radius x : A x ->
  0 < d x <= r /\ B (f x) (d x) `<=` (B 0 (2*r) `&` I).
Proof.
move=> ax.
have tp := pos ax.
have small := le_trans (origin (f x)) (size ax).
have dr : 0 < d x <= r.
  rewrite /= divr_gt0 ?ltr0n //.
  by rewrite /=; apply: (le_trans _ small); rewrite ler_pdivrMr ?ltr0n // (ler_pMr _ tp) ler1n.
split=> // y by0; split.
- apply: (le_trans (metric_triangle (0 : Y) (f x) y)).
  rewrite inner_metric_distanceE sub0r inner_normN mulr_natl mulr2n.
  exact (lerD (size ax) (le_trans by0 (andP dr).2)).
have near : N m (f x-y) <= T (f x)/2 := by0.
have low := le_trans (ler_norm _) (le_trans (tent (f x) y) near).
change (is_true (0 < T y)); lra.
Qed.

(** Source for [aer_influence_cell]: blueprint ce:center,
    eq:ce:geometry, and in:finish, eq:in:influencemass.
    The displacement estimate and the Lipschitz bound for the
    graph give a single ambient ball over the fivefold enlargement. *)
Lemma aer_influence_cell x : A x ->
  A `&` f @^-1` B (f x) (5*d x) `<=` ball x (K*d x).
Proof.
move=> ax y [ay near].
have nx : T (f x) = 2*d x by rewrite /= mulrC divfK ?pnatr_eq0.
have xy : N m (f x-f y) <= 5*d x := near.
have ty : T (f y) <= 7*d x.
  have le := tent (f y) (f x).
  rewrite -[f y-f x]opprB inner_normN in le.
  have low := le_trans (ler_norm _) (le_trans le xy).
  by lra.
have first : mdist x (g (f x)) <= C*(2*d x).
  by rewrite inner_metric_distanceE -nx; exact (height ax).
have last : mdist (g (f y)) y <= C*(7*d x).
  rewrite inner_metric_distanceE -opprB inner_normN.
  exact (le_trans (height ay) (ler_wpM2l (ltW cp) ty)).
have middle := le_trans (lip.2 _ _ (range0 ax) (range0 ay)) (ler_wpM2l (ltW lp) near).
apply: (le_trans (metric_triangle x (g (f x)) y)).
apply: (le_trans (lerD first (le_trans (metric_triangle (g (f x)) (g (f y)) y)
  (lerD middle last)))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Variables (mu : set X -> \bar R) (M : R).
Hypotheses (mm : is_measure mu) (mp : 0 < M)
  (growth : forall x, A x ->
    (mu (ball x (K*d x)) <= (M*(K*d x)^+m)%:E)%E).

(** Source for [aer_influence_lift]: blueprint in:finish,
    eq:in:influencemass. Only balls centred in A and with the
    specified radii require the mass bound. *)
Theorem aer_influence_lift :
  (mu A <= (M*K^+m/omega)%:E * vol (B 0%R (2*r)%R `&` I))%E.
Proof.
have op := (euclidean_unit_ball_volumeE R m).2.
have kp : 0 < K by rewrite addr_gt0 ?mulr_gt0.
have cost := divr_gt0 (mulr_gt0 mp (exprn_gt0 m kp)) op.
have mv := euclidean_lebesgue_is_measure R m.
have meas y t : measure_measurable vol (B y t).
  have cb := @euclidean_closed_metric_ball_compact R m y t.
  exact (borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
    (closed_borel_set (compact_closed (@metric_hausdorff R Y) cb))).
apply: (aer_influence_lift_cover mm mv meas (f:=f) (d:=d) (ltW cost)).
- move=> x ax; exact (andP (aer_influence_radius ax).1).1.
- exists r=> x ax; exact (andP (aer_influence_radius ax).1).2.
- move=> x ax; exact (aer_influence_radius ax).2.
move=> x ax; apply: (le_trans (measure_mono mm (aer_influence_cell ax))).
apply: (le_trans (growth ax)).
have dp := (andP (aer_influence_radius ax).1).1.
rewrite (euclidean_closed_ball_normalized_volume (f x) (ltW dp)) -EFinM lee_fin.
by rewrite exprMn !mulrA divfK ?(gt_eqF op).
Qed.
End InfluenceLift.
