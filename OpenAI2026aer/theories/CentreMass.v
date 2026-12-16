(** OpenAI (2026), Propositions 7.3 and 7.4.
    Mass of the part of the tube over a base ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype
  ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import MetricClosedBalls MetricDensities PartialFunctionUP
  InnerNormInequalities EuclideanBallVolume MeasureBasic.
From OpenAI2026aer Require Import StationaryDensity ProjectionMass
  LocalMassControl NearestTube BaseDistance CentreData FailureTent InitialInfluence TentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreMass.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variable b : X.
Local Notation B := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R m).
Hypotheses (ob : U b) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).

(** Source for [aer_ambient_mass]: blueprint ce:new-typical,
    ce:weights, after eq:ce:witness. First fix the factor by
    which the radius of the ambient ball has to be enlarged. *)
Lemma aer_ambient_mass (l : R) (ou : open U) (lp : 0 < l) :
  exists d M, 0 < d /\ 0 < M /\
    forall r, 0 < r <= d -> (mu (B b (l*r)) <= (M*r^+m)%:E)%E.
Proof.
have [e ep near] := (metricType_numDomainType.nbhs_mdistP b U).1
  (open_nbhs_nbhs (conj ou ob)).
have {}ep : (0 : R) < e by [].
have small : B b (e/2) `<=` U.
  by move=> y hy; apply: near; apply: le_lt_trans hy _; lra.
have [v [density _ _]] := aer_2_1_density_closed_balls ou integral stationary
  (divr_gt0 ep (ltr0n R 2)) small.
have [a [ap mass]] := aer_uniform_ball_mass ou integral stationary ob density.
pose M := (v+1)*omega*2^+m * l^+m.
exists (a/l), (Num.max 1 M); split; first by rewrite divr_gt0.
split; first by rewrite lt_max ltr01.
move=> r /andP[rp le].
have sr : 0 < l*r <= a by rewrite mulr_gt0 // mulrC -ler_pdivlMr.
have bb : B b (l*r) b by rewrite /metric_closed_ball /= mdistxx (ltW (andP sr).1).
apply: (le_trans ((mass _ sr).2 _ _ bb (andb_true_intro (conj (andP sr).1 (lexx _))))).
rewrite lee_fin exprMn mulrA.
by apply: (ler_wpM2r (exprn_ge0 _ (ltW rp))); rewrite le_max lexx orbT.
Qed.

Variables (S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation t := (fun x : X => s (P x)).
Local Notation R0 := (fun x : X => rho (P x)).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N0 := (inner_norm (@euclidean_inner_productP R m)).
Variables (horizontal : X -> Y) (failures : set (Y * R)).
Local Notation foot := (fun x : X => horizontal (P x)).
Local Notation T := (fun x : X => aer_tent failures (foot x)).
Local Notation region := (horizontal @^-1` aer_influence failures).
Variables (K A C : R) (j : nat).
Hypotheses (limits : aer_failure_limits failures K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (ap : 0 < A) (cp : 0 < C)
  (order : (m+4 <= j)%N)
  (compare : forall x, U x -> N0 (foot x) <= A*R0 x)
  (height : forall x, U x -> measure_support mu x -> z x <= C*(T x)^+j)
  (base_bound : forall x, U x -> N (P x-b) <= A*R0 x).
Local Notation disk r := [set y : X | s y < r^+2].

(** Source for [aer_centre_mass]: blueprint ce:weights, proof
    of eq:ce:height. A base ball of radius r lifts, on the
    support, into an ambient ball of radius (A+C A^2)r. *)
Theorem aer_centre_mass :
  exists d M, 0 < d /\ 0 < M /\
    forall r, 0 < r <= d -> (V (base @^-1` (disk r)) <= (M*r^+m)%:E)%E.
Proof.
have pos := mulr_gt0 cp (exprn_gt0 2 ap).
have [d [M [dp [mp mass]]]] := aer_ambient_mass (aer_tube_open tube) (addr_gt0 ap pos).
exists (Num.min d 1), M; split; first by rewrite lt_min dp ltr01.
split=> // r /andP[rp le].
move: le; rewrite le_min=> /andP[rd r1].
change (mu (P @^-1` (disk r)) <= (M*r^+m)%:E)%E.
rewrite (aer_weight_on_support integral.1).
apply: (le_trans _ (mass r (andb_true_intro (conj rp rd)))).
apply: (measure_mono (local_varifold_weight_is_measure integral.1)).
move=> x [[ux sx] tx].
have [_ lin _] := aer_centre_displacement tube dist limits bound ap cp order
  compare height (andb_true_intro (conj rp r1)) ux sx tx.
have [/andP[_ lt] _ _] := aer_centre_distance tube dist ap compare rp ux tx.
apply: (le_trans (metric_triangle b (P x) x)).
rewrite !inner_metric_distanceE -[b-_]opprB -[P x-x]opprB !inner_normN mulrDl.
exact (lerD (le_trans (base_bound ux) (ler_wpM2l (ltW ap) (ltW lt)))
  (le_trans lin (ler_wpM2l (ltW pos) (ltW lt)))).
Qed.
(** Source for [aer_centre_off]: blueprint ce:center,
    eq:ce:geometry and eq:ce:influence. This assertion holds
    throughout the tube, including the boundary of the influence
    set. *)
Lemma aer_centre_off (x : X) :
  U x -> measure_support mu x -> ~ region (P x) -> x = P x.
Proof.
move=> ux sx off.
have jp := leq_trans (erefl true : (0 < 4)%N) (leq_trans (leq_addl m 4) order).
have nil := aer_tent_off_influence limits bound jp (inner_norm_nonnegative hB _)
  (height ux sx) off.
by apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hB) nil eqxx.
Qed.
End CentreMass.
