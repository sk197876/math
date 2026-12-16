(** OpenAI (2026), Propositions 7.3 and 7.4.
    The two estimates in terms of the first failed scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance FailureTent InitialInfluence
  CentreWitness CurvaturePower FailedBalls.
From mathcomp Require Import ring lra.
From Federer Require Import FiniteCoordinates HomInner HomInnerCoordinates
  InnerNormedTopology EuclideanSubmanifoldUP MeasureBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RadialWeights TangentTensor TensorDerivative
  RelativeDerivative MeanField ReferenceWeight TubeJacobian IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreData.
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
Variables (horizontal chart : X -> Y) (failures : set (Y * R)).
Local Notation foot := (fun x : X => horizontal (P x)).
Local Notation T := (fun x : X => aer_tent failures (foot x)).
Local Notation region := (horizontal @^-1` aer_influence failures).
Variables (K A C a0 b0 c : R) (j : nat) (curv : X -> R).
Local Notation failed := (aer_failed_balls V tube chart a0 b0 c).
Local Notation i := (2*j-4)%N.
Hypotheses (limits : aer_failure_limits failures K) (k1 : 1 < K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (ap : 0 < A) (cp : 0 < C) (a0p : 0 < a0)
  (order : (m+4 <= j)%N)
  (compare : forall x, U x -> N0 (foot x) <= A*R0 x)
  (height : forall x, U x -> measure_support mu x -> z x <= C*(T x)^+j)
  (curvature : forall x, U x -> curv (P x) <= C*(T x)^+i)
  (separation : forall x y ell, U x -> failures (y,ell) ->
    N0 (y-foot x) < ell -> failed x ell (ell^+j)).

(** Source for [aer_centre_distance]: blueprint ce:center,
    after eq:ce:smallfailure. Compare the horizontal coordinate
    and the base distance on the same small ball. *)
Lemma aer_centre_distance (r : R) (x : X) :
  0 < r -> U x -> t x < r^+2 ->
  [ /\ 0 <= R0 x < r, t x = (R0 x)^+2 & N0 (foot x) <= A*r ].
Proof.
move=> rp ux tx.
have sp := aer_tube_range tube ux; have wp := aer_distance_domain dist ux.
have eqn := aer_distance_square dist sp wp.
have rr : 0 <= R0 x.
  case: (aer_distance_unit dist sp wp)=> [[e _]|[pos _]]; last exact (ltW pos).
  by rewrite /= e.
have lt : R0 x < r.
  rewrite ltNge; apply/negP=> rev.
  have le : s (P x) < r^+2 := tx.
  by move: le; rewrite eqn ltNge (lerXn2r 2 (ltW rp) rr rev).
split=> //; first by rewrite rr lt.
exact (le_trans (compare ux) (ler_wpM2l (ltW ap) (ltW lt))).
Qed.

(** Source for [aer_centre_displacement]: blueprint ce:center,
    eq:ce:geometry and eq:ce:influence. Both bounds concern the
    actual displacement from the nearest point. *)
Theorem aer_centre_displacement (r : R) (x : X) :
  0 < r <= 1 -> U x -> measure_support mu x -> t x < r^+2 ->
  [ /\ z x <= C*A^+2*t x, z x <= C*A^+2*R0 x & ~ region (P x) -> x = P x ].
Proof.
move=> /andP[rp r1] ux sx tx.
have [/andP[rr lt] eqn _] := aer_centre_distance rp ux tx.
have h2 := leq_trans (erefl true : (2 <= 4)%N) (leq_trans (leq_addl m 4) order).
have rb : 0 <= R0 x <= 1 by rewrite rr (le_trans (ltW lt) r1).
have [sq lin off] := aer_centre_height limits bound h2 (ltW cp)
  (inner_norm_nonnegative hB _) (height ux sx) rb (compare ux).
split=> //; first by rewrite eqn.
move=> out; apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hB) (off out) eqxx.
by [].
Qed.

(** Source for [aer_centre_failures]: blueprint ce:weights,
    eq:ce:witness. Choose the same range of radii for the height
    and curvature tests, allowing different witnesses at a point. *)
Theorem aer_centre_failures :
  exists d, 0 < d /\
    forall r, 0 < r <= d ->
    (forall x, U x -> measure_support mu x -> t x < r^+2 -> 0 < z x ->
      exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
        z x <= C*2^+j*ell^+j & failed x ell (ell^+j) ]) /\
    (forall x, U x -> t x < r^+2 -> 0 < curv (P x) ->
      exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
        curv (P x) <= C*2^+i*ell^+i & failed x ell (ell^+j) ]).
Proof.
have [d [dp pick]] := aer_centre_witness limits k1 bound a0p ap.
have j4 := leq_trans (leq_addl m 4) order.
have jp := leq_trans (erefl true : (0 < 4)%N) j4.
have plus : (j < j+j)%N by rewrite -[ltnLHS]addn0 ltn_add2l.
have ip : (0 < i)%N by rewrite subn_gt0 mul2n -addnn; exact (leq_ltn_trans j4 plus).
exists d; split=> // r rr; split.
- move=> x ux sx tx pos.
  have [_ _ le] := aer_centre_distance (andP rr).1 ux tx.
  have [y [ell [fy es near small high]]] := pick r rr _ le _ _ _ jp (ltW cp)
    pos (height ux sx).
  exists ell; split=> //; exact (@separation x y ell ux fy near).
move=> x ux tx pos.
have [_ _ le] := aer_centre_distance (andP rr).1 ux tx.
have [y [ell [fy es near small high]]] := pick r rr _ le _ _ _ ip (ltW cp)
  pos (curvature ux).
exists ell; split=> //; exact (@separation x y ell ux fy near).
Qed.

End CentreData.
