(** OpenAI (2026), Proposition 7.4. The failed balls used on a small neighbourhood of the centre *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance FailureTent InitialInfluence
  CentreWitness TentGeometry CurvaturePower FailedBalls.
From mathcomp Require Import ring lra.
From Federer Require Import FiniteCoordinates HomInner HomInnerCoordinates
  InnerNormedTopology EuclideanSubmanifoldUP MeasureBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RadialWeights TangentTensor TensorDerivative
  RelativeDerivative MeanField ReferenceWeight TubeJacobian IntegralCauchy.

From OpenAI2026aer Require Import CentreData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardLocalSeparation.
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


(** Source for [aer_inward_local_separation]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. The ball tests
    are needed only near the centre, at scales small compared
    with the outer radius. *)
Definition aer_inward_local_separation :=
  exists d : R, 0 < d /\ forall r, 0 < r <= d -> forall x y ell,
    U x -> t x < r^+2 -> failures (y,ell) -> N0 (y-foot x) < ell ->
    T x <= 2*ell -> 4*(a0*ell) <= r/2 -> failed x ell (ell^+j).

Hypotheses (limits : aer_failure_limits failures K) (k1 : 1 < K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (ap : 0 < A) (cp : 0 < C) (a0p : 0 < a0)
  (order : (m+4 <= j)%N)
  (compare : forall x, U x -> N0 (foot x) <= A*R0 x)
  (height : forall x, U x -> measure_support mu x -> z x <= C*(T x)^+j)
  (curvature : forall x, U x -> curv (P x) <= C*(T x)^+i)
  (separation : aer_inward_local_separation).

(** Source for [aer_inward_local_witness]: blueprint ce:weights,
    eq:ce:witness and eq:ce:payingweights. One choice of the
    outer radius works for both powers of the tent function. *)
Theorem aer_inward_local_witness :
  exists d, 0 < d /\
    forall r, 0 < r <= d ->
    (forall x, U x -> measure_support mu x -> t x < r^+2 -> 0 < z x ->
      exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
        z x <= C*2^+j*ell^+j & failed x ell (ell^+j) ]) /\
    (forall x, U x -> t x < r^+2 -> 0 < curv (P x) ->
      exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
        curv (P x) <= C*2^+i*ell^+i & failed x ell (ell^+j) ]).
Proof.
have [b [bp test]] := separation.
have apos : 0 < 4*a0 by rewrite mulr_gt0.
have ep : 0 < 1/2/(4*a0) by rewrite !divr_gt0.
have [d [dp pick]] := aer_tent_small_witness limits k1 bound ap ep.
have j4 := leq_trans (leq_addl m 4) order.
have jp := leq_trans (erefl true : (0 < 4)%N) j4.
have plus : (j < j+j)%N by rewrite -[ltnLHS]addn0 ltn_add2l.
have ip : (0 < i)%N by rewrite subn_gt0 mul2n -addnn; exact (leq_ltn_trans j4 plus).
exists (Num.min d b); split; first by rewrite lt_min dp bp.
move=> r; rewrite le_min=> /andP[rp /andP[rd rb]].
have use x (ux : U x) (tx : t x < r^+2) k0 v :
    (0 < k0)%N -> 0 < v -> v <= C*(T x)^+k0 ->
    exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
      v <= C*2^+k0*ell^+k0 & failed x ell (ell^+j) ].
  move=> kp vp cap.
  have [_ _ le] := aer_centre_distance tube dist ap compare rp ux tx.
  have active : 0 < T x.
    apply: contrapT=> off.
    have nil := aer_tent_off_influence limits bound kp (ltW vp) cap off.
    by rewrite nil ltxx in vp.
  have [y [ell [fy es near deep small]]] :=
    pick r (introT andP (conj rp rd)) _ le active.
  have high := aer_tent_witness_power limits bound deep (ltW cp) cap.
  have low : T x <= 2*ell.
    have nx := inner_norm_nonnegative (@euclidean_inner_productP R m) (y-foot x).
    apply: ltW; rewrite mulrC -ltr_pdivrMr //.
    apply: (lt_le_trans deep); by rewrite lerBlDr; exact (ler_wpDr nx (lexx _)).
  have size : 4*(a0*ell) <= r/2.
    rewrite mulrA mulrC -ler_pdivlMr //.
    by move: (ltW small); rewrite mul1r mulrC -mulrA.
  exists ell; split=> //.
  exact (test r (introT andP (conj rp rb)) x y ell ux tx fy near low size).
split.
- by move=> x ux sx tx pos; exact (use x ux tx _ _ jp pos (height ux sx)).
by move=> x ux tx pos; exact (use x ux tx _ _ ip pos (curvature ux)).
Qed.
End InwardLocalSeparation.
