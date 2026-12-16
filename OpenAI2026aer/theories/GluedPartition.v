(** OpenAI (2026), Proposition 7.3. Uniform partitions from the cover at one scale *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp finmap classical_sets functions cardinality reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric InnerNormInequalities FiniteCoordinates RealMetricBackground
  MetricClosedBalls CoveringFamilyUP TruncatedComplementDistanceUP
  TruncatedComplementDistanceSealed OpenCoverClearanceUP OpenCoverClearanceSealed
  FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionOverlapNeighborhood.

From Federer Require Import RealNormUP HilbertFormCompactness ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm NormDifferentialUP
  NormHigherDifferentialUP NormRegularity FiniteFamilySumUP NormPartitionUnityUP
  CompactSupportFunctionUP EuclideanPartitionBallCoverUP EuclideanPartitionFamilyUP
  EuclideanSmoothPartition.
From OpenAI2026aer Require Import GluedCover GluedJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedPartition.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation N := (inner_norm hA).
Local Notation ob := (@metric_open_ball R X).
Local Notation E := (R_n R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation W := (fun j => @ContinuousMultilinear.space R j E R^o N abs GN ga).
Local Notation ew := (fun j => @ContinuousMultilinear.evaluation R j E R^o N abs GN ga).
Local Notation WN := (fun j => @ContinuousMultilinear.norm R j E R^o N abs GN ga).
Local Notation laws := (fun j => @ContinuousMultilinear.laws R j E R^o N abs GN ga).
Local Notation HD := (@has_norm_higher_differential R E R^o N W ew WN).
Local Notation scalar := (@aer_glued_jet R E R^o N abs GN ga).


(** Source for [aer_glued_partition]: blueprint ce:center.
    Near any point the same finite family may be used for
    every derivative. The cardinal bound is that of Federer
    (1969), 3.1.13. *)
Definition aer_glued_partition (k : nat) (r K : R) (I : X -> {fset X}) (v : X -> X -> R) :=
  forall x, [ /\ (#|` I x|)%:R <= (129:R)^+m,
    (forall s, s \in I x -> N (s-x) <= r/8),
    (forall s, s \in I x -> scalar setT (v s) k r K) &
    exists B : set X, [ /\ B x, (forall y, B y -> norm_domain_interior N B y),
      (forall y, B y -> \sum_(s <- I x) v s y = 1) &
      forall y, B y -> forall s, s \notin I x -> v s y = 0 ] ].

(** Source for [aer_glued_partition_constant]: blueprint ce:center,
    the simultaneous bound through the prescribed order. *)
Lemma aer_glued_partition_constant (V : nat -> R) k :
  exists K, 0 < K /\ forall i, (i <= k)%N -> `|V i|*320^+i <= K.
Proof.
elim: k=> [|k [K [kp bound]]].
- exists (Num.max 1 (`|V 0%N|*320^+0)); split; first by rewrite lt_max ltr01.
  by move=> i; rewrite leqn0=> /eqP ->; rewrite le_max lexx orbT.
exists (Num.max K (`|V k.+1|*320^+k.+1)); split; first by rewrite lt_max kp.
move=> i; rewrite leq_eqVlt=> /orP[/eqP ->|small].
- by rewrite le_max lexx orbT.
by rewrite le_max (bound _ small).
Qed.

(** Source for [aer_glued_partition_exists]: blueprint ce:center.
    Fix the order before choosing the common constant. The
    partition at each radius is defined on the whole plane. *)
Theorem aer_glued_partition_exists k :
  (0 < m)%N -> exists K, 0 < K /\ forall r, 0 < r <= 1 ->
    exists I v, aer_glued_partition k r K I v.
Proof.
move=> mp.
have [Dmu [G [V [bump [norms [bound choose]]]]]] := @federer_smooth_partition_exists R m W ew WN laws.
have [K [kp high]] := aer_glued_partition_constant V k.
exists K; split=> // r small.
have rp := (andP small).1.
pose Phi := @aer_glued_cover R m r.
pose h := federer_cover_radius Phi.
pose U := \bigcup_(A in Phi) A.
have cover : U = setT := @aer_glued_cover_union R m r rp.
have full x : U x by rewrite cover.
have op := @aer_glued_cover_open R m r.
have [S [sigma [v [bs [family [_ derivative]]]]]] := choose Phi op.
pose I0 x := fset_set (lipschitz_radius_overlap S h 10 10 x).
pose w (s : X) := if pselect (S s) is left _ then v s else fun _ => 0.
have active x s (hs : s \in I0 x) : lipschitz_radius_overlap S h 10 10 x s.
  move: hs; rewrite /I0 in_fset_set; last exact (partition_ball_overlap_finite bs (full x)).
  by move/set_mem.
have eval s (ss : S s) : w s = v s by rewrite /w; case: pselect.
exists I0,w=> x; split.
- exact (partition_ball_overlap_bound bs (full x)).
- move=> s hs; exact (@aer_glued_cover_overlap R m r mp small S x s (active _ _ hs)).
- move=> s hs; have ss := (active _ _ hs).1; rewrite (eval _ ss).
  split; first exact (partition_family_global_smooth family ss k).
  move=> i ik y _ z dz.
  have d0 : HD U (v s) i y z by rewrite cover.
  have bd := derivative s ss i y z (full y) d0.
  have lo : r/320 <= h y := (andP (@aer_glued_cover_radius R m r mp small y)).1.
  have den : 0 < (320:R) by rewrite ltr0n.
  have p0 := divr_gt0 rp den.
  have hy : 0 < h y := lt_le_trans p0 lo.
  apply: le_trans bd _.
  have nn : 0 <= ((h y)^+i)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  apply: (le_trans (ler_wpM2r nn (ler_norm _))).
  rewrite ler_pdivlMr ?exprn_gt0 // mulrAC.
  have ratio : r/h y <= 320.
    rewrite ler_pdivrMr // mulrC.
    by move: lo; rewrite ler_pdivrMr.
  rewrite -mulrA -exprVn -exprMn.
  exact (le_trans (ler_wpM2l (normr_ge0 _) (lerXn2r i
    (divr_ge0 (ltW rp) (ltW hy)) (ler0n R 320) ratio)) (high i ik)).
have [here [into [inside meet]]] := partition_overlap_neighborhood_laws S op (full x).
pose B := partition_overlap_neighborhood Phi x.
have off y (hy : B y) s (ss : S s) (out : s \notin I0 x) : v s y = 0.
  apply: contrapT=> nonzero.
  have support : real_function_support (v s) y by apply: subset_closure.
  have hit := partition_family_support_ball family ss support.
  have mem : s \in I0 x.
    rewrite /I0 in_fset_set; last exact (partition_ball_overlap_finite bs (full x)).
    apply/mem_set; exact (meet s y ss hy hit).
  by move: out; rewrite mem.
exists B; split=> //.
- move=> y hy.
  have member s (hs : s \in I0 x) := (active _ _ hs).1.
  have sum0 := norm_partition_sum_one (partition_family_partition family) (full y)
    member (off y hy).
  rewrite sum0; apply: eq_big_seq=> s hs; by rewrite (eval s (member _ hs)).
move=> y hy s out; rewrite /w; case: pselect=> // ss.
exact (off y hy s ss out).
Qed.
End GluedPartition.
