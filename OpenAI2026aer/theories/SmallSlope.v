(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    The parameter ball for the area equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  InnerNormTopologyAdapters NormDifferentialUP NormRegularity NormRegularityOperations
  CurrentMapDifferential HolderConstant.
From Federer Require Import EllipticHessian RegularityHolderCalculus HolderConstantCalculus
  NormDifferentialLocal NormClassOneUP NormClassZeroTopology NormDifferentialArithmetic
  NormOpenDomainLaws NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallSlope.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m l).
Variables (A : set (X m)) (f : E m -> E l).

(** Source for [aer_current_restriction]: blueprint ce:constancy,
    restriction of the graph to a smaller open parameter set. *)
Lemma aer_current_restriction (B : set (X m)) :
  norm_class (GN m) (GN l) A f 1%N -> open B -> B `<=` A ->
  forall x, B x -> D B f x = D A f x.
Proof.
move=> cf ob ba x bx.
have ix := (norm_domain_interior_neighbourhood (GN m) B x).2
  ((inner_norm_openP (IP m) B).1 ob x bx).
have [F df] := (norm_class_firstP (GN m) (GN l) A f).1 cf.
have d := norm_class_one_differential df (ba x bx).
rewrite (current_map_differential_unique d).
exact: (current_map_differential_unique (norm_differential_restrict ba ix d)).
Qed.

(** Source for [aer_small_slope]: blueprint ce:constancy.
    The Hilbert norm of the graph differential is small on the
    same ball on which the Hölder constant is finite. *)
Lemma aer_small_slope (b : X m) (eta : R) :
  norm_class (GN m) (GN l) A f 2%N -> A b -> D A f b = 0 -> 0 < eta ->
  exists B : set (X m), [/\ open B, B b, B `<=` A,
    (@holder_constant R (X m) TH B (D B f : X m -> TH) (1/2) < +oo)%E &
    forall x, B x -> NH (D B f x) <= eta ].
Proof.
move=> cf ab zero he.
have cd := elliptic_hilbert_differential_class cf.
have [r [hr cont]] := (norm_class_continuous cd ab).2 _ he.
have half : 0 < (1/2 : R) <= 1.
  by apply/andP; split; [rewrite divr_gt0 ?ltr0n|rewrite ler_pdivrMr ?ltr0n ?mul1r ?ler1n].
have [s [c [hs [hc [inside holder]]]]] :=
  regularity_holder_near_class_one (andP half).1 (andP half).2 cd ab.
pose B := @metric_open_ball R (X m) b (Num.min r s).
have ob : open B := metric_open_ball_open b _.
have close x : B x -> N m (x-b) < r /\ N m (x-b) < s.
  rewrite /B /metric_open_ball /= metric_sym inner_metric_distanceE.
  by rewrite lt_min; move=> /andP.
have ba : B `<=` A by move=> x bx; exact: inside (close x bx).2.
have same := aer_current_restriction (norm_class_lower (leqnSn 1) cf) ob ba.
exists B; split=> //.
- by rewrite /B /metric_open_ball /= mdistxx lt_min hr hs.
- apply: le_lt_trans _ (ltry c); apply: holder_constant_least_finite.
  split=> // x y bx by'.
  rewrite (same x bx) (same y by') !inner_metric_distanceE.
  exact: (holder x y (close x bx).2 (close y by').2).
move=> x bx; rewrite (same x bx).
have d := cont (x-b); rewrite addrC subrK zero subr0 in d.
exact: ltW (d (ba x bx) (close x bx).1).
Qed.
End SmallSlope.
