(** Menne (2010), proof of Lemma 3.15(5), pp. 395–396.
    At a point of H over the closure of Y, use (4) at nearby base
    points to find points of positive density in A approaching it. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities Hom MetricClosedBalls MetricDensities
  PartialFunctionUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Approximation315ClosureGeometry.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm IP).
Local Notation GA := (projection_grassmann R (n+m) n).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Local Notation Tm := (set_val T : Hom E E).
Variables (mu : set X -> \bar R) (A H : set X) (Y : set Y0) (L d : R).
Local Notation F := (fun x : X => (pi x : Y0)).
Local Notation positive := [set x : X | A x /\ (0 < upper_metric_density n mu x)%E].

(** Source for [menne_3_15_H_closure_approach]: Menne (2010),
    proof of Lemma 3.15(5), p. 395. The points given by (4) at
    nearby base points lie within (1 + L) times the base distance. *)
Lemma menne_3_15_H_closure_approach :
  0 <= L -> 0 < d ->
  (forall x, H x -> forall y, Y y -> metric_closed_ball (F x) d y ->
    exists2 z, A z /\ pi z = y &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n mu) z (k%:R)%:E) /\
        N ((z-x) - Tm (z-x)) <= L * N (Tm (z-x))) ->
  H `&` (F @^-1` closure Y) `<=` closure positive.
Proof.
move=> L0 d0 near_sheet x [Hx cl_x].
move=> W Wx.
have [e e0 eW] := (metricType_numDomainType.nbhs_mdistP x W).1 Wx.
pose b := Num.min d (e / (1 + L)).
have factor_pos : 0 < 1+L by lra.
have b0 : 0 < b by rewrite /b lt_min d0 divr_gt0.
have nb : nbhs (F x) (ball (F x) b) := nbhsx_ballx (F x) b b0.
have [y [Yy close]] := cl_x _ nb.
move: close; rewrite ballEmdist /= /b lt_min=> /andP [yd ye].
have near : metric_closed_ball (F x) d y := ltW yd.
have [z [Az pz] [[k [k0 density_z]] cone]] := near_sheet x Hx y Yy near.
exists z; split.
- split; first exact: Az.
  have [density_upper _] := (@metric_density_graph R X n mu z (k%:R)%:E).1 density_z.
  by rewrite density_upper lte_fin ltr0n.
- apply: (eW z).
  change (is_true (mdist x z < e)).
  have [p_norm _ _] := menne_projection_norms projections (z-x).
  have view : N (Tm (z-x)) = mdist (F x) y.
    by rewrite p_norm [pi (z-x)]linearB /= pz metric_sym inner_metric_distanceE.
  have tri : N (((z-x)-Tm (z-x)) + Tm (z-x)) <=
      N ((z-x)-Tm (z-x)) + N (Tm (z-x)) by exact: inner_norm_triangle.
  rewrite subrK in tri.
  have bound : mdist x z <= (1+L) * mdist (F x) y.
    rewrite (metric_sym x z) (inner_metric_distanceE z x).
    apply: le_trans tri _.
    rewrite mulrDl mul1r -view.
    by rewrite [in leRHS]addrC; exact: lerD cone (lexx _).
  have lt_bound : (1+L) * mdist (F x) y < e.
    by rewrite mulrC -ltr_pdivlMr.
  exact (le_lt_trans bound lt_bound).
Qed.

End Approximation315ClosureGeometry.
