(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    Keep the small balls around the chosen evaluation points
    inside the lens as its direction varies. Continuity of the
    evaluation rows keeps the same doubled inverse bound for
    every selection of points in those balls. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  CoveringFamilyUP MetricClosedBalls LinearBasis.
From Isakov1987 Require Import StablePointEvaluations.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RobustLensSamples.
Variables (R : realType) (n d : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation C := (R_n R d).
Local Notation IP := (@euclidean_inner_productP R d).
Local Notation Y := (inner_metric_space IP).
Local Notation dot := (@euclidean_inner_product R d).
Local Notation N := (inner_norm IP).
Local Notation ball := (@metric_open_ball R X).
Local Notation lens e := (ball 0 1 `&` ball e 1).
Variable row : X -> Y.

Theorem isakov_lemma_1_robust_lens_samples (e : X) (p : 'I_d -> X) :
  continuous row -> (forall j, lens e (p j)) -> is_basis (fun j => row (p j)) ->
  exists rho M : R, 0 < rho /\ 0 < M /\
    (forall i j, ball e rho i -> ball (p j) rho `<=` lens i) /\
    forall ys : 'I_d -> X, (forall j, ball (p j) rho (ys j)) ->
      forall c B, 0 <= B -> (forall j, `|dot c (row (ys j))| <= B) -> N c <= M*B.
Proof.
move=> continuous_row at_points basis_rows.
have [b [b0 estimate]] := @isakov_lemma_1_original_coefficient_bound R d (fun j => row (p j)) basis_rows.
pose delta := (2*b)^-1.
have denom : 0 < 2*b by rewrite mulr_gt0 ?ltr0n.
have delta0 : 0 < delta by rewrite /delta invr_gt0.
have small : 2*b*delta <= 1 by rewrite /delta mulfV ?gt_eqF.
have room j : exists r : R, 0 < r /\
    (forall x, ball (p j) r x -> N (row (p j)-row x) <= delta) /\
    mdist (0:X) (p j)+r < 1 /\ mdist e (p j)+2*r < 1.
  pose V := @metric_open_ball R Y (row (p j)) delta.
  have near_row : nbhs (row (p j)) V.
    apply: open_nbhs_nbhs; split; first exact: metric_open_ball_open.
    by change (is_true (mdist (row (p j)) (row (p j)) < delta)); rewrite mdistxx.
  have near_p := continuous_row (p j) V near_row.
  have [t t0 inside] := (metricType_numDomainType.nbhs_mdistP (p j) _).1 near_p.
  have [origin center] := at_points j.
  change (is_true (mdist (0:X) (p j) < 1)) in origin.
  change (is_true (mdist e (p j) < 1)) in center.
  pose r := Num.min t (Num.min (1-mdist (0:X) (p j)) (1-mdist e (p j)) / 3).
  have r0 : 0 < r.
    by rewrite /r lt_min t0 divr_gt0 ?ltr0n // lt_min !subr_gt0 origin center.
  have rt : r <= t by rewrite /r ge_min lexx.
  have inv3_nonnegative : 0 <= (3:R)^-1 by rewrite invr_ge0 ler0n.
  have r_orig : r <= (1-mdist (0:X) (p j))/3.
    have hmin : Num.min (1-mdist (0:X) (p j)) (1-mdist e (p j)) <= 1-mdist (0:X) (p j).
      by rewrite ge_min lexx.
    apply: le_trans _ (@ler_wpM2r R (3:R)^-1 inv3_nonnegative _ _ hmin).
    by rewrite /r ge_min lexx orbT.
  have r_center : r <= (1-mdist e (p j))/3.
    have hmin : Num.min (1-mdist (0:X) (p j)) (1-mdist e (p j)) <= 1-mdist e (p j).
      by rewrite ge_min lexx orbT.
    apply: le_trans _ (@ler_wpM2r R (3:R)^-1 inv3_nonnegative _ _ hmin).
    by rewrite /r ge_min lexx orbT.
  exists r; split=> //; split; last by split; lra.
  move=> x close; apply: ltW.
  exact: (inside x (lt_le_trans close rt)).
have [r data] := choice room.
pose rho := \big[Order.min/1]_j r j.
have rho0 : 0 < rho.
  rewrite /rho; apply: (big_ind (fun a : R => 0 < a)).
  - exact: ltr01.
  - by move=> a c a0 c0; rewrite lt_min a0 c0.
  - by move=> j _; exact: (data j).1.
have rho_r j : rho <= r j := bigmin_le 1 j r.
exists rho, (2*b); split; first exact: rho0.
split; first by rewrite mulr_gt0 ?ltr0n.
split.
- move=> i j e_i x px.
  have px_r := lt_le_trans px (rho_r j).
  have ei_r := lt_le_trans e_i (rho_r j).
  have origin := metric_triangle (0:X) (p j) x.
  have center := metric_triangle i e (p j).
  have ix := metric_triangle i (p j) x.
  have ei_eq := metric_sym i e.
  have [_ [_ [r_origin r_center]]] := data j.
  split.
  + change (is_true (mdist (0:X) x < 1)); lra.
  + change (is_true (mdist i x < 1)); lra.
- move=> ys in_ball.
  apply: (@isakov_lemma_1_stable_coefficient_bound R d (fun j => row (p j)) (fun j => row (ys j)) b delta
    b0 (ltW delta0) small estimate)=> j.
  exact: ((data j).2.1 (ys j) (lt_le_trans (in_ball j) (rho_r j))).
Qed.

End RobustLensSamples.
