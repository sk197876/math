(** Menne (2010), proof of Lemma 3.12(1), p. 388. In a layer at
    normal height h, the part outside the strict cone is a closed
    disk of radius sqrt(s_0^2/(1-s_0^2)) h. Its measure bounds
    the loss from the ball section. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MeasureBasic HausdorffMeasure EuclideanBallVolume RealPower MetricClosedBalls CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectionGapDecomposition.
From Menne2010 Require Import MultilayerStatements MultilayerParallelDisks.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerConeHoles.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation L y := [set z : X | P (z-y) = z-y].
Local Notation B y r := (@metric_open_ball R X y r).
Local Notation K y r := (@metric_closed_ball R X y r).

Theorem menne_3_12_cone_hole_disk (x y : X) (s : R) :
  0 <= s < 1 ->
  let d := N (Q (y-x)) in
  let c := (x+Q (y-x) : X) in
  let radius := Num.sqrt (s^+2/(1-s^+2))*d in
  L y `&` [set z : X | N (P (z-x)) <= s*N (z-x)] = L y `&` K c radius.
Proof.
move=> /andP[s0 s1] d c radius.
have s2_lt : s^+2 < 1 by rewrite -(@expr1n R 2) (ltr_sqr s0 ler01).
have complement0 : 0 < 1-s^+2 by rewrite subr_gt0.
have sq_radius_base0 : 0 <= s^+2/(1-s^+2) := divr_ge0 (sqr_ge0 _) (ltW complement0).
have d0 := inner_norm_nonnegative IP (Q (y-x)).
have radius0 : 0 <= radius by rewrite /radius mulr_ge0 ?sqrtr_ge0.
have radius_squared : radius^+2 = (s^+2/(1-s^+2))*d^+2.
  by rewrite /radius exprMn sqr_sqrtr.
have laws := projection_grassmannP T.
have comparison z : L y z ->
    (N (P (z-x)) <= s*N (z-x)) = (N (P (z-x)) <= radius).
  move=> on_plane.
  have on_plane' := (@menne_3_12_parallel_plane_normal_coordinate R n k T y z).1 on_plane.
  have normal_same : Q (z-x) = Q (y-x).
    by rewrite -(hom_as_linearE Q) !linearB !hom_as_linearE on_plane'.
  have squares := @allard_projector_pythagoras R n P (orthogonal_projector_idempotent laws)
    (orthogonal_projector_symmetric laws) (z-x).
  change (N (P (z-x))^+2 + N (Q (z-x))^+2 = N (z-x)^+2) in squares.
  rewrite normal_same -/d in squares.
  have pv0 := inner_norm_nonnegative IP (P (z-x)).
  have zv0 := inner_norm_nonnegative IP (z-x).
  have equiv : (N (P (z-x))^+2 <= s^+2*(N (P (z-x))^+2+d^+2)) =
      (N (P (z-x))^+2 <= (s^+2/(1-s^+2))*d^+2).
    have rearrange : (s^+2/(1-s^+2))*d^+2 = (s^+2*d^+2)/(1-s^+2) by ring.
    have expand : s^+2*(N (P (z-x))^+2+d^+2) = s^+2*d^+2 + N (P (z-x))^+2*s^+2 by ring.
    by rewrite rearrange (@ler_pdivlMr R (1-s^+2) _ _ complement0) mulrBr mulr1 lerBlDr expand.
  by rewrite -(ler_sqr pv0 (mulr_ge0 s0 zv0)) -(ler_sqr pv0 radius0)
    exprMn -squares radius_squared equiv.
have centre z : L y z -> mdist c z = N (P (z-x)).
  move/(@menne_3_12_parallel_plane_normal_coordinate R n k T y z)=> on_plane.
  have normal_same : Q (z-x) = Q (y-x).
    by rewrite -(hom_as_linearE Q) !linearB !hom_as_linearE on_plane.
  have decomposition := @orthogonal_projector_perp_decomposition R E P (z-x).
  have displacement : (z-c : E) = P (z-x).
    rewrite /c opprD addrA -normal_same.
    by rewrite {1}decomposition addrK.
  by rewrite metric_sym inner_metric_distanceE displacement.
apply/seteqP; split=> z [on_plane inside]; split=> //.
- by rewrite /metric_closed_ball /mkset (centre z on_plane) -(comparison z on_plane).
- by move: inside; rewrite /metric_closed_ball /mkset (centre z on_plane) -(comparison z on_plane).
Qed.

End MultilayerConeHoles.
