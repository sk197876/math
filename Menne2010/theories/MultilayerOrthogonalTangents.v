(** Menne (2010), proof of Lemma 3.11, p. 384. Orthogonal
    alignment preserves ball densities and maps approximate tangent
    cones by the same linear map. The tangent at an image point is
    thus the image plane of Allard 3.2(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom OrthogonalMaps EuclideanRectangularAdjoint HilbertFormCompactness NormMetric MeasureApproximateTangentUP TangentConeUP
  MetricDensities MetricClosedBalls MeasureUP MeasurePushforward MeasureRestriction PartialFunctionUP
  HomeomorphismUP.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardImageVarifoldMaps AllardLocalVarifoldSimilarity.
From Menne2010 Require Import MultilayerOrthogonalPlanes MultilayerOrthogonalVarifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrthogonalTangentInclusion.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation Y := (real_norm_metric_space hN).
Variable u : {linear E -> E}.
Local Notation F := (fun x : Y => (u x : Y)).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.

Lemma menne_3_11_orthogonal_ball_density (mu : set Y -> \bar R) (x : Y) p :
  metric_ball_density k (measure_pushforward F mu) (F x) p = metric_ball_density k mu x p.
Proof.
rewrite /metric_ball_density /measure_pushforward.
have ball : F @^-1` metric_closed_ball (F x) p = metric_closed_ball x p.
  apply/seteqP; split=> y;
    by rewrite /metric_closed_ball /preimage /mkset /= !real_norm_metric_distanceE -linearB
      (orthogonal_map_norm IP IP orthogonal_u).
by rewrite ball.
Qed.

Lemma menne_3_11_orthogonal_tangent_cone_inclusion (mu : set E -> \bar R) (x : E) :
  F @` measure_approximate_tangent_cone hN mu k x `<=`
    measure_approximate_tangent_cone hN (measure_pushforward F mu) k (u x).
Proof.
move=> _ [v tangent <-] S zero.
pose S' := F @^-1` S.
pose cut := measure_restrict mu (~` S').
have restricted : measure_restrict (measure_pushforward F mu) (~` S) = measure_pushforward F cut.
  apply: funext=> B.
  by rewrite /measure_restrict /measure_pushforward preimage_setI preimage_setC.
have scaled_density : @metric_ball_density R Y k (measure_pushforward F cut) (F x) =
    @metric_ball_density R Y k cut x.
  by apply: funext=> p; exact: menne_3_11_orthogonal_ball_density.
have zero' : partial_function_graph (@metric_density R Y k cut) x 0%E.
  by move: zero; rewrite restricted !metric_density_graph /upper_metric_density /lower_metric_density scaled_density.
move=> e e0.
have [y [t [Sy [t0 [near_y near_v]]]]] := tangent S' zero' e e0.
exists (u y), t; split; first exact: Sy.
split; first exact: t0.
have base : u y-u x = u (y-x) by rewrite linearB.
have direction : t*:(u y-u x)-u v = u (t*:(y-x)-v).
  rewrite [RHS]linearB; congr (_ - _).
  by rewrite linearZ -base.
by rewrite direction base !(orthogonal_map_norm IP IP orthogonal_u).
Qed.

End OrthogonalTangentInclusion.

Section OrthogonalTangentPlane.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation G := (projection_grassmann R n k).
Local Notation P S := (set_val S : Hom E E).
Variable u : {linear E -> E}.
Local Notation L := (hom_of_linear u).
Local Notation v := (hom_as_linear (euclidean_rectangular_adjoint L)).
Local Notation F := (fun x : X => (u x : X)).
Local Notation F' := (fun x : X => (v x : X)).
Local Notation image_plane := (@projection_grassmann_image R n k L).
Local Notation cone mu x := (measure_approximate_tangent_cone hN mu k x).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.

Lemma menne_3_11_orthogonal_tangent_cone (mu : set X -> \bar R) (x : X) :
  F @` cone mu x = cone (measure_pushforward F mu) (F x).
Proof.
have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have left_inverse : cancel u v := homeomorphism_left_inverse homeomorphism.
have right_inverse : cancel v u := homeomorphism_right_inverse homeomorphism.
have orthogonal_v := orthogonal_inverse orthogonal_u right_inverse.
have pull : measure_pushforward F' (measure_pushforward F mu) = mu.
  apply: funext=> A; rewrite /measure_pushforward; congr mu.
  by apply/seteqP; split=> y; rewrite /preimage /= left_inverse.
apply/seteqP; split; first exact: (@menne_3_11_orthogonal_tangent_cone_inclusion R n k u orthogonal_u mu x).
move=> y tangent_y; exists (v y); last exact: right_inverse.
have included := @menne_3_11_orthogonal_tangent_cone_inclusion R n k v orthogonal_v
  (measure_pushforward F mu) (u x).
have in_image : (F' @` cone (measure_pushforward F mu) (F x)) (v y) by exists y.
by move: (included _ in_image); rewrite pull left_inverse.
Qed.

Theorem menne_3_11_orthogonal_tangent_plane (mu : set X -> \bar R) (x : X) (S : G) :
  partial_function_graph (@approximate_tangent_plane R n k (measure_pushforward F mu)) (F x) (image_plane S) <->
  partial_function_graph (@approximate_tangent_plane R n k mu) x S.
Proof.
have conjugation y := @menne_3_11_orthogonal_image_plane R n k u orthogonal_u S y.
have [continuous_u continuous_v inverse_l inverse_r] := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have range : [set y : X | exists z, P (image_plane S) z = y] =
    F @` [set y : X | exists z, P S z = y].
  apply/seteqP; split=> y.
  - move=> [z <-]; exists (P S (v z)); first by exists (v z).
    by rewrite -conjugation inverse_r.
  - move=> [w [z equal] <-]; exists (u z).
    by rewrite conjugation equal.
rewrite !approximate_tangent_planeE -menne_3_11_orthogonal_tangent_cone range; split; last by move=> ->.
move=> same.
have cancel_image : cancel (fun A : set X => F @` A) (fun A : set X => F' @` A).
  move=> A; apply/seteqP; split=> y.
  - move=> [_ [z Az <-] <-].
    have same_z : v (u z) = z := inverse_l z.
    change (A (v (u z))); by rewrite same_z.
  - move=> Ay; exists (u y); first by exists y.
    exact: inverse_l.
exact: (can_inj cancel_image same).
Qed.

End OrthogonalTangentPlane.
