(** Allard (1972), 2.7(1), printed p. 426; blueprint label al:2.7(1). The
    corrected statement supplies an upper bound on the radii, omitted from
    the printed assertion. As in the blueprint, we choose rho greater than
    all radii before applying Federer 2.8.14. The strict positive-radius
    convention is that of Allard 2.1 and Federer 2.8.9: every member of F has
    a representation by a closed ball with 0 < r < rho, and every point of A
    is the centre of such a member. The radius cap is therefore part of both
    the family and the centred-witness hypotheses. The theorem is specialised
    to Euclidean R^n, not to an arbitrary metric space. Its positive integer
    is 2*zeta+1, where zeta comes from the first example of Federer 2.8.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerMetric DirectionalLimitationUP DirectionalLimitationLaws
  EuclideanDirectionalLimitation MetricClosedBalls CenteredBallCoverUP
  CenteredBallCover SmallRadiusNeighborhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Besicovitch.
Variable R : realType.
Variable n : nat.
Local Notation En := [the metricType R of inner_metric_space (@euclidean_inner_productP R n)].

(** Source for [allard_2_7_1]: Allard 2.7(1), p. 426, corrected by blueprint
    al:2.7(1) and rem:2.7(1): there is a positive integer B(n) such that every
    suitably bounded family F of closed balls in R^n admitting a centred
    member at each point of A has B(n) disjointed subfamilies covering A.
    [is_small_closed_ball_family rho F] records both the closed-ball condition
    and the added strict cap rho; [has_small_centered_balls rho F A] retains
    the same cap for the centred representatives adapted to A. The conclusion
    [is_finite_disjoint_ball_cover F A G] asserts that every colour class is a
    subfamily of F, is disjointed, and that their balls cover A. The proof
    fixes eta = 1/4 and obtains zeta from Federer's first example in 2.8.9,
    p. 146, formalised by [euclidean_directional_limitation], then applies
    Federer 2.8.14, p. 150. The finite radius bound is exact, including for
    empty A and F. Direct formalisation. *)
Theorem allard_2_7_1 :
  exists N : nat, (0 < N)%N /\
  forall (A : set En) (F : set (set En)) (rho : R),
    0 < rho -> is_small_closed_ball_family rho F ->
    has_small_centered_balls rho F A ->
    exists G : 'I_N -> set (set En), is_finite_disjoint_ball_cover F A G.
Proof.
pose eta : R := 1/4.
have heta : 0 < eta <= 1/3 by rewrite /eta; lra.
have [zeta hlim] := @euclidean_directional_limitation R n eta heta.
exists (2*zeta+1)%N.
split; first by rewrite addn1.
move=> A F rho hr hF hcent.
have hsub : A `<=` [set: En] by move=> x _; exact: I.
have hlimA := directional_limit_subset hsub hlim.
have hsmall : (rho%:E < (1/2 : R)%:E * +oo)%E.
  by rewrite extended_half_radius_boundE; exact: ltry.
exact: (@federer_2_8_14 R En A +oo%E eta rho zeta F hlimA hr hsmall hF hcent).
Qed.
End Besicovitch.
