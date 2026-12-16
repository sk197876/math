(** Kolasiński, Lemma 10.13(2). Approximate set differentiability
    survives restriction to a neighbourhood of the point in a
    finite-measure chart piece. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  GrassmannSubspaces CoveringFamilyUP MetricClosedBalls AdmissibleDeformationRectifiableLocal.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonChartLocalization.
Variables (R : realType) (n m k : nat) (alpha d : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variables (A B : set X) (a : X).
Local Notation A0 := ((fun x : X => x-a) @` A).
Local Notation B0 := ((fun x : X => x-a) @` B).
Local Notation O x r := (@metric_open_ball R X x r).
Local Notation C x r := (@metric_closed_ball R X x r).

Theorem mk2_10_13_approximate_set_agrees_on_neighbourhood :
  0 < d -> (forall x, O a d x -> (A x <-> B x)) ->
  @santilli_3_8_at_dimension R n m k alpha A a ->
  @santilli_3_8_at_dimension R n m k alpha B a.
Proof.
move=> d0 agree [m0 [k0 [alpha_range [T [dim [P candidate]]]]]].
have at_centre z : O 0 d z -> (A0 z <-> B0 z).
  move=> hz; have step y : y-a = z -> O a d y.
    move=> same; move: hz; rewrite /metric_open_ball /mkset !inner_metric_distanceE sub0r inner_normN.
    by rewrite -same -(opprB y a) inner_normN.
  split.
  - move=> [y Ay same]; exists y=> //; exact: (agree y (step y same)).1 Ay.
  move=> [y By same]; exists y=> //; exact: (agree y (step y same)).2 By.
have [degree zero differential mass [bad higher]] := candidate.
pose S := (set_val T : Hom (R_n R n) (R_n R n)).
pose Q := orthogonal_projector_perp S.
have mass_B : @santilli_3_8_cylinder_mass R n m T B0.
  move=> e e0; have [rho [eta [rho0 [eta0 lower]]]] := mass e e0.
  pose factor := 1+2*e.
  have factor0 : 0 < factor.
    apply: lt_le_trans ltr01 _.
    by have h := lerD (lexx (1:R)) (mulr_ge0 (ler0n R 2) (ltW e0)); rewrite addr0 in h.
  pose rmax := Num.min rho (d/factor).
  have rmax0 : 0 < rmax by rewrite /rmax lt_min rho0 divr_gt0.
  exists rmax, eta; split; first exact rmax0.
  split; first exact eta0.
  move=> r z /andP[r0 small] plane near.
  have /andP[r_rho r_factor] : (r <= rho) && (r <= d/factor) by move: small; rewrite /rmax le_min.
  have range : 0 <= r <= rho by rewrite r0 r_rho.
  pose cylinder := (@santilli_3_8_cylinder R n m T z (e*r) (e*r)).
  have cylinder_in y : cylinder y -> O 0 d y.
    move=> [base normal].
    have y_size := inner_norm_triangle IP (S (y-z)) (Q (y-z)).
    rewrite -(orthogonal_projector_perp_decomposition S (y-z)) in y_size.
    have diff_size := le_lt_trans y_size (ltrD base normal).
    have z_size : N z <= r by move: near; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
    have sum := inner_norm_triangle IP (y-z) z.
    rewrite subrK in sum.
    have bounded := le_lt_trans sum (ltr_leD diff_size z_size).
    have grouped : e*r+e*r+r = factor*r by rewrite /factor; ring.
    rewrite grouped in bounded.
    change (is_true (mdist (0:X) y < d)); rewrite inner_metric_distanceE sub0r inner_normN.
    apply: lt_le_trans bounded _.
    by move: r_factor; rewrite (ler_pdivlMr _ _ factor0) mulrC.
  have same : cylinder `&` A0 = cylinder `&` B0.
    apply/seteqP; split=> y [Cy Ay]; split=> //.
    - exact: (at_centre y (cylinder_in y Cy)).1 Ay.
    exact: (at_centre y (cylinder_in y Cy)).2 Ay.
  by rewrite -same; exact: lower r z range plane near.
have local_bad threshold : @santilli_3_8_zero_bad_ratio R n m T dim A0 P threshold ->
    @santilli_3_8_zero_bad_ratio R n m T dim B0 P threshold.
  move=> [upper lower].
  have agrees r : 0 < r < d ->
      @santilli_3_8_bad_ratio R n m T dim A0 P threshold r = @santilli_3_8_bad_ratio R n m T dim B0 P threshold r.
    move=> /andP[_ rd].
    have same : A0 `&` C 0 r = B0 `&` C 0 r.
      apply/seteqP; split=> x [inside near]; split=> //.
      - exact: (at_centre x (le_lt_trans near rd)).1 inside.
      exact: (at_centre x (le_lt_trans near rd)).2 inside.
    by rewrite /santilli_3_8_bad_ratio same.
  have [upper_eq lower_eq] := positive_radius_limits_local_congr d0 agrees.
  by rewrite /santilli_3_8_zero_bad_ratio -upper_eq -lower_eq.
split; first exact m0.
split; first exact k0.
split; first exact alpha_range.
exists T, dim, P; split=> //.
split.
- move=> e e0; exact: local_bad (bad e e0).
move=> alpha0; have [lambda [lambda0 estimate]] := higher alpha0.
by exists lambda; split; [|exact: local_bad estimate].
Qed.

End ComparisonChartLocalization.
