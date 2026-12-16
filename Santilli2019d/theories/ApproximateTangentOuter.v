(** Santilli (2019), Lemma 3.6(3) implies (1), pp. 1023–1024.
    Vanishing normal-height tails in concentric balls force every
    approximate tangent direction to lie in the reference plane. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerProductLaws HilbertFormCompactness
  NormMetric RealNormUP GrassmannSubspaces ModuleQuotient SubspaceCarrier FiniteCoordinates MetricClosedBalls
  MeasureUP MeasureBasic MeasureRestriction MetricDensityZero PartialFunctionUP
  MeasureApproximateTangentUP MeasureApproximateTangentCriterion.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors
  AllardOrthogonalComplement AllardProjectionGapDecomposition.
From Santilli2019d Require Import DyadicDensityThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateTangentOuter.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (real_norm_metric_space hN).
Local Notation S := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation P := (grassmann_val (orthogonal_projector_image hS)).
Variables (mu : set X -> \bar R) (a : X).
Local Notation B r := (@metric_closed_ball R X a r).
Local Notation error x := (N (Q (x-a))).

Theorem santilli_3_6_approximate_tangent_in_plane :
  (0 < m)%N -> is_measure mu ->
  (forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (mu (B r `&` [set z | (e*r < error z)%R]) <= (eta*r^+m)%:E)%E) ->
  measure_approximate_tangent_cone hN mu m a `<=` P.
Proof.
move=> m0 measure_mu small v tangent.
change (P v).
case: (pselect (P v))=> [inside|outside]; first exact inside.
exfalso.
have height0 : 0 < N (Q v).
  rewrite inner_norm_gt0; apply/eqP=> zero.
  have fixed : S v = v.
    apply/eqP; rewrite eq_sym -subr_eq0 -orthogonal_projector_perpE.
    exact/eqP.
  have inside : P v := (orthogonal_projector_imageE hS v).2 (ex_intro _ v fixed).
  exact: outside inside.
pose e := N (Q v)/4.
have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have Nv0 := inner_norm_nonnegative IP v.
pose b := N (Q v)/(2*(1+N v+e)).
have den0 : 0 < 2*(1+N v+e) by lra.
have b0 : 0 < b by rewrite /b divr_gt0.
have b_bound : b*(N v+e) <= N (Q v)/2.
  have arrange : b*(N v+e) = N (Q v)*(N v+e)/(2*(1+N v+e)) by rewrite /b mulrAC.
  rewrite arrange ler_pdivrMr //.
  have expand : N (Q v)/2*(2*(1+N v+e)) = N (Q v)*(1+(N v+e)) by field.
  by rewrite expand; nra.
pose bad := [set x : X | b*mdist a x < error x] `\` [set a].
have small_power t c (t0 : 0 < t) (c0 : 0 < c) : exists r : R, 0 < r /\
    forall d, 0 < d < r -> (mu (B d `&` [set z | (t*d^+1 < error z)%R]) <= (c*d^+m)%:E)%E.
  have [r [r0 bounds]] := small t c t0 c0.
  exists r; split; first exact r0.
  move=> d near.
  have threshold : [set z : X | (t*d^+1 < error z)%R] = [set z : X | (t*d < error z)%R].
    by apply/seteqP; split=> z; rewrite /mkset expr1.
  by rewrite threshold; exact: bounds.
have bad_density := @santilli_3_6_dyadic_density_threshold R X m 1 mu a
  (fun x => error x) m0 measure_mu small_power b b0.
pose D := approximate_direction_cone N a v e.
have gap_nonexpanding w : N (Q w) <= N w :=
  (@allard_projector_nonexpansion R n S (orthogonal_projector_idempotent hS)
    (orthogonal_projector_symmetric hS) w).2.
have outside_cone : D `<=` bad.
  move=> x [t [t0 close]].
  have close' : N (v-t *: (x-a)) < e by rewrite -opprB inner_normN.
  have v_gap : N (Q v) < e+t*error x.
    have triangle := inner_norm_triangle IP (Q (v-t *: (x-a))) (Q (t *: (x-a))).
    rewrite -(linD (hom_linear Q)) subrK (linZ (hom_linear Q)) inner_normZ (gtr0_norm t0) in triangle.
    have smaller := le_lt_trans (gap_nonexpanding _) close'.
    have strict : N (Q (v-t *: (x-a)))+t*error x < e+t*error x by rewrite ltrD2r.
    exact: le_lt_trans triangle strict.
  have size : t*N (x-a) <= N v+e.
    have triangle := inner_norm_triangle IP (t *: (x-a)-v) v.
    rewrite subrK inner_normZ (gtr0_norm t0) in triangle.
    have total : N (t *: (x-a)-v)+N v < e+N v by rewrite ltrD2r.
    by apply: le_trans triangle _; rewrite [N v+e]addrC; exact: ltW total.
  split; last first.
    move=> same; change (x=a) in same.
    have value : error x = 0 by rewrite same subrr (lin0 (hom_linear Q)) inner_norm0.
    rewrite value mulr0 addr0 /e in v_gap; lra.
  rewrite /mkset real_norm_metric_distanceE (real_seminorm_subtract hN.1 a x) ltNge.
  apply/negP=> dominated.
  have scaled := ler_wpM2l (ltW b0) size.
  have b_t : t*(b*N (x-a)) <= N (Q v)/2 by rewrite mulrCA; exact: le_trans scaled b_bound.
  have small_h := le_trans (ler_wpM2l (ltW t0) dominated) b_t.
  rewrite /e in v_gap; lra.
have D_density := @metric_restricted_density_zero_local_mono R X m mu D bad a measure_mu
  (ex_intro _ 1 (conj ltr01 (fun x _ => outside_cone x))) bad_density.
have measure_D := measure_restrict_is_measure measure_mu D.
have upper_zero := (@metric_density_zero_iff_upper_zero R X m _ a measure_D).1 D_density.
have positive := (@measure_approximate_tangent_directional_criterion R E N hN mu m a v measure_mu).1 tangent e e0.
by rewrite upper_zero ltxx in positive.
Qed.

End ApproximateTangentOuter.
