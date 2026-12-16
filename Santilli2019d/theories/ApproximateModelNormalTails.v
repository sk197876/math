(** Santilli (2019), Theorem 3.14, p. 1030. At order one,
    the error to the polynomial graph controls the normal height
    tails because the polynomial has zero derivative at the centre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerProductLaws HilbertFormCompactness
  RealNormUP GrassmannSubspaces ModuleQuotient SubspaceCarrier InnerProductRestriction
  InnerRestrictedNorm FiniteCoordinates MetricClosedBalls HausdorffMeasure EuclideanBallVolume
  MeasureBasic NormDifferentialUP PolynomialFunctions PositiveRadiusLimits PositiveRadiusLimitBounds
  ExtendedRealBounds.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors
  AllardOrthogonalComplement AllardProjectionGapDecomposition.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateModelNormalTails.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m) (m_n : (m <= n)%N).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation S := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation hQ := (orthogonal_projector_perp_is_orthogonal_projector m_n hS).
Local Notation U := (grassmann_val (orthogonal_projector_image hS)).
Local Notation W := (grassmann_val (orthogonal_projector_image hQ)).
Local Notation V := (subspace_space U).
Local Notation Z := (subspace_space W).
Local Notation NV := (inner_norm (restricted_inner_productP IP U)).
Local Notation NZ := (inner_norm (restricted_inner_productP IP W)).
Variables (P : PolynomialFunction V Z) (A : set X) (k : nat).
Local Notation B r := (@metric_closed_ball R X (0:X) r).
Local Notation graph := (@santilli_3_8_polynomial_graph R n m T m_n P).
Local Notation dist := (@santilli_3_8_graph_distance R n m T m_n P).
Local Notation ratio := (@santilli_3_8_bad_ratio R n m T m_n A P).

Theorem santilli_3_14_model_normal_height_tails :
  (0 < k)%N -> P 0 = 0 -> has_norm_differential NV NZ setT P 0 0 ->
  (forall e : R, 0 < e -> positive_radius_upper_limit (ratio (fun r => e*r^+k)) = 0%E) ->
  forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (H (A `&` (B r `&` [set z | (e*r < N (Q z))%R])) <= (eta*r^+m)%:E)%E.
Proof.
move=> k0 P0 dP convergence e eta e0 eta0.
pose a := Num.min e 1.
have a0 : 0 < a by rewrite /a lt_min e0 ltr01.
have ae : a <= e by rewrite /a ge_min lexx.
have a1 : a <= 1 by rewrite /a ge_min lexx orbT.
have eps0 : 0 < a/8 by rewrite divr_gt0 ?ltr0n.
have [s [s0 rem]] := norm_differential_remainder dP eps0.
have nonexpand u := @allard_projector_nonexpansion R n S (orthogonal_projector_idempotent hS)
  (orthogonal_projector_symmetric hS) u.
have P_decompose y (Hy : graph y) :
    exists u : V, NV u <= N y /\ N (Q y) = NZ (P u).
  have [u _ same] := Hy.
  have fixed v (Hv : U v) : S v = v.
    have [w <-] := (orthogonal_projector_imageE hS v).1 Hv.
    exact: orthogonal_projector_idempotent hS w.
  have same_S : S y = subspace_val u.
    have [w value] := (orthogonal_projector_imageE hQ (subspace_val (P u))).1 (subspace_valP (P u)).
    rewrite -same (linD (hom_linear S)) (fixed _ (subspace_valP u)) -value.
    by rewrite (orthogonal_projector_perp_annihilates hS) addr0.
  exists u; split.
  - by rewrite restricted_inner_normE -same_S; exact: (nonexpand y).1.
  have normal_part : Q y = subspace_val (P u).
    by rewrite orthogonal_projector_perpE same_S -same [subspace_val u + subspace_val (P u)]addrC addrK.
  by rewrite normal_part restricted_inner_normE.
have quarter0 : 0 < a/4 by rewrite divr_gt0 ?ltr0n.
pose omega := euclidean_unit_ball_volume R m.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have eta_omega0 : (0 < (eta/omega)%:E)%E by rewrite lte_fin divr_gt0.
have upper := convergence _ quarter0.
have vanish : (positive_radius_upper_limit (ratio (fun r => (a/4*r^+k)%R)) < (eta/omega)%:E)%E.
  by rewrite upper.
have [t [t0 values]] := (@positive_radius_upper_lt_iff R _ _).1 vanish.
pose d := Num.min t (Num.min 1 (s/2)).
have d0 : 0 < d by rewrite /d !lt_min t0 ltr01 divr_gt0 ?ltr0n.
exists d; split=> // r /andP[r0 rd].
have dt : d <= t by rewrite /d ge_min lexx.
have d_small : d <= Num.min 1 (s/2) by rewrite /d ge_min lexx orbT.
have small_one : Num.min 1 (s/2) <= 1 by rewrite ge_min lexx.
have small_s : Num.min 1 (s/2) <= s/2 by rewrite ge_min lexx orbT.
have rt : r < t := lt_le_trans rd dt.
have r1 : r <= 1 := ltW (lt_le_trans rd (le_trans d_small small_one)).
have rs : 2*r < s.
  have half : r < s/2 := lt_le_trans rd (le_trans d_small small_s).
  by move: half; rewrite ltr_pdivlMr ?ltr0n // mulrC.
have inside : A `&` (B r `&` [set z | e*r < N (Q z)]) `<=`
    A `&` B r `&` [set z | ((a/4*r^+k)%:E < dist z)%E].
  move=> x [Ax [ball_x large]].
  have size_x : N x <= r.
    change (is_true (mdist (0:X) x <= r)) in ball_x.
    by move: ball_x; rewrite inner_metric_distanceE sub0r inner_normN.
  split; first by split.
  have lower : ((a*r/2)%:E <= dist x)%E.
    apply: le_ereal_inf_tmp=> z [y graph_y <-]; rewrite lee_fin.
    case: (lerP r (N (x-y)))=> [far|near].
    - have ar := ler_wpM2r (ltW r0) a1.
      rewrite mul1r in ar.
      have ar0 := mulr_ge0 (ltW a0) (ltW r0).
      have fraction : a*r/2 <= a*r by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl.
      exact: le_trans fraction (le_trans ar far).
    have size_y : N y < 2*r.
      have triangle := inner_norm_triangle IP (y-x) x.
      rewrite subrK (real_seminorm_subtract (inner_norm_real_norm IP).1 y x) in triangle.
      have scale : r+r = 2*r by ring.
      rewrite -scale; exact: le_lt_trans triangle (ltr_leD near size_x).
    have [u [size_u normal_y]] := P_decompose _ graph_y.
    have u_near : NV u < s := le_lt_trans size_u (lt_trans size_y rs).
    have normal := rem u I u_near.
    rewrite add0r P0 hom_zeroE !subr0 in normal.
    have normal_small : N (Q y) <= a*r/4.
      rewrite normal_y; apply: le_trans normal _.
      have bound := ler_wpM2l (ltW eps0) (le_trans size_u (ltW size_y)).
      have scale : (a/8)*(2*r) = a*r/4 by field.
      by rewrite scale in bound.
    have compare := inner_norm_triangle IP (Q (x-y)) (Q y).
    rewrite -(linD (hom_linear Q)) subrK in compare.
    have bound := lerD (nonexpand (x-y)).2 normal_small.
    have smaller := ler_wpM2r (ltW r0) ae.
    have tilt := le_trans compare bound.
    change (is_true (e*r < N (Q x))) in large.
    have a_r := mulr_ge0 (ltW a0) (ltW r0).
    lra.
  apply: lt_le_trans _ lower; rewrite lte_fin.
  have power : r^+k <= r.
    by have order := @ler_wiXn2l R r (ltW r0) r1 k 1%N k0; rewrite expr1 in order.
  have bound := ler_wpM2l (ltW quarter0) power.
  have product := mulr_gt0 a0 r0.
  nra.
have mono_mass := measure_mono (@hausdorff_measure_is_measure R X m) inside.
have small_r : 0 < r < t by rewrite r0 rt.
have point : positive_radius_values (ratio (fun r => a/4*r^+k)) t (ratio (fun r => a/4*r^+k) r).
  by exists r; split.
have bound := ltW (le_lt_trans (extended_real_sup_upper point) values).
have den0 := mulr_gt0 omega0 (exprn_gt0 m r0).
rewrite /santilli_3_8_bad_ratio -/omega inver (gt_eqF den0) (lee_pdivrMr _ _ den0) -EFinM in bound.
have scale : (eta/omega)*(omega*r^+m) = eta*r^+m.
  by rewrite mulrA divfK ?gt_eqF.
by rewrite scale in bound; exact: le_trans mono_mass bound.
Qed.

End ApproximateModelNormalTails.
