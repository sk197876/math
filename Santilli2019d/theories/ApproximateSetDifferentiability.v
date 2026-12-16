(** Santilli (2019), Definition 3.8, pp. 1024–1025. Both
    density conditions use Hausdorff measure, and the graph is
    taken over the actual subspace of the orthogonal projector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  GrassmannSubspaces ModuleQuotient SubspaceCarrier InnerProductRestriction InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness Bilinear
  FiniteCoordinates EuclideanBallVolume MetricClosedBalls HausdorffMeasure PositiveRadiusLimits
  PositiveRadiusLowerApproximation MeasureBasic MeasureRestriction MetricDensities
  NormDifferentialUP PolynomialFunctions PolynomialRepresentations RealPower.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateSetDifferentiability.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation G := (projection_grassmann R n m).

Variable T : G.
Hypothesis m_n : (m <= n)%N.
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

Definition santilli_3_8_cylinder (z : X) (r s : R) : set X :=
  [set x : X | N (S (x-z)) < r /\ N (Q (x-z)) < s].

Definition santilli_3_8_polynomial_graph (P : PolynomialFunction V Z) : set X :=
  (fun x : V => subspace_val x+subspace_val (P x)) @` setT.

Definition santilli_3_8_graph_distance (P : PolynomialFunction V Z) (x : X) : \bar R :=
  ereal_inf [set (N (x-y))%:E | y in santilli_3_8_polynomial_graph P].

Definition santilli_3_8_cylinder_mass (A : set X) : Prop :=
  forall e : R, 0 < e -> exists rho eta : R, 0 < rho /\ 0 < eta /\
    forall r z, 0 <= r <= rho -> U z -> metric_closed_ball (0:X) r z ->
      ((eta*r^+m)%:E <= H (santilli_3_8_cylinder z (e*r) (e*r) `&` A))%E.

Definition santilli_3_8_bad_ratio (A : set X) (P : PolynomialFunction V Z)
    (threshold : R -> R) (r : R) : \bar R :=
  (H (A `&` metric_closed_ball (0%R:X) r `&`
      [set x : X | ((threshold r)%:E < santilli_3_8_graph_distance P x)%E]) /
    (euclidean_unit_ball_volume R m*r^+m)%:E)%E.

Definition santilli_3_8_zero_bad_ratio (A : set X) (P : PolynomialFunction V Z)
    (threshold : R -> R) : Prop :=
  positive_radius_upper_limit (santilli_3_8_bad_ratio A P threshold) = 0%E /\
  positive_radius_lower_limit (santilli_3_8_bad_ratio A P threshold) = 0%E.

Definition santilli_3_8_candidate (A : set X) (a : X) (k : nat) (alpha : R)
    (P : PolynomialFunction V Z) : Prop :=
  let A1 := (fun x : X => x-a) @` A in
  [ /\ (polynomial_degree P <= k)%N, P 0 = 0,
    has_norm_differential NV NZ setT P 0 0,
    santilli_3_8_cylinder_mass A1 &
    (forall e, 0 < e -> santilli_3_8_zero_bad_ratio A1 P (fun r => e*r^+k)) /\
      (0 < alpha -> exists lambda, 0 <= lambda /\
        santilli_3_8_zero_bad_ratio A1 P (fun r => lambda*real_power r (k%:R+alpha))) ].

(** Santilli (2019), Theorem 3.14, p. 1028, the positive density
    at the centre, before translating to the original point. *)
Lemma santilli_3_14_centred_lower_density (A : set X) :
  santilli_3_8_cylinder_mass A ->
  (0 < lower_metric_density m (measure_restrict H A) (0%R:X))%E.
Proof.
move=> mass.
have eps0 : 0 < (1/4:R) by rewrite divr_gt0 ?ltr0n.
have [rho [eta [rho0 [eta0 cylinder_mass]]]] := mass (1/4) eps0.
have plane_zero : U 0.
  apply/(orthogonal_projector_imageE hS 0); exists 0.
  exact: lin0 (hom_linear S).
pose omega := euclidean_unit_ball_volume R m.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R m).2.
have ratio0 : (0 < (eta/omega)%:E)%E by rewrite lte_fin divr_gt0.
apply: (lt_le_trans ratio0); apply: (@positive_radius_lower_eventual_bound R _ _ rho rho0).
move=> r /andP [r0 r_rho].
have centre : metric_closed_ball (0:X) r 0.
  by change (is_true (mdist (0:X) 0 <= r)); rewrite mdistxx ltW.
have range_r : 0 <= r <= rho by rewrite (ltW r0) (ltW r_rho).
have lower := cylinder_mass r (0:X) range_r plane_zero centre.
have contained : santilli_3_8_cylinder (0:X) (1/4*r) (1/4*r) `&` A
    `<=` A `&` metric_closed_ball (0:X) r.
  move=> x [[first last] Ax]; split; first exact Ax.
  change (is_true (N (S (x-0)) < 1/4*r)) in first.
  change (is_true (N (Q (x-0)) < 1/4*r)) in last.
  rewrite subr0 in first last.
  change (is_true (mdist (0:X) x <= r)); rewrite inner_metric_distanceE sub0r inner_normN.
  have size := inner_norm_triangle IP (S x) (Q x).
  have sum := ltrD first last.
  have inside : (1/4:R)*r+1/4*r <= r.
    have coefficient : (1/4+1/4:R) = 1/2 by field.
    have half_le_one : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
    by rewrite -mulrDl coefficient -[r in leRHS]mul1r (ler_pM2r r0).
  have sum_eq := orthogonal_projector_perp_decomposition S x.
  rewrite -sum_eq in size.
  exact: le_trans size (le_trans (ltW sum) inside).
have upper := measure_mono (@hausdorff_measure_is_measure R X m) contained.
have den0 : 0 < omega*r^+m := mulr_gt0 omega0 (exprn_gt0 m r0).
rewrite /metric_ball_density /measure_restrict -/omega.
rewrite inver ?(gt_eqF den0) //.
rewrite (lee_pdivlMr _ _ den0) -EFinM.
have cancel_omega : (eta/omega)*(omega*r^+m) = eta*r^+m.
  by rewrite mulrA divfK // gt_eqF.
by rewrite cancel_omega; exact: le_trans lower upper.
Qed.

End ApproximateSetDifferentiability.

Definition santilli_3_8_at_dimension (R : realType) (n m k : nat) (alpha : R)
    (A : set (R_n R n)) (a : R_n R n) : Prop :=
  (0 < m)%N /\ (0 < k)%N /\ 0 <= alpha <= 1 /\
  exists (T : projection_grassmann R n m) (m_n : (m <= n)%N) P,
    @santilli_3_8_candidate R n m T m_n A a k alpha P.
