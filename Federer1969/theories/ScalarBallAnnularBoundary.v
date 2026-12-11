(** Federer (1969), 5.2.8(1), p. 544. Subtract the inner ball
    Gauss–Green identity from the outer one. Each sphere has
    its own outward normal and has zero Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormMetric MetricClosedBalls EuclideanBallGaussGeometry
  EuclideanLebesgueDimensions EuclideanSphereNull
  HausdorffMeasure HausdorffIsometricBijection MeasureSubsetIntegral
  SummableRealFunctionUP NestedSubsetIntegralDifference
  SubsetIntegralNullReplacement RealSubsetIntegralAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_norm_hausdorff_measureE]: the boundary
    integrals in Federer 5.2.8(1), p. 544, use the same Hausdorff
    measure as the radial coarea formula 3.2.13, p. 250. The
    norm and inner-product metrics have equal distances, so the
    identity gives the exact measure equality by 2.10.11, p. 176. *)
Lemma euclidean_norm_hausdorff_measureE (R : realType) n k :
  @hausdorff_measure R (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) k =
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) k.
Proof.
pose hip := @euclidean_inner_productP R n.
pose T := real_norm_metric_space (inner_norm_real_norm hip).
pose I := inner_metric_space hip.
have hDist (x y : T) : @mdist R I x y = @mdist R T x y.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE.
apply: funext=> A.
have h := @hausdorff_bijective_isometry_invariance R T I
  (fun x : T => (x : I)) (fun x : I => (x : T))
  (fun _ => erefl) (fun _ => erefl) hDist k A.
by rewrite image_id in h; symmetry.
Qed.

Section ScalarBallAnnularBoundary.
Variable R : realType.
Variable j : nat.
Local Notation n := j.+2.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hNX).
Local Notation A := (fun r : R => [set w : X | NX w < r]).
Local Notation B := (fun r => @metric_closed_ball R T 0 r).
Local Notation S := (fun r : R => [set w : X | NX w = r]).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation Hnorm := (@hausdorff_measure R T j.+1).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) j.+1).
Variables (f : X -> R) (D : X -> Hom X R^o) (i : 'I_n).
Local Notation F := (real_total_integrand
  (fun w => D w (@coordinate_basis R n i))).
Local Notation flux := (real_total_integrand
  (fun w : X => (NX w)^-1 * w i * f w)).
Hypothesis hBall : forall r : R, 0 < r -> exists a : R,
  is_measure_subset_integral mu (A r) F a%:E /\
  is_measure_subset_integral Hnorm (S r)
    (real_total_integrand (fun w : X => r^-1 * w i * f w)) a%:E.

(** Source for [scalar_ball_annular_derivative_integral]: Federer
    5.2.8(1), p. 544. The integral of the scalar directional derivative
    on the difference of the closed balls equals the outer radial flux
    minus the inner radial flux. Both sphere integrals have finite
    values and retain the printed integrand |w|^{-1} w_i f(w). *)
Theorem scalar_ball_annular_derivative_integral e rho :
  0 < e -> e < rho -> exists a b : R,
  is_measure_subset_integral mu (B rho `\` B e) F (b - a)%:E /\
  is_measure_subset_integral H (S e) flux a%:E /\
  is_measure_subset_integral H (S rho) flux b%:E.
Proof.
move=> he hRho.
have hOuter : 0 < rho := lt_trans he hRho.
have [a [hInnerBall hInnerFlux]] := @hBall e he.
have [b [hOuterBall hOuterFlux]] := @hBall rho hOuter.
have hClosed (r c : R) (hr : 0 < r) :
    is_measure_subset_integral mu (A r) F c%:E ->
    is_measure_subset_integral mu (B r) F c%:E.
  move=> hOpenIntegral.
  apply: (@subset_integral_null_replacement R X mu F (A r) (B r)
    (S r) c%:E hm (@euclidean_sphere_null R j.+1 r hr) _ hOpenIntegral).
  move=> w hNot; split.
  - move=> hw.
    change (NX (0 - w) <= r).
    rewrite sub0r (real_seminorm_negate hNX.1); exact: ltW hw.
  - move=> hw; case: (pselect (A r w))=> // hMissing.
    exfalso; apply: hNot.
    have hShell : (B r `\` A r) w := conj hw hMissing.
    by move: hShell; rewrite (@euclidean_origin_ball_shell R j.+1 r).
have hNested : B e `<=` B rho by move=> w hw; exact: le_trans hw (ltW hRho).
have hFlux (r c : R) :
    is_measure_subset_integral Hnorm (S r)
      (real_total_integrand (fun w : X => r^-1 * w i * f w)) c%:E ->
    is_measure_subset_integral H (S r) flux c%:E.
  rewrite (@euclidean_norm_hausdorff_measureE R n j.+1)=> h.
  apply: (@real_subset_integral_agreement R X H (S r) _ _ c%:E _ h).
  move=> w hw; change (NX w = r) in hw; by rewrite hw.
exists a, b; split.
- exact: (@nested_subset_integral_finite_difference R X mu F (B e) (B rho)
    a b hm hNested
    (@hClosed e a he hInnerBall) (@hClosed rho b hOuter hOuterBall)).
- split; [exact: @hFlux e a hInnerFlux | exact: @hFlux rho b hOuterFlux].
Qed.
End ScalarBallAnnularBoundary.
