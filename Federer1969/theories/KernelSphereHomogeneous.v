(** Federer (1969), 5.2.8(1), p. 544: for a positively homogeneous
    kernel of degree lambda, the sphere terms of the annular formula
    transform under the dilation mu_r with the factor r^(m-1+lambda).
    The statement is scalar: it is applied to a linear functional
    of the bilinear pairing. The Hausdorff degree k replaces m-1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations TensorUP Bilinear EuclideanInnerProduct
  InnerNorm InnerMetric RealPower RealPowerSuccessor RealPowerNaturalHausdorff
  EssentialHomogeneityUP HausdorffMeasure MeasureUP MeasureSubsetIntegral
  SummableRealFunctionUP RealSubsetIntegralAgreement KernelSphereDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSphereHomogeneous.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) k).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) k).
Local Notation S := (fun r : R => [set w : X | N w = r]).
Variables U V W : lmodType R.
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Variables (f : X -> U) (K : X -> V).

(** Source for [kernel_sphere_homogeneous_value]: Federer
    5.2.8(1), p. 544. On the unit sphere the integrand of the sphere
    of radius r, composed with mu_r, equals r^lambda times the
    printed unit-sphere integrand, because |r u| = r, (r u)_i = r u_i
    and K(r u) = r^lambda K(u). *)
Lemma kernel_sphere_homogeneous_value (lambda : R) (x : X) (y : U) (i : 'I_m)
    (a : {linear W -> R^o}) (r : R) (u : X) :
  0 < r -> kernel_positively_homogeneous lambda K -> N u = 1 ->
  (N (r *: u))^-1 * (r *: u) i * a (B (f (x - r *: u) - y) (K (r *: u))) =
    real_power r lambda * (u i * a (B (f (x - r *: u) - y) (K u))).
Proof.
move=> hr hHom hu.
have hu0 : u != 0.
  apply/eqP=> h0; move: hu; rewrite h0 inner_norm0=> h01.
  by move: (@ltr01 R); rewrite h01 ltxx.
rewrite inner_normZ (gtr0_norm hr) hu mulr1 ffunE (hHom u r hu0 hr) (bilZr hB).
rewrite linearZ /=.
have hrN : r != 0 := lt0r_neq0 hr.
change (r^-1 * (r * u i) * (real_power r lambda *
  a (B (f (x - r *: u) - y) (K u))) =
  real_power r lambda * (u i * a (B (f (x - r *: u) - y) (K u)))).
by rewrite (mulKf hrN) mulrCA.
Qed.

(** Source for [kernel_sphere_homogeneous_transfer]: Federer
    5.2.8(1), p. 544, "transform the H^(m-1) integrals by the maps
    mu_rho and mu_eps". For every linear functional a, the integral
    over the sphere of radius r of the scalar integrand produced by
    the annular Gauss-Green identity equals r^(k+lambda) times the
    unit-sphere integral of the printed integrand. *)
Theorem kernel_sphere_homogeneous_transfer (lambda : R) (x : X) (y : U)
    (i : 'I_m) (a : {linear W -> R^o}) (r b : R) :
  0 < r -> kernel_positively_homogeneous lambda K ->
  (is_measure_subset_integral H (S 1)
     (real_total_integrand (fun u : X => u i * a (B (f (x - r *: u) - y) (K u)))) b%:E <->
   is_measure_subset_integral H (S r)
     (real_total_integrand (fun w : X => (N w)^-1 * w i * a (B (f (x - w) - y) (K w))))
     (real_power r (k%:R + lambda) * b)%:E).
Proof.
move=> hr hHom.
pose G (u : X) := u i * a (B (f (x - r *: u) - y) (K u)).
pose F (w : X) := (N w)^-1 * w i * a (B (f (x - w) - y) (K w)).
pose p := real_power r lambda.
have hp : 0 < p := real_power_strictly_positive lambda hr.
have hpN : p != 0 := lt0r_neq0 hp.
have hOn u : S 1 u -> p * G u = F (r *: u).
  move=> hu; rewrite /F /G /p.
  by rewrite (@kernel_sphere_homogeneous_value lambda x y i a r u hr hHom hu).
have hPower : real_power r (k%:R + lambda) = r ^+ k * p.
  rewrite /p (real_power_add_exponents_positive _ _ hr).
  by rewrite (real_power_natural_exponent k (ltW hr)).
rewrite hPower -mulrA.
split=> hI.
- apply: (@kernel_sphere_dilation_integral R m k F r (p * b) hr).
  have hScaled := @kernel_sphere_subset_scale R _ H hH (S 1) G b p hI.
  exact: (@real_subset_integral_agreement R _ H (S 1)
    (fun u => p * G u) (fun u => F (r *: u)) _ hOn hScaled).
- have hUnit := @kernel_sphere_contraction_integral R m k F r _ hr hI.
  have hrk : r ^+ k != 0 := lt0r_neq0 (exprn_gt0 k hr).
  rewrite mulKf // in hUnit.
  have hBack : forall u, S 1 u -> F (r *: u) = p * G u.
    by move=> u hu; rewrite (hOn u hu).
  have hpG := @real_subset_integral_agreement R _ H (S 1)
    (fun u => F (r *: u)) (fun u => p * G u) _ hBack hUnit.
  have hScaled := @kernel_sphere_subset_scale R _ H hH (S 1)
    (fun u => p * G u) (p * b) p^-1 hpG.
  rewrite (mulKf hpN) in hScaled.
  apply: (@real_subset_integral_agreement R _ H (S 1)
    (fun u => p^-1 * (p * G u)) G _ _ hScaled).
  by move=> u _; rewrite (mulKf hpN).
Qed.
End KernelSphereHomogeneous.
