(** Federer (1969), 5.2.7, p. 542: radial bounds for the norm of
    an essentially homogeneous kernel and the logarithmic factor. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealNormUP RealPower RealPowerSuccessor
  RealPowerContinuity RealPowerLogarithm RealExponentialSealed
  RealExponentialLaws EssentialHomogeneityUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [kernel_logarithm_two_powers_bound]: Federer 5.2.7,
    p. 542, finiteness of the radial logarithmic integral. At any
    positive radius the absolute logarithm is bounded by the sum of
    a negative and a positive power, divided by their positive degree. *)
Lemma kernel_logarithm_two_powers_bound (R : realType) (r e : R) :
  0 < r -> 0 < e ->
  `| RealExponential.logarithm r | <=
    (real_power r (-e) + real_power r e) / e.
Proof.
move=> hr he.
pose y := real_power r e.
have hy : 0 < y := @real_power_strictly_positive R r e hr.
have hyInv : 0 < y^-1 by rewrite invr_gt0.
have hUp := real_logarithm_tangent hy.
have hLow := real_logarithm_tangent hyInv.
rewrite (real_logarithm_inverse hy) in hLow.
have hLog : `| RealExponential.logarithm y | <= y^-1+y.
  rewrite ler_norml; apply/andP; split; lra.
have hRewrite : `| RealExponential.logarithm y | = `| RealExponential.logarithm r | * e.
  by rewrite /y (@real_logarithm_power R r e hr) normrM (gtr0_norm he) mulrC.
rewrite (@ler_pdivlMr R e _ _ he) (@real_power_negative_exponent R r e hr).
by rewrite -hRewrite.
Qed.

Section EssentialKernelRadialBounds.
Variable R : realType.
Variables X V : lmodType R.
Variables (N : X -> R) (NV : V -> R).
Hypotheses (hN : is_real_norm N) (hNV : is_real_norm NV).
Variables (degree : R) (K P Q : X -> V).
Hypothesis hP : kernel_logarithmic_polynomial degree P.
Hypothesis hQ : kernel_positively_homogeneous degree Q.
Hypothesis hK : forall x, x != 0 ->
  K x = RealExponential.logarithm (N x) *: P x + Q x.

(** Source for [essential_kernel_norm_dilated_bound]: Federer 5.2.7,
    p. 542, the triangle inequality on the sphere of radius r. It
    separates the logarithmic and homogeneous contributions before the
    sphere is integrated and uses the norm of each coefficient. *)
Lemma essential_kernel_norm_dilated_bound (r : R) (u : X) :
  0 < r -> N u = 1 ->
  NV (K (r *: u)) <= real_power r degree *
    (`| RealExponential.logarithm r | * NV (P u) + NV (Q u)).
Proof.
move=> hr hu.
have huNe : u != 0.
  rewrite -(@real_norm_positive R X N hN.1 hN.2) hu; exact: ltr01.
have hruNe := @kernel_positive_dilation_nonzero R X N hN u r huNe hr.
have hRad : N (r *: u) = r by rewrite (real_seminorm_scale hN.1) (gtr0_norm hr) hu mulr1.
have hpow : 0 <= real_power r degree := real_power_nonnegative _ _.
rewrite (@hK _ hruNe) hRad (kernel_logarithmic_polynomial_scaling hP u hr)
  (@hQ u r huNe hr).
apply: le_trans (real_seminorm_triangle hNV.1 _ _) _.
by rewrite !(real_seminorm_scale hNV.1) (ger0_norm hpow) mulrDr mulrCA.
Qed.

(** Source for [essential_kernel_norm_radial_bound]: Federer 5.2.7,
    p. 542. Fixed bounds for the two coefficient norms on the unit
    sphere give the corresponding radial majorant at every nonzero
    vector. The normalized direction lies on the original unit sphere. *)
Lemma essential_kernel_norm_radial_bound (A B : R) (x : X) :
  (forall u, N u = 1 -> NV (P u) <= A) ->
  (forall u, N u = 1 -> NV (Q u) <= B) -> x != 0 ->
  NV (K x) <= real_power (N x) degree *
    (`| RealExponential.logarithm (N x) | * A + B).
Proof.
move=> hA hB hx.
have hr : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
pose u := (N x)^-1 *: x.
have hu : N u = 1.
  by rewrite /u (real_seminorm_scale hN.1) gtr0_norm ?invr_gt0 // mulVf ?gt_eqF.
have hxE : N x *: u = x by rewrite /u scalerA mulfV ?gt_eqF // scale1r.
have hValue := @essential_kernel_norm_dilated_bound (N x) u hr hu.
rewrite hxE in hValue.
have hLogProd := ler_wpM2l (normr_ge0 (RealExponential.logarithm (N x))) (hA u hu).
have hPoly := lerD hLogProd (hB u hu).
have hScale := ler_wpM2l (real_power_nonnegative (N x) degree) hPoly.
exact (le_trans hValue hScale).
Qed.
End EssentialKernelRadialBounds.
