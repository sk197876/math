(** Federer (1969), 5.2.10, p. 546: the kernels r^lambda and log o r on
    R^m \ {0}, r(x) = |x|, and their first partial derivatives.
    - D_i r^lambda (w) = lambda w_i r(w)^(lambda - 2) and
      D_i (log o r)(w) = w_i r(w)^(-2) for w <> 0;
    - r^lambda is essentially homogeneous of degree lambda in the sense of
      5.2.7, p. 541, with vanishing logarithmic part, and log o r is
      essentially homogeneous of degree 0 with logarithmic part 1;
    - the kernels w |-> c w_i r(w)^mu are positively homogeneous of degree
      mu + 1, and sum_i u_i (c u_i r(u)^mu) = c for |u| = 1.
    These facts feed the computation of Lap (r^(2-m) * chi) and
    Lap ((log o r) * chi) in 5.2.10. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import Hom GrassmannAbbreviations InnerProductUP
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormDifferentialUP NormPartialDerivative RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower RealPowerSuccessor
  SymmetricForms SymmetricFormZero HomogeneousPolynomialFunctions
  EssentialHomogeneityUP EssentialKernelHolderClassOne LaplacianOperator
  LaplacianRadialProfile LaplacianRadialPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section KernelHomogeneity.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation ip := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation log := (@RealExponential.logarithm R).

(** Source for [ball_nonzero]: Federer 5.2.10, p. 546: the ball
    {y : |y - a| < |a|} lies in R^m \ {0}. *)
Lemma ball_nonzero (a y : X) : N (y - a) < N a -> y != 0.
Proof.
move=> hy; apply/negP=> /eqP hy0; move: hy.
by rewrite hy0 sub0r (real_seminorm_negate hN.1) ltxx.
Qed.

(** Source for [radial_power_partial]: Federer 5.2.10, p. 546:
    D_i r^lambda (a) = lambda a_i r(a)^(lambda - 2) for a <> 0. *)
Lemma radial_power_partial (lambda : R) (a : X) (i : 'I_m) : a != 0 ->
  has_norm_partial_derivative abs (fun x => (real_power (N x) lambda : R^o))
    a i (lambda * a i * real_power (N a) (lambda - 2)).
Proof.
move=> ha.
have h := radial_profile_partial (power_profile_differential (lambda / 2))
  0 i ha.
have -> : lambda * a i * real_power (N a) (lambda - 2) =
    2 * a i * power_profile (lambda / 2) 1 (ip a a).
  rewrite norm_power_half // /power_profile /falling_power big_ord_recr.
  rewrite big_ord0 /= mul1r subr0.
  have -> : (lambda - 2) / 2 = lambda / 2 - 1%:R by field.
  by field.
apply: (essential_partial_derivative_local (d := N a) _ _ h).
  by rewrite inner_norm_gt0.
move=> y hy; rewrite /power_profile /falling_power big_ord0 mul1r subr0.
by rewrite norm_power_half //; exact: ball_nonzero hy.
Qed.

(** Source for [radial_log_partial]: Federer 5.2.10, p. 546:
    D_i (log o r)(a) = a_i r(a)^(-2) for a <> 0. *)
Lemma radial_log_partial (a : X) (i : 'I_m) : a != 0 ->
  has_norm_partial_derivative abs (fun x => (log (N x) : R^o))
    a i (1 * a i * real_power (N a) (-2)).
Proof.
move=> ha.
have h := radial_profile_partial (log_profile_differential (R := R)) 0 i ha.
have -> : 1 * a i * real_power (N a) (-2) =
    2 * a i * log_profile 1 (ip a a).
  rewrite norm_power_half // /log_profile /power_profile /falling_power.
  rewrite big_ord0 subr0.
  have -> : -2 / 2 = -1 :> R by field.
  by field.
apply: (essential_partial_derivative_local (d := N a) _ _ h).
  by rewrite inner_norm_gt0.
by move=> y hy; rewrite /= norm_log_half //; exact: ball_nonzero hy.
Qed.

(** Source for [radial_power_homogeneous]: Federer 5.2.10, p. 546:
    r^lambda is positively homogeneous of degree lambda. *)
Lemma radial_power_homogeneous (lambda : R) :
  kernel_positively_homogeneous lambda
    (fun x : X => (real_power (N x) lambda : R^o)).
Proof.
move=> x t _ ht; rewrite (real_seminorm_scale hN.1) gtr0_norm //.
by rewrite real_power_product ?(ltW ht) //; exact: inner_norm_nonnegative.
Qed.

(** Source for [radial_power_essential]: Federer 5.2.10, p. 546, with
    5.2.7, p. 541: r^lambda is essentially homogeneous of degree lambda,
    with logarithmic part 0. *)
Lemma radial_power_essential (lambda : R) :
  is_essentially_homogeneous_kernel N lambda
    (fun x : X => (real_power (N x) lambda : R^o)).
Proof.
exists (fun _ => 0), (fun x : X => (real_power (N x) lambda : R^o)).
split; first by left.
split; first exact: radial_power_homogeneous.
by move=> x _; rewrite scaler0 add0r.
Qed.

(** Source for [unit_form]: Federer 1.10.1, p. 44, the degree-zero
    symmetric form with coefficient 1, used for the logarithmic part
    of log o r in 5.2.10, p. 546. *)
Let unit_form : S_m X R^o 0 := zero_sform X (1 : R^o).

(** Source for [unit_form_constant]: Federer 1.10.4, p. 46: a
    homogeneous polynomial of degree 0 is constant. *)
Let unit_form_constant (x : X) :
  sform_polynomial_value unit_form x = sform_polynomial_value unit_form 0.
Proof.
have := sform_polynomial_scale_argument unit_form 0 x.
by rewrite scale0r expr0 scale1r=> ->.
Qed.

(** Source for [unit_form_nonzero]: Federer 1.10.4, p. 46: the
    polynomial function of a nonzero form is nonzero. *)
Let unit_form_nonzero : sform_polynomial_value unit_form 0 != 0.
Proof.
apply/eqP=> h0.
have hz : unit_form = 0.
  apply/(sform_polynomial_zero_iff (@pchar_num R) unit_form).1=> x.
  by rewrite unit_form_constant.
have hv := zero_sformK X (1 : R^o).
have hl := zero_sform_value_linear 1 (0 : S_m X R^o 0) 0.
rewrite scaler0 addr0 scale1r -[LHS]addr0 in hl.
move/addrI: hl=> hl.
by move: hv; rewrite -/unit_form hz -hl=> /eqP; rewrite eq_sym oner_eq0.
Qed.

(** Source for [unit_polynomial]: Federer 5.2.10, p. 546, with 1.10.4,
    p. 46: the constant function 1 as a homogeneous polynomial function
    of degree 0. *)
Let unit_polynomial : X -> R^o :=
  sform_polynomial_value
    ((((sform_polynomial_value unit_form 0)^-1 - 1) *: unit_form)
      + unit_form).

(** Source for [unit_polynomialE]: Federer 5.2.10, p. 546. *)
Let unit_polynomialE (x : X) : unit_polynomial x = 1.
Proof.
rewrite /unit_polynomial sform_polynomial_linear.
have hc := unit_form_nonzero.
set c := sform_polynomial_value unit_form 0.
change ((c^-1 - 1) * sform_polynomial_value unit_form x
  + sform_polynomial_value unit_form x = 1).
rewrite unit_form_constant -/c.
by field.
Qed.

(** Source for [radial_log_essential]: Federer 5.2.10, p. 546, with
    5.2.7, p. 541: log o r is essentially homogeneous of degree 0,
    with logarithmic part the constant polynomial 1. *)
Lemma radial_log_essential :
  is_essentially_homogeneous_kernel N 0 (fun x : X => (log (N x) : R^o)).
Proof.
apply: (essentially_homogeneous_kernel_of_dilation hN
  (P := unit_polynomial)).
  right; exists 0%N; split=> //.
  by exists ((((sform_polynomial_value unit_form 0)^-1 - 1) *: unit_form)
    + unit_form).
move=> t x ht hx.
have hx0 : 0 < N x by rewrite inner_norm_gt0.
rewrite (real_seminorm_scale hN.1) gtr0_norm // real_logarithm_product //.
rewrite real_power_zero_exponent scale1r unit_polynomialE !regular_scaleE.
by rewrite mulr1 addrC.
Qed.

(** Source for [radial_coordinate_homogeneous]: Federer 5.2.10,
    p. 546: w |-> c w_i r(w)^mu is positively homogeneous of degree
    mu + 1. *)
Lemma radial_coordinate_homogeneous (c mu : R) (i : 'I_m) :
  kernel_positively_homogeneous (mu + 1)
    (fun w : X => (c * w i * real_power (N w) mu : R^o)).
Proof.
move=> x t _ ht; rewrite (real_seminorm_scale hN.1) gtr0_norm //.
rewrite real_power_product ?(ltW ht) //; last exact: inner_norm_nonnegative.
rewrite real_power_add_exponents_positive // real_power_one_exponent ?ltW //.
rewrite regular_scaleE !ffunE.
change (c * (t * x i) * (real_power t mu * real_power (N x) mu) =
  real_power t mu * t * (c * x i * real_power (N x) mu)).
by ring.
Qed.

(** Source for [radial_coordinate_sphere]: Federer 5.2.10, p. 546:
    sum_i u_i (c u_i r(u)^mu) = c whenever |u| = 1. *)
Lemma radial_coordinate_sphere (c mu : R) (u : X) : N u = 1 ->
  \sum_i u i * (c * u i * real_power (N u) mu) = c.
Proof.
move=> hu.
have hs : \sum_i u i ^+ 2 = 1.
  by rewrite -inner_self_coordinates -(inner_norm_sqr ipP) hu expr1n.
rewrite hu real_power_one_base.
transitivity (c * \sum_i u i ^+ 2); last by rewrite hs mulr1.
by rewrite mulr_sumr; apply: eq_bigr=> i _; rewrite expr2; ring.
Qed.
End KernelHomogeneity.
