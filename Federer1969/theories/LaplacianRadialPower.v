(** Federer (1969), 5.2.10, p. 545: letting r(x) = |x| for x in R^m,
      Lap r^lambda = lambda (m - 2 + lambda) r^(lambda - 2),
      Lap (log o r) = (m - 2) r^(-2)
    on R^m \ {0}. Both functions are of class infinity there. The proof
    applies the radial calculus of LaplacianRadialProfile.v to the
    derivative sequences of q |-> q^(lambda/2) and q |-> (1/2) log q on
    the positive axis, whose differentials are given in 3.2.13, p. 250.
    Federer states the first formula for lambda <> 0; it also holds,
    trivially, for lambda = 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import Hom GrassmannAbbreviations InnerProductUP
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormDifferentialUP NormDifferentialArithmetic
  NormDifferentialLocal NormRegularity NormRegularityOperations
  RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower RealPowerSuccessor RealPowerLogarithm
  RealPowerDifferential RealLogarithmDifferential LaplacianOperator
  LaplacianRadialProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RadialPower.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation ip := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation positive := (fun t : R => 0 < t).
Local Notation log := (@RealExponential.logarithm R).

(** Source for [falling_power]: Federer 5.2.10, p. 545, the coefficient
    mu (mu - 1) ... (mu - k + 1) of the k-th derivative of q^mu. *)
Definition falling_power (mu : R) (k : nat) : R := \prod_(j < k) (mu - j%:R).

(** Source for [falling_powerS]: Federer 5.2.10, p. 545. *)
Lemma falling_powerS mu k :
  falling_power mu k.+1 = falling_power mu k * (mu - k%:R).
Proof. by rewrite /falling_power big_ord_recr. Qed.

(** Source for [power_profile]: Federer 5.2.10, p. 545, the k-th
    derivative of q |-> q^mu on the positive axis. *)
Definition power_profile (mu : R) (k : nat) (q : R) : R :=
  falling_power mu k * real_power q (mu - k%:R).

(** Source for [power_profile_differential]: Federer 3.2.13, p. 250,
    supporting 5.2.10, p. 545: (q^mu)^(k)' = (q^mu)^(k+1). *)
Lemma power_profile_differential mu k a : 0 < a ->
  exists L : Hom R^o R^o,
    has_norm_differential abs abs positive (power_profile mu k) a L /\
    forall t, L t = t *: (power_profile mu k.+1 a : R^o).
Proof.
move=> ha.
have hD := real_power_differential (mu - k%:R) ha.
have hS := norm_differential_scale hR hR (falling_power mu k) hD.
exists (falling_power mu k *: real_power_linear_term (mu - k%:R) a); split.
  exact: (norm_differential_restrict _ (positive_interior ha) hS).
move=> t; rewrite hom_scaleE.
change (falling_power mu k * ((mu - k%:R) * real_power a (mu - k%:R - 1) * t)
  = t * (falling_power mu k.+1 * real_power a (mu - k.+1%:R))).
rewrite falling_powerS -natr1 opprD addrA; ring.
Qed.

(** Source for [log_profile]: Federer 5.2.10, p. 545, the function
    q |-> (1/2) log q and its derivatives (1/2) (q^(-1))^(k). *)
Definition log_profile (k : nat) (q : R) : R :=
  if k is k'.+1 then 2^-1 * power_profile (-1) k' q else 2^-1 * log q.

(** Source for [log_profile_differential]: Federer 3.2.13, p. 250,
    supporting 5.2.10, p. 545. *)
Lemma log_profile_differential k a : 0 < a ->
  exists L : Hom R^o R^o,
    has_norm_differential abs abs positive (log_profile k) a L /\
    forall t, L t = t *: (log_profile k.+1 a : R^o).
Proof.
move=> ha; case: k=> [|k].
  have hD := real_logarithm_differential ha.
  have hS := norm_differential_scale hR hR (2^-1) hD.
  exists (2^-1 *: real_logarithm_linear_term a); split.
    exact: (norm_differential_restrict _ (positive_interior ha) hS).
  move=> t; rewrite hom_scaleE.
  change (2^-1 * (a^-1 * t) = t * (2^-1 * (falling_power (-1) 0
    * real_power a (-1 - 0%:R)))).
  have hm1 : real_power a (-1) = a^-1.
    have h := real_power_add_exponents_positive 1 (-1) ha.
    rewrite subrr real_power_zero_exponent real_power_one_exponent in h;
      last exact: ltW.
    by apply: (mulfI (lt0r_neq0 ha)); rewrite -h mulfV ?lt0r_neq0.
  by rewrite /falling_power big_ord0 subr0 hm1; ring.
have [L [hL hLt]] := power_profile_differential (-1) k ha.
have hS := norm_differential_scale hR hR (2^-1) hL.
exists (2^-1 *: L); split=> // t.
rewrite hom_scaleE hLt.
by change (2^-1 * (t * power_profile (-1) k.+1 a)
  = t * (2^-1 * power_profile (-1) k.+1 a)); ring.
Qed.

(** Source for [norm_power_half]: Federer 5.2.10, p. 545:
    r^lambda = (x . x)^(lambda/2) for x <> 0. *)
Lemma norm_power_half (x : X) (lambda : R) : x != 0 ->
  real_power (N x) lambda = real_power (ip x x) (lambda / 2).
Proof.
move=> hx; have hr : 0 < N x by rewrite inner_norm_gt0.
rewrite -(inner_norm_sqr ipP) !real_power_positive_base ?exprn_gt0 //.
rewrite expr2 real_logarithm_product //; congr RealExponential.exponential.
by field.
Qed.

(** Source for [norm_log_half]: Federer 5.2.10, p. 545:
    log r = (1/2) log (x . x) for x <> 0. *)
Lemma norm_log_half (x : X) : x != 0 -> log (N x) = 2^-1 * log (ip x x).
Proof.
move=> hx; have hr : 0 < N x by rewrite inner_norm_gt0.
rewrite -(inner_norm_sqr ipP) expr2 real_logarithm_product //; by field.
Qed.

(** Source for [federer_5_2_10_power_smooth]: Federer 5.2.10, p. 545:
    r^lambda is of class infinity on R^m \ {0}. *)
Lemma federer_5_2_10_power_smooth (lambda : R) :
  norm_class_all_orders hN hR punctured
    (fun x => (real_power (N x) lambda : R^o)).
Proof.
move=> k.
have h := radial_profile_smooth m (power_profile_differential (lambda / 2)) 0 k.
apply: (norm_class_domain_agreement _ h)=> x hx.
rewrite /power_profile /falling_power big_ord0 mul1r subr0.
by rewrite norm_power_half.
Qed.

(** Source for [federer_5_2_10_log_smooth]: Federer 5.2.10, p. 545:
    log o r is of class infinity on R^m \ {0}. *)
Lemma federer_5_2_10_log_smooth :
  norm_class_all_orders hN hR punctured (fun x => (log (N x) : R^o)).
Proof.
move=> k.
have h := radial_profile_smooth m log_profile_differential 0 k.
apply: (norm_class_domain_agreement _ h)=> x hx.
by rewrite norm_log_half.
Qed.

(** Source for [federer_5_2_10_power]: Federer 5.2.10, p. 545,
      Lap r^lambda = lambda (m - 2 + lambda) r^(lambda - 2)
    on R^m \ {0}. Federer assumes lambda <> 0; the formula holds for
    every real lambda. *)
Theorem federer_5_2_10_power (lambda : R) :
  is_laplacian hR punctured (fun x => (real_power (N x) lambda : R^o))
    (fun x => lambda * (m%:R - 2 + lambda) * real_power (N x) (lambda - 2)).
Proof.
have h := radial_profile_laplacian m (power_profile_differential (lambda / 2)).
apply: (laplacian_function_agreement _ (laplacian_value_agreement _ h)).
  move=> x hx; rewrite /power_profile /falling_power big_ord0 mul1r subr0.
  by rewrite norm_power_half.
move=> x hx; have hq : 0 < ip x x by rewrite (inner_positive ipP).
rewrite norm_power_half //.
rewrite /power_profile /falling_power !big_ord_recr !big_ord0 /=.
have hE : real_power (ip x x) (lambda / 2 - 1) =
    ip x x * real_power (ip x x) (lambda / 2 - 2%:R).
  rewrite -[X in _ = X * _](real_power_one_exponent (ltW hq)).
  rewrite -real_power_add_exponents_positive //; congr real_power; ring.
have hF : (lambda - 2) / 2 = lambda / 2 - 1 by field.
by rewrite hF hE; field.
Qed.

(** Source for [federer_5_2_10_log]: Federer 5.2.10, p. 545,
      Lap (log o r) = (m - 2) r^(-2)
    on R^m \ {0}. *)
Theorem federer_5_2_10_log :
  is_laplacian hR punctured (fun x => (log (N x) : R^o))
    (fun x => (m%:R - 2) * real_power (N x) (-2)).
Proof.
have h := radial_profile_laplacian m log_profile_differential.
apply: (laplacian_function_agreement _ (laplacian_value_agreement _ h)).
  by move=> x hx; rewrite norm_log_half.
move=> x hx; have hq : 0 < ip x x by rewrite (inner_positive ipP).
rewrite norm_power_half //.
rewrite /log_profile /power_profile /falling_power !big_ord_recr !big_ord0 /=.
have hE : real_power (ip x x) (-1 - 0%:R) =
    ip x x * real_power (ip x x) (-1 - 1%:R).
  rewrite -[X in _ = X * _](real_power_one_exponent (ltW hq)).
  rewrite -real_power_add_exponents_positive //; congr real_power; ring.
have hF : -2 / 2 = -1 - 0%:R :> R by field.
by rewrite hF hE; field.
Qed.
End RadialPower.
