(** Allard (1972), proof of 5.1(1), pp. 444–445.
    Flatten a radial profile at zero by subtracting
    the product of a scaled plateau and the profile
    increment. The printed error uses the derivative
    multiplied by the radial variable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AllardRadialProfileFlattening.
Variable R : realType.
Variables theta theta' chi chi' : R -> R.
Variable r : R.

Definition allard_flattened_radial_profile t :=
  theta t - chi (t/r) * (theta t - theta 0).

Definition allard_flattened_radial_profile_derivative t :=
  theta' t - (chi' (t/r)/r * (theta t - theta 0) + chi (t/r) * theta' t).

Lemma allard_flattened_radial_profile_plateau :
  0 < r -> (forall v, `|v| < 1 -> chi v = 1) ->
  forall t, `|t| < r -> allard_flattened_radial_profile t = theta 0.
Proof.
move=> positive_r plateau t small.
have h : `|t/r| < 1 by rewrite normrM normfV (ger0_norm (ltW positive_r))
  ltr_pdivrMr // mul1r.
by rewrite /allard_flattened_radial_profile (plateau _ h) mul1r subKr.
Qed.

Theorem allard_radial_profile_flattening_errors (M D : R) :
  0 < r -> 0 <= M -> 0 <= D ->
  (forall v, `|chi v| <= 1) -> (forall v, `|chi' v| <= D) ->
  (forall v, 2 <= `|v| -> chi v = 0 /\ chi' v = 0) ->
  (forall t, `|theta t - theta 0| <= M * `|t|) ->
  (forall t, `|theta' t| <= M) ->
  forall t,
    `|allard_flattened_radial_profile t - theta t| <= (2*r)*M /\
    `|t * (allard_flattened_radial_profile_derivative t - theta' t)|
      <= (2*r)*((2*D+1)*M).
Proof.
move=> positive_r nonnegative_M nonnegative_D bound_chi bound_chi' support_chi
  increment bound_theta' t.
have positive_2r : 0 <= 2*r by rewrite mulr_ge0 ?ler0n ?ltW.
have nonnegative_C : 0 <= (2*D+1)*M by rewrite mulr_ge0 ?addr_ge0 ?mulr_ge0 ?ler0n.
case: (lerP 2 `|t/r|)=> [outside|inside].
- have [zero_chi zero_chi'] := support_chi _ outside.
  rewrite /allard_flattened_radial_profile /allard_flattened_radial_profile_derivative
    zero_chi zero_chi' !mul0r addr0 !subr0 !subrr mulr0 !normr0.
  by split; apply: mulr_ge0.
- have bound_t : `|t| <= 2*r.
    apply: ltW; move: inside.
    by rewrite normrM normfV (ger0_norm (ltW positive_r)) ltr_pdivrMr.
  have scaled_t : `|t| / r <= 2 by rewrite ler_pdivrMr.
  have err1 : `|chi (t/r)| * `|theta t - theta 0| <= (2*r)*M.
    apply: le_trans (ler_wpM2r (normr_ge0 _) (bound_chi _)) _.
    by rewrite mul1r mulrC; exact: le_trans (increment _) (ler_wpM2l nonnegative_M bound_t).
  have err2 :
      `|chi' (t/r) / r * (theta t - theta 0)| <= (2*D)*M.
    rewrite !normrM normfV (ger0_norm (ltW positive_r)).
    have factor_nonnegative : 0 <= `|chi' (t/r)| * r^-1.
      by rewrite mulr_ge0 ?normr_ge0 ?invr_ge0 ?ltW.
    have bound_increment := ler_wpM2l factor_nonnegative (increment t).
    apply: le_trans bound_increment _.
    have rearrange : (`|chi' (t/r)| * r^-1) * (M * `|t|) =
        (`|chi' (t/r)| * (`|t| / r)) * M by ring.
    have bound_product : `|chi' (t/r)| * (`|t| / r) <= 2*D.
      have h := bound_chi' (t/r).
      have last_bound : `|chi' (t/r)| * 2 <= 2*D by lra.
      exact: le_trans (ler_wpM2l (normr_ge0 _) scaled_t) last_bound.
    rewrite rearrange; nra.
  have err3 : `|chi (t/r) * theta' t| <= M.
    rewrite normrM; apply: le_trans (ler_wpM2r (normr_ge0 _) (bound_chi _)) _.
    by rewrite mul1r.
  split.
  + by rewrite /allard_flattened_radial_profile addrAC subrr add0r normrN normrM.
  + rewrite /allard_flattened_radial_profile_derivative addrAC subrr add0r normrM normrN.
    apply: le_trans (ler_wpM2l (normr_ge0 _) (ler_normD _ _)) _.
    have err : `|chi' (t/r)/r * (theta t-theta 0)| + `|chi (t/r) * theta' t| <= (2*D+1)*M.
      rewrite mulrDl mul1r; exact: lerD err2 err3.
    exact: le_trans (ler_wpM2l (normr_ge0 _) err) (ler_wpM2r nonnegative_C bound_t).
Qed.

End AllardRadialProfileFlattening.
