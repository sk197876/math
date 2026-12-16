(** OpenAI (2026), Lemmas 5.1 and 5.2.
    Choice of the starting parameters. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessParameters.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).

(** Source for [aer_excess_roof]: blueprint ex:new-path.
    The upper endpoint of the strip. *)
Definition aer_excess_roof (T F : R) := E (-(8*F+2*L T)).

(** Source for [aer_excess_parameters]: blueprint ex:new-path.
    These bounds will be used with several fixed constants
    in place of H. *)
Definition aer_excess_parameters (T F H : R) :=
  [ /\ 1 < T, 4 <= L T, L T <= F, H <= F & F^+4 <= T ].

(** Source for [aer_excess_parameters_large]: blueprint
    ex:new-path and sx:new-growth. *)
Theorem aer_excess_parameters_large Q H :
    (0 < Q)%N ->
    exists T0 : R, 1 < T0 /\ forall T, T0 <= T ->
      aer_excess_parameters T (rate Q T) H.
Proof.
move=> qp.
have [r [_ rate0]] := @aer_signed_rate_growth R Q 1 (1/4) qp ltr01
  (ltac:(by rewrite divr_gt0)).
have [s [_ big]] := @aer_signed_rate_unbounded R Q H.
pose T0 := Num.max (E 4) (Num.max r s).
have e4 : 1 < E 4 by have := real_exponential_tangent laws 4; lra.
exists T0; split; first by apply: (lt_le_trans e4); rewrite le_max lexx.
move=> T large.
rewrite /T0 ge_max in large.
have [eT rs] := andP large.
rewrite ge_max in rs; have [rt st] := andP rs.
have t1 := lt_le_trans e4 eT.
have tp := lt_trans ltr01 t1.
have high : 4 <= L T.
  by rewrite -real_exponential_order (real_exponential_logarithm laws tp).
have ln : 0 <= L T by lra.
have [low up] := rate0 T rt.
rewrite (real_power_one_exponent ln) in low.
have fl : L T <= rate Q T by lra.
split=> //; first exact (big T st).
apply: (le_trans (lerXn2r 4 (le_trans ln fl)
  (real_power_nonnegative T (1/4)) up)).
rewrite (real_power_positive_base _ tp) -real_exponential_natural_multiple.
rewrite -[leRHS](real_exponential_logarithm laws tp) real_exponential_order.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
Qed.

Variables T F : R.
Local Notation eta := (E (-(2*F))).
Local Notation rho := (aer_excess_roof T F).
Hypotheses (t1 : 1 < T) (high : 4 <= F) (le : L T <= F).

(** Source for [aer_excess_roof_range]: blueprint ex:new-path.
    The upper endpoint is small enough for localisation. *)
Theorem aer_excess_roof_range c :
    0 < c -> c^-1 <= F ->
    [ /\ 0 < eta <= 1, 0 < rho <= 1,
      rho <= c*eta^+2/T^+2 &
      -10*F <= L rho <= 0 ].
Proof.
move=> cp low.
have tp := lt_trans ltr01 t1.
have t0 : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01 // ltW.
have fp : 4 <= F := high.
have hi : L T <= F := le.
have small : E (-(4*F)) <= c.
  rewrite real_exponential_negative_inverse -[leRHS]invrK
    (lef_pV2 (real_exponential_positive laws _) (ltac:(by rewrite invr_gt0) : 0 < c^-1)).
  by have := real_exponential_tangent laws (4*F); lra.
split.
- apply/andP; split; first exact (real_exponential_positive laws _).
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order; lra.
- rewrite /rho /aer_excess_roof; apply/andP; split; first exact (real_exponential_positive laws _).
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order; lra.
- rewrite ler_pdivlMr ?exprn_gt0 //.
  apply: (le_trans _ (ler_wpM2r (sqr_ge0 _) small)).
  rewrite /rho /aer_excess_roof -[T in T^+2](real_exponential_logarithm laws tp)
    !expr2 -!(real_exponential_add laws) real_exponential_order.
  by lra.
rewrite /rho /aer_excess_roof (real_logarithm_exponential laws).
by apply/andP; split; lra.
Qed.
End ExcessParameters.
