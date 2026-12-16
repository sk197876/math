(** Kolasiński, Lemma 9.14. Normalise the square-root inequality
    from the geometric tilt estimate at s/2 and the height
    estimate at s, using the constant fixed in Remark 9.2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import RealPower RealPowerSuccessor RealPowerHalfNatural.
From MK2 Require Import DecayExcess DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightTiltScale.
Variables (R : realType) (k n : nat) (s t h : R).
Local Notation half := (s/2).
Local Notation psi := (fine (mk2_9_8_normalised_excess half k t%:E)).
Local Notation beta := (fine (mk2_9_8_normalised_excess s k.+2 h%:E)).
Local Notation CHT := (@mk2_9_2_height_tilt_constant R n k).

Theorem mk2_9_14_geometric_height_tilt_scale :
  0 < s -> 0 <= t -> 0 <= h ->
  Num.sqrt t <= Num.sqrt (2:R)*(2*(4+n%:R)/s+1/s)*Num.sqrt h ->
  psi <= CHT*beta.
Proof.
move=> s0 t0 h0 comparison.
have half0 : 0 < half by rewrite divr_gt0 ?ltr0n.
have finite_t : (0 <= t%:E < +oo)%E by rewrite lee_fin t0 ltry.
have finite_h : (0 <= h%:E < +oo)%E by rewrite lee_fin h0 ltry.
have [psi0 [_ square_t]] := @mk2_9_8_normalised_excess_square R half k _ half0 finite_t.
have [beta0 [_ square_h]] := @mk2_9_8_normalised_excess_square R s k.+2 _ s0 finite_h.
pose a := (Num.sqrt half)^+k.
pose b := (Num.sqrt (2:R))^+k.
have a0 : 0 < a by apply: exprn_gt0; rewrite sqrtr_gt0.
have b0 : 0 <= b := exprn_ge0 k (sqrtr_ge0 (2:R)).
have t_scale : real_power half (k%:R/2) = a by rewrite real_power_half_natural.
have h_scale : real_power s (k.+2%:R/2) = a*b*s.
  have root_s : Num.sqrt s = Num.sqrt half * Num.sqrt (2:R).
    have same : half*2 = s by rewrite divfK ?pnatr_eq0.
    by have roots := congr1 Num.sqrt (esym same); rewrite (@sqrtrM R half 2 (ltW half0)) in roots.
  rewrite real_power_half_natural // -[k.+2]addn2 exprD [((Num.sqrt s)^+2)]sqr_sqrtr ?ltW //.
  by rewrite [in LHS]root_s exprMn.
rewrite t_scale in square_t; rewrite h_scale in square_h.
have root_t : Num.sqrt t = a*psi.
  apply: trans_eq (congr1 Num.sqrt (EFin_inj square_t)) _.
  by rewrite sqrtr_sqr (ger0_norm (mulr_ge0 (ltW a0) psi0)).
have root_h : Num.sqrt h = a*b*s*beta.
  apply: trans_eq (congr1 Num.sqrt (EFin_inj square_h)) _.
  by rewrite sqrtr_sqr (ger0_norm (mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW a0) b0) (ltW s0)) beta0)).
have scaled : Num.sqrt (2:R)*(2*(4+n%:R)/s+1/s)*(a*b*s*beta) =
    a*(b*(Num.sqrt 2*(2*(4+n%:R)+1))*beta).
  have cancel_s : (2*(4+n%:R)/s+1/s)*s = 2*(4+n%:R)+1.
    by rewrite -mulrDl divfK ?gt_eqF.
  have arrange : Num.sqrt (2:R)*(2*(4+n%:R)/s+1/s)*(a*b*s*beta) =
      a*b*Num.sqrt 2*((2*(4+n%:R)/s+1/s)*s)*beta by ring.
  rewrite arrange cancel_s; ring.
rewrite root_t root_h scaled ler_pM2l // in comparison.
apply: le_trans comparison _.
have rt_two : Num.sqrt (2:R) <= 2.
  rewrite -(ler_sqr (sqrtr_ge0 (2:R)) (ler0n R 2)) sqr_sqrtr ?ler0n //.
  by rewrite expr2 -natrM ler_nat.
have coefficient : Num.sqrt (2:R)*(2*(4+n%:R)+1) <= 2*(Num.sqrt 2*(4+n%:R)+1).
  have first : Num.sqrt (2:R)*(2*(4+n%:R)+1) = 2*Num.sqrt 2*(4+n%:R)+Num.sqrt 2 by ring.
  have second : 2*(Num.sqrt (2:R)*(4+n%:R)+1) = 2*Num.sqrt 2*(4+n%:R)+2 by ring.
  by rewrite first second lerD2l.
have bound := ler_wpM2r beta0 (ler_wpM2l b0 coefficient).
have regroup : b*(2*(Num.sqrt 2*(4+n%:R)+1))*beta = CHT*beta.
  rewrite /mk2_9_2_height_tilt_constant /b real_power_add_exponents_positive ?ltr0n //.
  rewrite real_power_one_exponent ?ler0n // real_power_half_natural ?ltr0n //.
  ring.
by rewrite regroup in bound.
Qed.

End ComparisonHeightTiltScale.
