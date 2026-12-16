(** OpenAI (2026), Section 5.4. Uniform costs at the threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted
  ExcessWitnessPrice ExcessBarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessTimeCosts.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_excess_half_radius]: blueprint ex:initialization.
    The preceding logarithmic interval shortens the
    radius by a factor at most two. *)
Lemma aer_excess_half_radius (v b t : R) :
    0 < v -> 1 <= b -> L v-(8*b)^-1 <= t -> v/2 <= E t.
Proof.
move=> vp b1 near0.
have bp := lt_le_trans ltr01 b1.
have pos := mulr_gt0 (ltr0n R 8) bp.
have h2 : (8*b)^-1 <= 1/2 by rewrite -[leLHS]mul1r ler_pdivrMr //; lra.
rewrite -[in leLHS](real_exponential_logarithm laws vp) mulrC -ler_pdivlMr
  ?(real_exponential_positive laws) // -[in leRHS]real_exponential_negative_inverse
  -(real_exponential_add laws).
apply: (le_trans _ (real_exponential_tangent laws _)); lra.
Qed.

Variables (T F g a : R).
Local Notation z := (E (-a)).
Local Notation cost := ((a^+20)^-1).
Local Notation cap := (E (g*a/2)).
Hypotheses (tp : 0 < T) (logT : L T <= F/2) (fp : 256 <= F)
  (lo : F^+2 <= a) (gp : 0 < g) (big : 46 <= g*F).

(** Source for [aer_excess_moment_room]: blueprint
    eq:ex:rough-height. The moment comparison needs the
    upper bound only while the barrier can vanish. *)
Theorem aer_excess_moment_room : 4*T <= cap.
Proof.
have pos := lt_le_trans (ltr0n R 256) fp.
have le : (4:R) <= E 3.
  apply: (le_trans _ (real_exponential_tangent laws 3)); by lra.
have top := ler_wpM2r (ltW tp) le.
have shift : E 3*T = E (3+L T).
  by rewrite [in RHS](real_exponential_add laws) (real_exponential_logarithm laws tp).
rewrite shift in top; apply: (le_trans top); rewrite real_exponential_order.
have step := le_trans (ler_wpM2r (ltW pos) big) (ltac:(
  rewrite -mulrA -expr2; exact (ler_wpM2l (ltW gp) lo)) : g*F*F <= g*a).
move: logT fp; lra.
Qed.

Variables (v s C b I : R).
Local Notation J := (v^+2*z).
Local Notation K := (s^+2*z).
Local Notation d := ((8*C)^-1).
Local Notation A := (2*L v-L I).
Hypotheses (vp : 0 < v) (sp : 0 < s) (sv : s <= v) (ip : 0 < I)
  (one : 1 <= b) (c1 : 1 <= C) (a1 : 1 <= a).

(** Source for [aer_excess_threshold_value]: blueprint ex:initialization. *)
Theorem aer_excess_threshold_value :
    a <= A -> A <= a+L b -> I <= J /\ J <= b*I.
Proof.
move=> low high.
have bp := lt_le_trans ltr01 one.
have same : J = E (2*L v-a).
  by rewrite (real_exponential_add laws) real_exponential_natural_multiple
    (real_exponential_logarithm laws vp).
split.
- rewrite same -[leLHS](real_exponential_logarithm laws ip) real_exponential_order.
  by lra.
rewrite same -[b](real_exponential_logarithm laws bp)
  -[I](real_exponential_logarithm laws ip) -(real_exponential_add laws)
  real_exponential_order.
by lra.
Qed.

(** Source for [aer_excess_earlier_allowance]: blueprint
    eq:ex:rough-height and ex:initialization. *)
Lemma aer_excess_earlier_allowance (u M : R) :
    v/2 <= s -> I <= J -> M <= T -> u <= M*I -> u <= cap*K.
Proof.
move=> half ij price paid.
have le : v <= 2*s by move: half; lra.
have step := lerXn2r 2 (ltW vp) (mulr_ge0 (ler0n R 2) (ltW sp)) le.
have pos := ltW (real_exponential_positive laws (-a)).
have kn := mulr_ge0 (sqr_ge0 s) pos.
have cost0 : J <= 4*K.
  have upper := ler_wpM2r pos step.
  rewrite !expr2 in upper *.
  by rewrite [4*(s*s*z)](ltac:(by ring) : 4*(s*s*z) = 2*s*(2*s)*z).
apply: (le_trans paid).
apply: (le_trans (ler_wpM2r (ltW ip) price)).
have bound := ler_wpM2l (ltW tp) (le_trans ij cost0).
rewrite mulrCA mulrA in bound.
exact (le_trans bound (ler_wpM2r kn aer_excess_moment_room)).
Qed.

(** Source for [aer_excess_earlier_cost]: blueprint
    eq:ex:mass-from-dirichlet and ex:initialization. *)
Theorem aer_excess_earlier_cost :
    J <= b*I -> 16*C*b <= a -> a <= T/2 ->
    K <= b*I /\ cost*K <= d*I/2 /\ s^+2*(E (-T)/2) <= I/8.
Proof.
move=> ji large limit.
have bp := lt_le_trans ltr01 one.
have cp := lt_le_trans ltr01 c1.
have ap := lt_le_trans ltr01 a1.
have dp := mulr_gt0 (ltr0n R 8) cp.
have ep := ltW (real_exponential_positive laws (-a)).
have kn := mulr_ge0 (sqr_ge0 s) ep.
have cap0 := le_trans (ler_wpM2r ep (lerXn2r 2 (ltW sp) (ltW vp) sv)) ji.
split; first exact cap0.
split.
- have le : 16*C*b <= a^+20.
    apply: (le_trans large); rewrite -[leLHS]expr1.
    exact (ler_weXn2l a1 (isT : (1 <= 20)%N)).
  have id0 : cost*K = K/a^+20 by rewrite mulrC.
  have id1 : d*I/2 = I/(16*C) by field; rewrite gt_eqF.
  rewrite id0 id1 ler_pdivrMr ?exprn_gt0 // [I/(16*C)*a^+20]mulrAC
    ler_pdivlMr ?mulr_gt0 ?ltr0n //.
  rewrite [K*(16*C)]mulrC [I*a^+20]mulrC.
  exact (le_trans (ler_wpM2l (ltW (mulr_gt0 (ltr0n R 16) cp)) cap0)
    (ltac:(by rewrite mulrA; exact (ler_wpM2r (ltW ip) le)))).
have first := ler_wpM2r (ltW bp) (ler_wpM2l (ler0n R 16) c1).
rewrite mulr1 in first.
have pm : 4*b <= E a.
  by apply: (le_trans _ (real_exponential_tangent laws a)); lra.
have step : 4*b*E (-T) <= E (-a).
  apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) pm)).
  rewrite -(real_exponential_add laws) real_exponential_order; lra.
have fill := le_trans (ler_wpM2l (sqr_ge0 s) step) cap0.
have id0 : s^+2*(4*b*E (-T)) = b*(4*(s^+2*E (-T))) by ring.
rewrite id0 (ler_pM2l bp) in fill.
rewrite [leLHS]mulrA; lra.
Qed.

(** Source for [aer_excess_current_allowance]: blueprint eq:ex:rough-height. *)
Theorem aer_excess_current_allowance (u p : R) :
    p <= T -> u <= 2* p*I -> u <= cap*I.
Proof.
move=> pt paid.
apply: (le_trans paid); apply: ler_wpM2r; first exact (ltW ip).
have bound := aer_excess_moment_room.
move: tp; lra.
Qed.

(** Source for [aer_excess_band_power]: blueprint eq:ex:band-spacing. *)
Lemma aer_excess_band_power (B eps : R) :
    1 < B -> eps <= 1 -> pow B eps <= B.
Proof.
move=> b1 ep.
have bp := lt_trans ltr01 b1.
have ln : 0 <= L B by rewrite -real_logarithm_one real_logarithm_order ?ltr01 ?ltW.
rewrite (real_power_positive_base _ bp) -[leRHS](real_exponential_logarithm laws bp)
  real_exponential_order.
exact (ler_piMl ln ep).
Qed.

(** Source for [aer_excess_current_witness]: blueprint
    eq:pk:flux-lower and eq:pk:flux-moments. *)
Theorem aer_excess_current_witness (u p r D H Y : R) :
    I = K -> 2 <= p -> p <= r -> r <= a ->
    u <= 2* p*I -> 3*(I/r) <= D -> 10*H <= D ->
    2*D <= 2*s^+2*Y+(10*H+cost*I) ->
    u <= s^+2*(r^+2*z) /\ z/r <= Y.
Proof.
move=> id0 p2 pr ra paid low edge step.
have pp := lt_le_trans (ltr0n R 2) p2.
have r2 := le_trans p2 pr.
have rp := lt_le_trans pp pr.
have bound : 2* p <= r^+2 by rewrite expr2; exact (ler_pM (ler0n R 2) (ltW pp) r2 pr).
have fee : cost*I <= I/r.
  rewrite mulrC; apply: ler_wpM2l; first exact (ltW ip).
  rewrite (lef_pV2 (exprn_gt0 20 (lt_le_trans ltr01 a1)) rp).
  apply: (le_trans ra); rewrite -[leLHS]expr1.
  exact (ler_weXn2l a1 (isT : (1 <= 20)%N)).
exact (@aer_excess_witness_price R s z r u I D H Y (cost*I) sp id0
  (le_trans paid (ler_wpM2r (ltW ip) bound)) low edge fee step).
Qed.
End ExcessTimeCosts.
