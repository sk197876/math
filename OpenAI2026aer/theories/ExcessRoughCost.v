(** OpenAI (2026), Section 5.4. The small parameter for the height range. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessRoughCost.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation adj := (@aer_excess_adjusted R).
Variables (T F a g beta : R).
Local Notation d := (E (-adj a)).
Local Notation z := (E (-(g*a))).
Hypotheses (tp : 0 < T) (logT : L T <= F/2) (fp : 256 <= F)
  (low : F^+2 <= a) (high : a <= T)
  (gp : 0 < g) (g1 : 4*g <= 1) (gb : 4*g <= beta) (big : 20 <= g*F).

(** Source for [aer_excess_rough_cost]: blueprint eq:ex:rough-height.
    Sixteen powers of T absorb the costs of matching
    and of merging the initial wells. *)
Theorem aer_excess_rough_cost (C : R) :
    0 <= C -> 4*C <= F ->
    4*C*T^+16*pow d beta <= z /\ 4*C*T^+16*Num.sqrt (E (-a)) <= z.
Proof.
move=> cn cf.
have [first half bound _ _] := @aer_excess_adjusted_room R T F a tp logT fp low high.
have pos := lt_le_trans (ltr0n R 256) fp.
have ap := lt_le_trans pos first.
have rate : 20*F <= g*a.
  apply: (le_trans (ler_wpM2r (ltW pos) big)).
  by rewrite -mulrA -expr2; exact (ler_wpM2l (ltW gp) low).
have allow : 4*C*T^+16 <= E F*E (16*L T).
  rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
  by apply: ler_wpM2r; first exact (exprn_ge0 _ (ltW tp));
    have := real_exponential_tangent laws F; lra.
have step t (le : 2*(g*a) <= t) : 4*C*T^+16*E (-t) <= z.
  apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) allow)).
  by rewrite -!(real_exponential_add laws) real_exponential_order; move: logT; lra.
split.
- have eqn : pow d beta = E (-(beta*adj a)).
    by rewrite (real_power_positive_base _ (real_exponential_positive laws _))
      (real_logarithm_exponential laws) mulrN.
  rewrite eqn; apply: step.
  have hit := ler_wpM2r (ltW ap) gb.
  have bn := le_trans (mulr_ge0 (ler0n R 4) (ltW gp)) gb.
  have edge := ler_wpM2l bn (andP half).1.
  by rewrite mulrA in edge; rewrite -mulrA in hit; lra.
have eqn : Num.sqrt (E (-a)) = E (-(a/2)).
  have id0 : E (-a) = E (-(a/2))^+2 by rewrite expr2 -(real_exponential_add laws);
    congr (E _); field.
  by rewrite id0 sqrtr_sqr (gtr0_norm (real_exponential_positive laws _)).
rewrite eqn; apply: step.
by have := ler_wpM2r (ltW ap) g1; rewrite -mulrA mul1r; lra.
Qed.

(** Source for [aer_excess_rough_height]: blueprint eq:ex:rough-height.
    The same bound holds at the preceding scales between
    one half of the threshold radius and the threshold. *)
Theorem aer_excess_rough_height (C s s1 h r w : R) :
    0 <= C -> 4*C <= F -> 0 < s -> s/2 <= s1 ->
    h <= C*T^+16 -> r <= C*T^+16 ->
    w <= h*s*pow d beta+r*Num.sqrt (s^+2*E (-a)) ->
    w <= z*s1.
Proof.
move=> cn cf sp short small cov sum0.
have [left right] := aer_excess_rough_cost cn cf.
have pn : 0 <= pow d beta by rewrite (real_power_positive_base _
  (real_exponential_positive laws _)); exact (ltW (real_exponential_positive laws _)).
rewrite (@sqrtrM R _ _ (sqr_ge0 s)) sqrtr_sqr (gtr0_norm sp) in sum0.
apply: (le_trans sum0); apply: (le_trans _ (ler_wpM2l
  (ltW (real_exponential_positive laws _)) short)).
have first := ler_wpM2r pn small.
have next := ler_wpM2r (sqrtr_ge0 (E (-a))) cov.
rewrite -!mulrA in left right first next.
rewrite [h*s*_]mulrAC [r*(s*_)]mulrCA [s*(_*_)]mulrC [z*(s/2)]mulrCA.
rewrite -mulrDl [s*(z/2)]mulrC.
by apply: (ler_wpM2r (ltW sp)); lra.
Qed.
End ExcessRoughCost.
