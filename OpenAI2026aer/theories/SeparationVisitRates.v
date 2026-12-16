(** OpenAI (2026), Proposition 4.3. The lower bound
    on the parameter in the large ball argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationPrice NearHitRates SeparationChild.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationVisitRates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable n : nat.
Local Notation cc := (@aer_child_constant R n 20).
Local Notation c := (@aer_far_coefficient R).

(** Source for [aer_separation_visit_rates]: blueprint
    eq:ct:node-conclusion, eq:ct:nearhit-scalar and
    eq:ct:nearhit-bank. First fix the constants of
    the comparison on the chart and the estimate at
    small radii. Then take the logarithm of T large
    enough for all the comparisons. *)
Theorem aer_separation_visit_rates (H D N J A C Cg k J0 D0 Z : R) :
  exists H0 : R, 2 <= H0 /\
  forall T : R, let eta := A*E (-((L T)^+3)) in
    H0 <= L T -> (L T)^+201 <= T ->
    [ /\ [ /\ 402 <= L T, H <= L T, 16+J*(20*N+7)+2*2 <= L T & N+1 <= L T ],
      [ /\ 32*Cg <= L T, (2+N+1)/k <= L T, 16*((Cg+J0*D0)*Z*5) <= L T,
        16*(1*Z*5) <= L T & 16*((1+(C+3))*Z*5) <= L T ],
      [ /\ D <= T, 4*(2+n%:R+1+1) <= T, 2*(2*(2+16^+n)+(C+3)) <= T &
        40 <= T ],
      0 <= c T <= 1 &
      eta <= pow T (-N) /\ cc*eta <= pow T (-N)/16 ].
Proof.
pose v := (Num.max (402)
    (Num.max (H)
    (Num.max (16+J*(20*N+7)+2*2)
    (Num.max (N+1)
    (Num.max (32*Cg)
    (Num.max ((2+N+1)/k)
    (Num.max (16*((Cg+J0*D0)*Z*5))
    (Num.max (16*(1*Z*5))
    (Num.max (16*((1+(C+3))*Z*5))
    (Num.max (16*A)
    (Num.max (16*(cc*A))
    (Num.max (D)
    (Num.max (4*(2+n%:R+1+1))
    (2*(2*(2+16^+n)+(C+3)))))))))))))))).
exists v; split; first by rewrite /v le_max ler_nat.
move=> T eta big poly.
rewrite /v !ge_max in big.
have /andP[x /andP[hh /andP[size /andP[large /andP[cg /andP[price /andP[err /andP[tail /andP[wide /andP[low /andP[child /andP[dn /andP[dt coeff]]]]]]]]]]]]] := big.
have x2 : 2 <= L T by lra.
have x1 : 1 <= L T by lra.
have lt := le_trans (ler_eXnr (ltac:(by []) : (0 < 201)%N) x1) poly.
have t1 := le_trans x1 lt.
have [_ /andP[cn ch] _] := @aer_near_hit_range_size R T x2 poly.
split; first by split.
- by split.
- by split; [exact (le_trans dn lt) | exact (le_trans dt lt) |
    exact (le_trans coeff lt) | lra].
- by rewrite cn /=; apply: (le_trans ch); rewrite ler_pdivrMr // mul1r ler1n.
split.
- apply: (le_trans (@aer_separation_small_price R T N A t1 x1 large low)).
  rewrite ler_pdivrMr //; apply: ler_peMr; first exact: real_power_nonnegative.
  by rewrite ler1n.
by rewrite /eta mulrA; exact (@aer_separation_small_price R T N (cc*A)
  t1 x1 large child).
Qed.
End SeparationVisitRates.
