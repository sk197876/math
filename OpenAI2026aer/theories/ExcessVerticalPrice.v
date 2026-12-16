(** OpenAI (2026), Section 5.4. The price of the vertical errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted
  ScaledVariation NormalCoordinateFrame NormalErrorFactor ExcessChartCost
  ExcessGeometricTotal ExcessIntegralError ExcessMomentRate ExcessMomentPrice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessVerticalPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variables (m n : nat) (k C : R).
Local Notation c := (@aer_variation_constant R m k).
Local Notation frame := (@aer_normal_frame_constant R).
Local Notation J := (fun a => @aer_normal_constant R m n a k).
Local Notation K := (@aer_excess_geometric_constant R n).
Local Notation H := (17+12*n%:R+m%:R : R).

(** Source for [aer_excess_vertical_budget]: blueprint
    eq:st:gamma and eq:ex:moment-derivative. Fix this
    constant before choosing the threshold. *)
Definition aer_excess_vertical_budget (b : R) :=
  1 <= b /\ forall l p h r w, 0 < l -> l <= p -> 0 <= r <= h ->
    frame w * l <= frame k* p ->
    let d := C*(k*(4* p)) in
    let B := b*(p+h) in
    [ /\ 0 <= d <= B, c*(l+r) <= B, 8*frame w * l <= B,
      4*d+2*k*r <= B & J (frame w) * l <= B ].

(** Source for [aer_excess_vertical_budget_exists]: blueprint eq:st:gamma. *)
Theorem aer_excess_vertical_budget_exists :
    0 <= k -> 1 <= C -> exists b, aer_excess_vertical_budget b.
Proof. exact (@aer_excess_chart_cost R m n k C). Qed.

Variables (T F a g A kappa b p h : R) (curved : bool) (q : nat).
Local Notation B := (b*(if curved then p+h else 0)).
Local Notation d := (E (-(g*a))).
Local Notation e := ((a^+20)^-1).
Local Notation error := (10*q%:R*(4*e^+2)).
Local Notation cheap := ((a^+23)^-1).
Local Notation M := (E (g*a/2)).
Hypotheses (tp : 0 < T) (logT : L T <= F/2) (large : 256 <= F)
  (lo : F^+2 <= a) (hi : a <= T) (gp : 0 < g) (gk : 2*g <= kappa)
  (big : 46 <= g*F) (b1 : 1 <= b) (paid : K*b <= g*F) (many : 40*q%:R <= F)
  (small : 0 <= p+h) (tiny : curved = true -> p+h <= E (-(kappa*T))).

(** Source for [aer_excess_vertical_price]: blueprint
    eq:ex:moment-derivative and eq:ex:rough-height. *)
Theorem aer_excess_vertical_price :
    [ /\ 0 <= B <= 1, K*B <= d, e <= 1/2, error <= cheap & 1 <= M ].
Proof.
have [first _ _ _ _] := @aer_excess_adjusted_room R T F a tp logT large lo hi.
have fp := lt_le_trans (ltr0n R 256) large.
have a2 := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 256) (le_trans large first).
have a1 := le_trans (ler1n R 2) a2.
have ap := lt_le_trans ltr01 a1.
have k1 : 1 <= K by rewrite /K /aer_excess_geometric_constant;
  have := ler0n R n; lra.
have bn : 0 <= B.
  apply: (mulr_ge0 (le_trans ler01 b1)); by case: curved tiny=> //.
have fee : K*B <= d.
  rewrite mulrA.
  case: (boolP curved)=> on; last by rewrite mulr0 ltW //; exact (real_exponential_positive laws _).
  have pos := mulr_ge0 (le_trans ler01 k1) (le_trans ler01 b1).
  have bound : K*b <= E (g*T).
    apply: (le_trans paid).
    have step := ler_wpM2l (ltW gp) (le_trans first hi).
    by have := real_exponential_tangent laws (g*T); lra.
  apply: (le_trans (ler_pM pos small bound (tiny on))).
  rewrite -(real_exponential_add laws) real_exponential_order.
  have le := ler_wpM2r (ltW tp) gk.
  by have := ler_wpM2l (ltW gp) hi; rewrite -mulrA in le; lra.
have cheap0 : B <= 1.
  apply: (le_trans (le_trans (ler_peMl bn k1) fee)).
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order
    oppr_le0 (mulr_ge0 (ltW gp) (ltW ap)).
split=> //; first by rewrite bn cheap0.
- have le := ler_weXn2l a1 (isT : (1 <= 20)%N).
  by rewrite mul1r (lef_pV2 (exprn_gt0 20 ap) (ltr0n R 2)); rewrite expr1 in le;
    exact (le_trans a2 le).
- have le := ler_weXn2l a1 (isT : (1 <= 17)%N).
  rewrite expr1 in le.
  have id0 : error = 40*q%:R*(a^+40)^-1 by rewrite expr2 -invfM -exprD; ring.
  rewrite id0; apply: (le_trans (ler_wpM2r
    (ltac:(by rewrite invr_ge0 exprn_ge0 ?ltW) : 0 <= (a^+40)^-1)
    (le_trans many (le_trans first le)))).
  by rewrite [a^+40](@exprD _ a 17 23) invfM mulrA divff
    ?mul1r ?lt0r_neq0 ?exprn_gt0.
by rewrite -[leLHS](real_exponential_zero laws) real_exponential_order
  (divr_ge0 (mulr_ge0 (ltW gp) (ltW ap)) (ler0n R 2)).
Qed.

Variables (I U E0 D G Y X : R).

(** Source for [aer_excess_vertical_error]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    The same argument applies before the threshold,
    with I replaced by the corresponding reference value. *)
Theorem aer_excess_vertical_error :
    H*A <= F -> 0 <= I -> U <= M*I ->
    [ /\ 1 <= A, E0 <= (2+a^+2)*(A*I), D <= A*I,
      G <= cheap*(A*I) & Y <= cheap*(A*I) /\ X <= cheap*(A*I) ] ->
    @aer_excess_height_error R m n B d error U E0 D G Y X <= e*I.
Proof.
move=> cap ip cost bounds.
have [first _ _ _ _] := @aer_excess_adjusted_room R T F a tp logT large lo hi.
have a1 := le_trans (ler1n R 256) (le_trans large first).
have half : F^+2/2 <= a by have := sqr_ge0 F; move: lo; lra.
have le : 2*23 <= g*F by move: big; lra.
have [mn en e1 eqn] := @aer_excess_moment_allowance R T F a g 23
  (le_trans (ler0n R 256) large) logT a1 half hi gp le.
have [/andP[bn _] kb _ ce _] := aer_excess_vertical_price.
have cn := mulr_ge0 (mulr_ge0 (ler0n R 10) (ler0n R q)) (mulr_ge0 (ler0n R 4) (sqr_ge0 e)).
exact (@aer_excess_moment_price R m n 20 a g I A B d error U E0 D G Y X
  a1 (le_trans cap first) mn en e1 eqn ip bn (ltW (real_exponential_positive laws _))
  cn kb (lexx _) ce cost bounds).
Qed.
End ExcessVerticalPrice.
