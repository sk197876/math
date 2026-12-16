(** OpenAI (2026), Proposition 4.3. Cost of both Gaussian error
    terms at one scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  NearHitDecay.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (T C J D gamma N k : R).
Local Notation e := (pow T (-N)).
Local Notation A := (C+J*D).

(** Source for [aer_near_hit_price]: blueprint eq:ct:nearhit-bank.
    U and V are the two quadratic moments of the control
    measure, against the cut-off and against the bound for
    its spatial derivative respectively. *)
Theorem aer_near_hit_price (U V G M d h : R) :
  1 <= T -> 402 <= L T -> 0 <= C -> 32*C <= L T ->
  0 < k -> (2+N+1)/k <= L T -> 0 <= gamma -> gamma <= E (-(k*T)) ->
  0 <= J -> 0 <= G -> 0 <= M -> 0 <= d -> 0 <= h ->
  U <= (1+T^+2)*G + h*M -> V <= D*E T*h*M ->
  A*E T*h*M <= e/16*d ->
  C*gamma*U + J*V <= e/4*(G+d).
Proof.
move=> t1 big cn at' kp high gn small jn gp mp dp hp bulk edge tail.
have core := @aer_near_hit_geometric R T C N k gamma t1 big cn at' kp high gn small.
have tp := lt_le_trans ltr01 t1.
have ge : gamma <= E T.
  apply: (le_trans small); rewrite real_exponential_order.
  by apply: (le_trans _ (ltW tp)); rewrite oppr_le0 mulr_ge0 ?ltW.
have cut := ler_wpM2r (mulr_ge0 hp mp) (ler_wpM2l cn ge).
have en := real_power_nonnegative T (-N).
apply: (le_trans (lerD (ler_wpM2l (mulr_ge0 cn gn) bulk) (ler_wpM2l jn edge))).
rewrite mulrDr [C*gamma*(_*_)]mulrA -addrA.
apply: (le_trans (lerD (ler_wpM2r gp core)
  (lerD cut (lexx (J*(D*E T*h*M)))))).
have eqn : C*E T*(h*M)+J*(D*E T*h*M) = A*E T*h*M by ring.
rewrite eqn.
apply: (le_trans (lerD (lexx _) tail)).
rewrite -mulrDr.
by apply: (ler_wpM2r (addr_ge0 gp dp)); lra.
Qed.
End NearHitPrice.
