(** OpenAI (2026), Lemma 5.2. Payment of both horizontal errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates GaussianBalance ScaledVariation
  SeparationChartScales ExcessErrorRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessHorizontalPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).

Variables (m n : nat) (curved : bool) (k kappa p h l T A D F : R).
Local Notation gamma := (if curved then p+h else 0).
Local Notation d := (A*(k*(4* p))).
Local Notation B := (A*(k*4)).
Local Notation C := (@aer_gaussian_error_constant R m n k B).
Local Notation J := (@aer_gaussian_transition_constant R n).
Local Notation eta := (E (-(2*F))).
Local Notation tail := ((5*2^+m)*E (-(T^+2/8))).

(** Source for [aer_excess_horizontal_price]: blueprint eq:ex:bank.
    The room estimate for the differentiated test uses
    the inherited radius. The cutoff derivative is paid
    at twice the Gaussian radius. *)
Theorem aer_excess_horizontal_price :
    0 <= k -> (curved = false -> k = 0) -> 0 < kappa ->
    0 < l -> l <= p -> 0 <= h ->
    (curved = false /\ k=0) \/ p+h <= E (-(kappa*T)) ->
    1 <= A -> 0 <= D -> 0 < T -> 8 <= F -> L T <= F -> F^+4 <= T ->
    kappa^-1 <= F -> 16*k <= kappa*T -> 8*C <= F -> 4*(C+J*D)*(5*2^+m) <= F ->
    [ /\ 0 <= B, d <= B* p,
      gamma = p+h \/ [ /\ curved = false, d = 0 & gamma = 0 ],
      0 <= C*gamma /\ 0 <= J &
      C*gamma*(1+T^+2) <= eta/4 /\ (C*gamma+J*D)*tail <= eta/4*E (-T) ].
Proof.
move=> kn flat kp lp pl hn small a1 dn tp fp high up low wide cheap far.
have cap : 16*k*E (-(kappa*T)) <= 1.
  rewrite real_exponential_negative_inverse ler_pdivrMr ?(real_exponential_positive laws) //
    mul1r.
  by have := real_exponential_tangent laws (kappa*T); lra.
have [gn gp _ _ [db scale _]] := @aer_separation_chart_scales R curved k kappa
  p h l T A kn flat lp pl hn cap small.
have bn := mulr_ge0 (le_trans ler01 a1) (mulr_ge0 kn (ler0n R 4)).
have cn : 0 <= C.
  have xn : 0 <= @aer_variation_constant R m k.
    by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
  have pos0 := addr_ge0 (mulr_ge0 (ler0n R 6) (ler0n R n)) (ler0n R 18).
  exact (addr_ge0 (addr_ge0 (mulr_ge0 pos0 bn) (mulr_ge0 (ler0n R 4) kn))
    (mulr_ge0 (ler0n R 2) xn)).
have jn : 0 <= J by rewrite /aer_gaussian_transition_constant addr_ge0 ?mulr_ge0 ?ler0n.
have g1 : gamma <= 1.
  apply: (le_trans gp).
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order
    oppr_le0 (ltW (mulr_gt0 kp tp)).
have bulk := @aer_excess_geometric_rate R T F tp fp high up kappa C gamma
  kp low cn cheap gn gp.
have le := ler_piMr cn g1.
have bounded := le_trans (ler_wpM2r (mulr_ge0 (ler0n R 5)
    (exprn_ge0 m (ler0n R 2))) (ler_wpM2l (ler0n R 4) (lerD le (lexx (J*D))))) far.
have decay := @aer_excess_edge_rate R T F tp fp up m (C*gamma+J*D) bounded.
by split=> //; exact (conj (mulr_ge0 cn gn) jn).
Qed.
End ExcessHorizontalPrice.
