(** OpenAI (2026), Proposition 4.3. The bottom
    height threshold in the physical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope SeparationAllowance
  SeparationMotion ContactParameters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationBottomScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation j := (@aer_separation_depth R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation tol := (@aer_separation_tolerance R).
Variables (N T b a r : R) (i : nat).
Local Notation w := (E (b+L a) * Num.sqrt (E (-T))).
Local Notation cutoff := (a*(E (6*b) * Num.sqrt (E (-T)))).

(** Source for [aer_separation_extra_steps]: blueprint
    eq:ct:bottom-sup. Two further comparisons suffice at
    the terminal generation. They are allowed by increasing
    the depth parameter in the numerical estimate by one. *)
Lemma aer_separation_extra_steps :
  0 <= N -> 1 <= T -> 2 <= L T -> (i <= j N T)%N ->
  (i.+2 <= j (N+1) T)%N.
Proof.
move=> np t1 x2 idx.
have top := (andP (aer_separation_depth_bounds np t1)).2.
have down := (andP (aer_separation_depth_bounds (addr_ge0 np ler01) t1)).1.
have high : (i%:R:R) <= (j N T)%:R by rewrite ler_nat.
rewrite -(ler_nat R) -[i.+2%:R]natr1 -[i.+1%:R]natr1.
by rewrite [10*(N+1)]mulrDr mulr1 mulrDl in down; lra.
Qed.

(** Source for [aer_separation_bottom_scale]: blueprint
    eq:ct:bottom-sup. The last local estimate can use the
    crude bound one for the positive power of the energy. *)
Theorem aer_separation_bottom_scale (C v : R) :
  0 < a -> 0 <= N -> 0 <= C -> 0 <= r ->
  1 <= T -> 2 <= L T -> 10*(N+1)*L T <= b -> 2 <= b ->
  (i <= j N T)%N -> C <= b -> r <= pow T (10*N)*rb b T ->
  v <= i.+3%:R*w+C*(a*r) -> v <= cutoff.
Proof.
move=> ap np cp rn t1 x2 high b2 idx cb thin dist.
have tp := lt_le_trans ltr01 t1.
have rbp : 0 <= rb b T by exact: ltW (real_exponential_positive laws _).
have thick := le_trans thin (ler_wpM2r rbp
  (@aer_contact_power_le R T (10*N) (10*(N+1)) t1 (ltac:(by lra)))).
have steps := aer_separation_extra_steps np t1 x2 idx.
have cap := @aer_separation_bottom_support R (N+1) b T C r 1 1
  (i.+3%:R*E b * Num.sqrt (E (-T))+C*r*pow 1 1) i.+2 (addr_ge0 np ler01)
  cp rn ltr01 ler01 (lexx _) tp high b2 steps t1 cb thick (lexx _).
apply: (le_trans dist); apply: le_trans (ler_wpM2l (ltW ap) cap).
rewrite (real_exponential_add laws) (real_exponential_logarithm laws ap)
  real_power_one_base le_eqVlt.
by apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_separation_bottom_tolerance]: blueprint
    eq:ct:motion-budget. The tolerance plus the distance
    of the list from the initial list stays within the
    height threshold on every small node. *)
Lemma aer_separation_bottom_tolerance (C : R) :
  0 < a -> 0 <= N -> 0 <= C -> 0 <= r ->
  1 <= T -> 2 <= L T -> 10*(N+1)*L T <= b -> 2 <= b ->
  (i <= j N T)%N -> C <= T^+2 -> r <= pow T (10*N)*rb b T ->
  tol C (b+L a) T + i.+2%:R*w <= cutoff.
Proof.
move=> ap np cp rn t1 x2 high b2 idx ct thin.
have tp := lt_le_trans ltr01 t1.
have wn := mulr_ge0 (ltW (real_exponential_positive laws (b+L a))) (sqrtr_ge0 (E (-T))).
apply: (@aer_separation_bottom_scale 0 _ ap np (lexx 0) rn t1 x2 high b2 idx
  (le_trans (ler0n R 2) b2) thin).
have eqn : i.+3%:R*w = w+i.+2%:R*w by rewrite -[i.+3%:R]natr1; ring.
rewrite mul0r addr0 eqn lerD2r.
by rewrite /tol mulrA ler_pdivrMr ?exprn_gt0 // mulrC; exact (ler_wpM2l wn ct).
Qed.
End SeparationBottomScale.
