(** OpenAI (2026), Proposition 4.3. The total
    displacement of a chain of majority configurations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationMotion.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation j := (@aer_separation_depth R).
Local Notation env := (@aer_separation_envelope R).
Local Notation floorR := (@aer_separation_bottom R).

(** Source for [aer_separation_root]: blueprint
    eq:ct:recursion-parameters. The parameter is t = -log d. *)
Lemma aer_separation_root (t : R) :
  Num.sqrt (E (-t)) = E (-t/2).
Proof.
have eqn : E (-t) = (E (-t/2))^+2.
  rewrite expr2 -(real_exponential_add laws); by congr (E _); field.
by rewrite eqn sqrtr_sqr ger0_norm //; exact (ltW (real_exponential_positive laws _)).
Qed.

(** Source for [aer_separation_motion]: blueprint
    eq:ct:motion-budget. The exponent K covers both the number
    of steps and a fixed polynomial loss at each step. *)
Theorem aer_separation_motion (N J K b t : R) (i : nat) (r : R) :
  0 <= N -> 0 <= J -> 0 <= K -> 1 <= t ->
  16+J*(20*N+7)+2*K <= L t -> (L t)^+201 <= b -> b <= t ->
  (i <= 2*j N t+4)%N -> floorR b t / t^+4 <= r ->
  pow t K * (r*Num.sqrt (env J t i r)) <= E b * Num.sqrt (E (-t)).
Proof.
move=> np jp kp t1 big poly bt idx low.
have [_ rp _ p] := @aer_separation_small R N J K b t i r np jp kp t1 big poly bt idx low.
have l1 : 1 <= L t.
  have : 0 <= J*(20*N+7) by nra.
  by lra.
have bp := le_trans (exprn_ge0 201 (le_trans ler01 l1)) poly.
have ep : 0 <= env J t i r by exact (ltW (real_exponential_positive laws _)).
have ap := mulr_ge0 (real_power_nonnegative t K)
  (mulr_ge0 (ltW rp) (sqrtr_ge0 (env J t i r))).
have cp := mulr_ge0 (ltW (real_exponential_positive laws b)) (sqrtr_ge0 (E (-t))).
rewrite -(ler_sqr ap cp) mulrA [(_ * _ * _)^+2]exprMn [(_ * Num.sqrt _)^+2]exprMn (sqr_sqrtr ep)
  (sqr_sqrtr (ltW (real_exponential_positive laws _))).
apply: (le_trans (ltW p)).
rewrite [E b ^+ 2]expr2 -!(real_exponential_add laws) real_exponential_order.
by rewrite [leLHS]addrC lerD2r lerDr.
Qed.

(** Source for [aer_separation_increments]: blueprint
    eq:ct:motion-budget. The radii and generations may be
    different at each step. *)
Theorem aer_separation_increments (N J K b t : R) (I : finType)
    (i : I -> nat) (r D C : I -> R) :
  0 <= N -> 0 <= J -> 0 <= K -> 1 <= t ->
  16+J*(20*N+7)+2*K <= L t -> (L t)^+201 <= b -> b <= t ->
  (forall a, (i a <= 2*j N t+4)%N) ->
  (forall a, floorR b t / t^+4 <= r a) ->
  (forall a, 0 <= C a) -> \sum_a C a <= pow t K ->
  (forall a, D a <= C a * (r a * Num.sqrt (env J t (i a) (r a)))) ->
  \sum_a D a <= E b * Num.sqrt (E (-t)).
Proof.
move=> np jp kp t1 big poly bt idx low cp sumc step.
pose v := E b * Num.sqrt (E (-t)).
have vp := mulr_ge0 (ltW (real_exponential_positive laws b)) (sqrtr_ge0 (E (-t))).
have tp := real_power_strictly_positive K (lt_le_trans ltr01 t1).
rewrite -(ler_pM2l tp) mulr_sumr.
apply: (le_trans _ (ler_wpM2r vp sumc)).
rewrite mulr_suml; apply: ler_sum=> a _.
apply: (le_trans (ler_wpM2l (ltW tp) (step a))).
rewrite mulrCA.
exact (ler_wpM2l (cp a) (aer_separation_motion np jp kp t1 big poly bt (idx a) (low a))).
Qed.

(** Source for [aer_separation_bottom_support]: blueprint
    eq:ct:bottom-sup. At a bottom node the estimate E^beta <= 1
    already suffices for the support term. *)
Theorem aer_separation_bottom_support (N b t C r beta e v : R) (i : nat) :
  0 <= N -> 0 <= C -> 0 <= r -> 0 < beta -> 0 <= e -> e <= 1 ->
  0 < t -> 10*N*L t <= b -> 2 <= b ->
  (i <= j N t)%N -> 1 <= t -> C <= b ->
  r <= pow t (10*N)*floorR b t ->
  v <= i.+1%:R*E b*Num.sqrt (E (-t)) + C*r*pow e beta ->
  v <= E (6*b) * Num.sqrt (E (-t)).
Proof.
move=> np cp rp bet ep e1 tp nb b2 idx t1 cb thin dist.
have sq := aer_separation_root t.
have eb := real_exponential_positive laws b.
have ee := real_exponential_tangent laws b.
have ii : (i.+1%:R:R) <= 2 * E b.
  have hi : (i%:R:R) <= (j N t)%:R by rewrite ler_nat.
  have bound := (andP (aer_separation_depth_bounds np t1)).2.
  by rewrite -natr1; lra.
have e0 := real_power_monotone ep e1 bet.
rewrite real_power_one_base in e0.
have term := ler_wpM2l (mulr_ge0 cp rp) e0.
rewrite mulr1 in term.
have rv : r <= E (4*b) * Num.sqrt (E (-t)).
  apply: le_trans thin _.
  rewrite sq /floorR (real_power_positive_base _ tp) -!(real_exponential_add laws)
    real_exponential_order; by lra.
have fac : i.+1%:R*E b + C*E (4*b) <= E (6*b).
  have first : i.+1%:R*E b <= E (5*b).
    apply: le_trans (ler_wpM2r (ltW eb) ii) _.
    rewrite -mulrA -(real_exponential_add laws).
    have two : 2 <= E (3*b) by have := real_exponential_tangent laws (3*b); lra.
    apply: le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) two) _.
    rewrite -(real_exponential_add laws) real_exponential_order.
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  have second : C*E (4*b) <= E (5*b).
    have c0 : C <= E b by lra.
    apply: le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) c0) _.
    rewrite -(real_exponential_add laws) real_exponential_order.
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  have bu : b <= 1+b by rewrite lerDr ler01.
  have two : 2 <= E b := le_trans b2 (le_trans bu ee).
  have vv := ler_wpM2r (ltW (real_exponential_positive laws (5*b))) two.
  apply: (le_trans _ (le_trans vv _)); first by rewrite [leRHS]mulr_natl mulr2n; exact (lerD first second).
  rewrite -(real_exponential_add laws) real_exponential_order.
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans dist).
apply: le_trans _ (ler_wpM2r (sqrtr_ge0 _) fac).
rewrite mulrDl -[C*E (4*b) * _]mulrA.
exact (lerD (lexx _) (le_trans term (ler_wpM2l cp rv))).
Qed.
End SeparationMotion.
