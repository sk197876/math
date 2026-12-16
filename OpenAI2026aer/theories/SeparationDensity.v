(** OpenAI (2026), Proposition 4.3. A common bound for the
    masses along a chain to a Gaussian cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope ContactTopDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationDensity.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (m : nat) (N J T C : R).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation A := (T^+4).
Hypotheses (t1 : 1 <= T) (cn : 0 <= C) (gain : 4*N* m%:R+1 <= J).
Let tp := lt_le_trans ltr01 t1.

(** Source for [aer_separation_volume]: blueprint
    eq:ct:cell-density. A fixed power of T in the volume
    comparison is paid for by one increase of the index. *)
Lemma aer_separation_volume i u :
  4* m%:R+1 <= J -> 0 < u ->
  C*(A*u)^+m*env i u <= C*u^+m*env i.+1 u.
Proof.
move=> growth up.
have h : 4*1* m%:R+1 <= J by rewrite mulr1.
have price := @aer_contact_envelope_gain R J T t1 m 1 h i u.
have eqn : pow T (4*1) = A.
  rewrite mulr1 (real_power_positive_base _ tp).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
rewrite eqn in price.
have an := exprn_ge0 m (exprn_ge0 4 (ltW tp)).
have ep := ltW (@aer_contact_envelope_positive R J T i u).
have le := le_trans (ler_wpM2r ep (ler_peMl an t1)) price.
rewrite exprMn.
have eq : C*(A^+m*u^+m)*env i u = (C*u^+m)*(A^+m*env i u) by ring.
rewrite eq.
exact (ler_wpM2l (mulr_ge0 cn (exprn_ge0 m (ltW up))) le).
Qed.

(** Source for [aer_separation_large_scale]: blueprint
    eq:ct:cell-density. Above the largest scale in the
    stopping tests use the node mass alone. *)
Lemma aer_separation_large_scale i (u r : R) :
  0 < u -> u <= r -> r/pow T (4*N) <= A*u ->
  C*r^+m*env i r <= C*(A*u)^+m*env i.+1 u.
Proof.
move=> up ur high.
have rp := lt_le_trans up ur.
have pp := real_power_strictly_positive (4*N) tp.
rewrite ler_pdivrMr // in high.
have cmp := lerXn2r m (ltW rp) (le_trans (ltW rp) high) high.
rewrite exprMn in cmp.
have ep := ltW (@aer_contact_envelope_positive R J T i r).
have le := le_trans (@aer_contact_envelope_gain R J T t1 m N gain i r)
  (@aer_contact_envelope_antitone R J T t1 i.+1 u r up ur).
have price := le_trans (ler_wpM2r ep (ler_peMl (exprn_ge0 m (ltW pp)) t1)) le.
apply: (le_trans (ler_wpM2r ep (ler_wpM2l cn cmp))).
rewrite [C * (_ * _)]mulrA -[(_ * _ * _) * _]mulrA.
exact (ler_wpM2l (mulr_ge0 cn (exprn_ge0 m (mulr_ge0 (exprn_ge0 4 (ltW tp))
  (ltW up)))) price).
Qed.

(** Source for [aer_separation_cell_density]: blueprint
    eq:ct:cell-density, eq:ct:motion-budget. The positive
    constant a gives the Gaussian lower bound on its own
    ball. Both cases give the same bound on the cell. *)
Theorem aer_separation_cell_density i (u r s a B M : R) (F : R -> R) :
  4* m%:R+1 <= J -> 0 < u -> u <= r -> s <= A*u ->
  0 < a -> 2^+m*2 <= a*C ->
  M <= C*r^+m*env i r ->
  a*B <= (A*u)^+m * F (A*u) -> B <= M ->
  (forall v, s <= v <= r/pow T (4*N) -> F v <= 2^+m*(2*env i.+1 v)) ->
  B <= C*u^+m*env i.+2 u.
Proof.
move=> growth up ur sa ap scale total lower bm upper.
apply: (le_trans _ (aer_separation_volume i.+1 growth up)).
case: (leP (A*u) (r/pow T (4*N)))=> high.
- have le := upper _ (introT andP (conj sa high)).
  have comp := @aer_contact_envelope_antitone R J T t1 i.+1 u (A*u) up
    (ler_peMl (ltW up) (exprn_ege1 4 t1)).
  have ep := ltW (@aer_contact_envelope_positive R J T i.+1 (A*u)).
  have coeff := ler_pM (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ler0n R 2)) ep scale comp.
  rewrite -[2^+m*2*_]mulrA in coeff.
  rewrite -(ler_pM2l ap).
  apply: (le_trans (le_trans lower (ler_wpM2l
    (exprn_ge0 m (mulr_ge0 (exprn_ge0 4 (ltW tp)) (ltW up))) (le_trans le coeff)))).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
exact (le_trans (le_trans bm total) (aer_separation_large_scale i up ur (ltW high))).
Qed.
End SeparationDensity.
