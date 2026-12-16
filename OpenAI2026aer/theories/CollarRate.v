(** OpenAI (2026), Lemma 8.1.
    The local rate and the logarithmic error in the bulk. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates InwardErrors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CollarRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).

(** Source for [aer_collar_signed_rate]: blueprint in:collar,
    after eq:in:bulksigned, and sx:new-rate, (3.2). The comparison
    is uniform over the cells of the cover. *)
Theorem aer_collar_signed_rate (Q : nat) (D : R) :
  (0 < Q)%N -> exists b, 1 <= b /\ forall t T, b <= t ->
    0 < T <= D*t -> E (- rate Q t) <= (T^+20)^-1.
Proof.
move=> qp.
have eps : 0 < (1/40:R) by rewrite divr_gt0 ?ltr0n.
have [a [_ large]] := aer_signed_rate_growth qp (@ltr01 R) eps.
exists (Num.max 1 (Num.max D a)); split; first by rewrite le_max lexx.
move=> t T; rewrite !ge_max=> /andP[t1 /andP[dt at0]] /andP[tp up].
have t0 := lt_le_trans ltr01 t1.
have ll : 0 <= L t by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have low := (large _ at0).1; rewrite real_power_one_exponent // in low.
have pair := le_trans up (ler_wpM2r (ltW t0) dt).
have h : L T <= L (t*t) by rewrite real_logarithm_order ?mulr_gt0.
rewrite real_logarithm_product // in h.
have bound : 20%:R*L T <= rate Q t by lra.
rewrite -[T in (T^+20)](real_exponential_logarithm laws tp)
  -(real_exponential_natural_multiple 20) -real_exponential_negative_inverse.
by rewrite real_exponential_order lerN2.
Qed.

(** Source for [aer_collar_power_rate]: blueprint in:collar,
    after eq:in:thinmass. Absorb the power error of the thin
    part into the logarithmic error in the signed estimate. *)
Lemma aer_collar_power_rate (D M alpha : R) :
  0 < D -> 0 <= M -> 0 < alpha ->
  exists b, 1 <= b /\ forall d T, 0 < d -> b <= -L d ->
    0 < T <= D*(-L d) -> M * pow d alpha <= (T^+20)^-1.
Proof.
move=> dp m0 ap.
have [b [b1 tail]] := aer_exponential_tail 20 (mulr_ge0 m0 (exprn_ge0 20 (ltW dp))) ap.
exists b; split=> // d T d0 late /andP[tp up].
have lt := tail _ late.
have p : 0 < -L d := lt_le_trans ltr01 (le_trans b1 late).
have wp := mulr_ge0 m0 (real_power_nonnegative d alpha).
rewrite -[leRHS]mul1r ler_pdivlMr ?exprn_gt0 //.
apply: (le_trans (ler_wpM2l wp (lerXn2r 20 (ltW tp)
  (ltW (mulr_gt0 dp p)) up))).
rewrite exprMn (real_power_positive_base _ d0).
rewrite mulrN opprK in lt.
by rewrite -mulrA (mulrCA (E _) (D^+20)); rewrite -mulrA in lt.
Qed.
(** Source for [aer_collar_height_log]: blueprint in:new-variables,
    eq:in:smallness. The variable y denotes H divided by r squared. *)
Lemma aer_collar_height_log (d y J B : R) :
  0 < d -> 0 < y -> 0 < B -> L B <= -L d ->
  pow d J <= B*y -> y <= B*d^+2 ->
  -L d <= -L y <= (J+1)*(-L d).
Proof.
move=> dp yp bp small low high.
have p := real_power_strictly_positive J dp.
have u : L (pow d J) <= L (B*y) by rewrite real_logarithm_order ?mulr_gt0.
have v : L y <= L (B*d^+2) by rewrite real_logarithm_order ?mulr_gt0 ?exprn_gt0.
rewrite real_logarithm_product // (real_power_positive_base _ dp)
  (real_logarithm_exponential laws) in u.
rewrite expr2 !real_logarithm_product ?mulr_gt0 // in v.
rewrite mulrDl mul1r mulrN.
by apply/andP; split; lra.
Qed.

(** Source for [aer_collar_cell_log]: blueprint in:collar,
    after eq:in:localscalar. Use beta equal to one eighth.
    The local mass bound has exponent 3/2 and the floor has
    exponent 2J+4. *)
Lemma aer_collar_cell_log (d x J B : R) :
  0 < d -> 0 < J -> 0 < B -> 0 <= -L d ->
  2*L B <= -L d -> x <= B*pow d (3/2) ->
  let y := Num.max x (pow d (2*J+4)) in
  0 < y /\ -L d <= -L y <= (2*J+4)*(-L d).
Proof.
move=> dp jp bp small large upper y.
have p := real_power_strictly_positive (2*J+4) dp.
have lower : pow d (2*J+4) <= y by rewrite /y le_max lexx orbT.
have yp := lt_le_trans p lower.
split=> //.
have low : L (pow d (2*J+4)) <= L y by rewrite real_logarithm_order.
rewrite (real_power_positive_base _ dp) (real_logarithm_exponential laws) in low.
apply/andP; split; last by rewrite mulrN lerN2.
rewrite lerN2 real_logarithm_order // /y ge_max; apply/andP; split.
- apply: (le_trans upper).
  have h3 := real_power_strictly_positive (3/2) dp.
  rewrite -(real_logarithm_order (mulr_gt0 bp h3) dp)
    (real_logarithm_product bp h3) (real_power_positive_base _ dp)
    (real_logarithm_exponential laws).
  by lra.
rewrite -(real_logarithm_order p dp) (real_power_positive_base _ dp)
  (real_logarithm_exponential laws).
have one : (1:R) <= 2*J+4 by lra.
have le := ler_wpM2r small one.
by rewrite !mulrN mul1r lerN2 in le.
Qed.
End CollarRate.
