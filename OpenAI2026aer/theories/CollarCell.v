(** OpenAI (2026), Lemma 8.1.
    The choice of the parameter in Theorem 3.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates InwardErrors CollarRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CollarCell.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).

(** Source for [aer_collar_physical]: blueprint in:collar,
    after eq:in:localscalar, and sx:signed, eq:sx:signed:physical.
    The parameter of the rescaled problem includes the height
    as well as the radius of the cell. *)
Lemma aer_collar_physical (B D d t : R) :
  0 < B -> 0 < D -> 0 < d -> 8 * L B <= -L d ->
  t <= D*(-L d) ->
  B*pow d (1/4) <= E (-(1/(8*D)*t)).
Proof.
move=> bp dp d0 small up.
have ep := real_power_strictly_positive (1/4) d0.
rewrite -(real_logarithm_order (mulr_gt0 bp ep) (real_exponential_positive laws _))
  (real_logarithm_product bp ep) (real_power_positive_base _ d0)
  !(real_logarithm_exponential laws).
have pos : 0 < 1/(8*D) by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
have bound := ler_wpM2l (ltW pos) up.
have same : 1/(8*D)*(D*(-L d)) = -L d/8 by field; rewrite gt_eqF.
rewrite same in bound.
by lra.
Qed.

(** Source for [aer_collar_floor]: blueprint in:collar,
    after eq:in:bulksigned. The positive lower bound for
    the density parameter costs at most H divided by r squared. *)
Lemma aer_collar_floor (B J d y : R) :
  0 < B -> 0 < J -> 0 < d -> 0 <= -L d -> L B <= -L d ->
  pow d J <= B*y -> pow d (2*J+4) <= y.
Proof.
move=> bp jp d0 lt small low.
have p := real_power_strictly_positive (2*J+4) d0.
rewrite -(ler_pM2l bp).
apply: (le_trans _ low).
rewrite -(real_logarithm_order (mulr_gt0 bp p) (real_power_strictly_positive _ d0))
  (real_logarithm_product bp p) !(real_power_positive_base _ d0)
  !(real_logarithm_exponential laws).
have one : J+1 <= 2*J+4 by lra.
have le := ler_wpM2r lt one.
rewrite !mulrN lerN2 (mulrDl J 1) mul1r in le.
by lra.
Qed.

Variables (Q : nat) (B J t0 : R).
Local Notation D := (2*J+4).
Local Notation kappa := (1/(8*D)).

(** Source for [aer_collar_cell]: blueprint in:collar,
    eq:in:localscalar to eq:in:bulksigned. Once the constant B
    and the threshold of Theorem 3.1 have been fixed, the same
    choice of the upper bound for d works on every cell. *)
Theorem aer_collar_cell :
  (0 < Q)%N -> 1 <= B -> 0 < J ->
  exists delta, 0 < delta /\ forall d y, 0 < d <= delta -> 0 < y ->
    pow d J <= B*y -> y <= B*d^+2 ->
    let T := -L y in
    [ /\ 1 <= T, B * pow d (1/4) <= (T^+20)^-1,
      pow d (2*J+4) <= y &
      forall x, 0 <= x <= B*pow d (3/2) ->
        let z := Num.max x (pow d (2*J+4)) in
        let t := -L z in
        [ /\ t0 <= t, x <= E (-t) <= x + pow d (2*J+4),
          B * pow d (1/4) <= E (-(kappa*t)) &
          E (-rate Q t) <= (T^+20)^-1 ] ].
Proof.
move=> qp b1 jp.
have bp := lt_le_trans ltr01 b1.
have lp : 0 <= L B by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have tp := addr_gt0 jp ltr01.
have p : (0:R) < 1/4 by rewrite divr_gt0 ?ltr0n.
have [a [a1 signed]] := aer_collar_signed_rate (J+1) qp.
have [b [b0 power]] := aer_collar_power_rate tp (ltW bp) p.
pose s := Num.max (8*L B) (Num.max t0 (Num.max a b)).
exists (E (-s)); split; first exact (real_exponential_positive laws _).
move=> d y /andP[d0 small] yp low high T.
rewrite -(real_logarithm_order d0 (real_exponential_positive laws _))
  (real_logarithm_exponential laws) lerNr /s !ge_max in small.
have /andP[large /andP[th /andP[late last0]]] := small.
have lt := le_trans a1 late.
have pos := le_trans ler01 lt.
have lb : L B <= -L d by apply: le_trans large; rewrite ler_peMl // ler1n.
have /andP[ltT ut] := aer_collar_height_log d0 yp bp lb low high.
have t1 := le_trans lt ltT.
have top := lt_le_trans ltr01 t1.
split=> //.
- exact (power _ _ d0 last0 (andb_true_intro (conj top ut))).
- exact (aer_collar_floor bp jp d0 pos lb low).
move=> x /andP[x0 bound] z t.
have large' : 2*L B <= -L d by apply: le_trans large; apply: (ler_wpM2r lp); rewrite ler_nat.
have [zp /andP[tz zt]] := aer_collar_cell_log d0 jp bp pos large' bound.
split; first exact (le_trans th tz).
- rewrite /t opprK (real_exponential_logarithm laws zp).
  have pos' := real_power_nonnegative d (2*J+4).
  by rewrite /z le_max lexx ge_max lerDl lerDr pos' x0.
- have pd : 0 < D by rewrite addr_gt0 ?mulr_gt0 ?ltr0n.
  exact (aer_collar_physical bp pd d0 large zt).
have relation := le_trans ut (ler_wpM2l (ltW tp) tz).
exact (signed _ _ (le_trans late tz) (andb_true_intro (conj top relation))).
Qed.
End CollarCell.
