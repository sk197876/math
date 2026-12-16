(** OpenAI (2026), Lemma 8.1.
    The two estimates with a common constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates InwardErrors CollarRate CollarCell.

From OpenAI2026aer Require Import CollarBulk CollarAbsorption CollarTotal
  ThinError ScaleError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CollarConclusion.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (Q : nat) (B J t0 : R).
Local Notation kappa := (1/(8*(2*J+4))).
Local Notation h d := (pow d (1/4)).
Local Notation hd d := (pow d (3/2)).

(** Source for [aer_bulk_cells]: blueprint in:collar,
    eq:in:localscalar and eq:in:bulksigned. Each local test
    has a signed estimate for every admissible parameter.
    The tilt and the reference term have separate sums. *)
Definition aer_bulk_cells (d r E0 G C A0 : R) :=
  exists (n : nat) (A P Z W x gamma : 'I_n -> R),
    A0 = \sum_(i < n) A i /\
    (forall i, 0 <= W i) /\
    (forall i, 0 <= x i <= B*hd d) /\
    (forall i, gamma i <= B*h d) /\
    (forall i t, t0 <= t -> x i <= E (-t) -> gamma i <= E (-(kappa*t)) ->
      2*A i <= P i + C*Z i + E (-rate Q t)*(W i*E (-t))) /\
    (\sum_(i < n) P i) <= E0 /\ (\sum_(i < n) Z i) <= G /\
    (\sum_(i < n) W i*x i) <= C*(E0+G) /\
    (\sum_(i < n) W i) <= C*r^+2.

Variables C L0 : R.
Local Notation K := (aer_collar_constant C).
Hypotheses (qp : (0 < Q)%N) (b1 : 1 <= B) (jp : 0 < J)
  (c1 : 1 <= C) (lp : 0 <= L0) (large : L0*(1+C) <= B).

(** Source for [aer_collar_conclusion]: blueprint in:collar,
    eq:in:collarestimates. The first conclusion holds for every
    multiplier with the indicated bounds on the two parts.
    The second uses the partition only for the test with one. *)
Theorem aer_collar_conclusion :
  exists delta, 0 < delta /\ forall d r H E0 R0 G,
    0 < d <= delta -> d <= 1 -> 0 < r <= 1 -> 0 < H -> 0 <= E0 -> 0 <= R0 ->
    pow d J <= B*(H/r^+2) -> H/r^+2 <= B*d^+2 ->
    G <= C*r^+2*(H+d^+2*E0) ->
    let g := ((-L (H/r^+2))^+20)^-1 in
    let e := 2*(B*h d) in
    (forall a b M : R, 0 <= M -> `|a| <= M*(C*(E0+G)) ->
      `|b| <= M*(L0*h d*(E0+R0+G)) ->
      `|a+b| <= M*(K*(E0+r^+2*H)+e*R0)) /\
    (forall a b : R, aer_bulk_cells d r E0 G C a ->
      `|b| <= L0*h d*(E0+R0+G) ->
      2*(a+b) <= E0+K*g*(E0+H)+K*r^+2*H+e*R0).
Proof.
have [delta [small select]] := aer_bulk_signed t0 qp b1 jp.
exists delta; split=> // d r H E0 R0 G dd d1 /andP[rp r1] hp ep r0 low high weight g e.
have [t1 power bulk] := select _ _ _ dd rp hp low high.
have /andP[dp _] := dd.
have d0 := ltW dp.
have bp := le_trans ler01 b1.
have cp := le_trans ler01 c1.
have ph := real_power_nonnegative d (1/4).
have p0 := mulr_ge0 bp ph.
have g0 := le_trans p0 power.
have g1 : g <= 1 by rewrite -[leRHS]invr1
  (lef_pV2 (exprn_gt0 20 (lt_le_trans ltr01 t1)) ltr01) exprn_ege1.
have bh := le_trans power g1.
have dg : d^+2 <= g.
  have x := aer_small_height_power (andb_true_intro (conj d0 d1))
    (ltac:(by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n) : (1/4:R) <= 1).
  rewrite expr2; exact (le_trans (ler_piMl d0 d1)
    (le_trans x (le_trans (ler_peMl ph b1) power))).
have rs : r^+2 <= 1 by rewrite expr2; exact (le_trans (ler_piMl (ltW rp) r1) r1).
have main := aer_collar_reference ep (ltW hp) cp rs g0 g1 dg weight.
have edge M (mp : 0 <= M) :=
  aer_thin_to_collar c1 lp large ph bh mp ep r0 (ltW hp) main.1.
split.
- move=> a b M mp inside thin.
  exact (aer_collar_total_absolute ep (ltW hp) cp rs g0 g1 dg weight p0 power r0
    mp inside (le_trans thin (edge M mp))).
move=> a b parts thin.
destruct parts as [n [A [P [Z [W [x [gamma [eqn [wp [xp [phys [signed [tilt [ref [local vol]]]]]]]]]]]]]]].
have result := bulk n A P Z W x gamma C E0 G cp wp xp phys signed tilt ref local vol.
have cut := edge 1 ler01; rewrite [1*(_*_)]mul1r [1*(_+_)]mul1r in cut.
rewrite eqn.
exact (aer_collar_total_signed ep (ltW hp) cp rs g0 g1 dg weight power
  result (le_trans thin cut)).
Qed.

End CollarConclusion.
