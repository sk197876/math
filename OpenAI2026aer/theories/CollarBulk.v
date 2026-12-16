(** OpenAI (2026), Lemma 8.1.
    Summation of the local signed estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates InwardErrors CollarRate CollarCell.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CollarBulk.
Variable R : realType.
Variables (n : nat) (A P Z W x : 'I_n -> R).
Variables (r H : R).
Local Notation y := (H/r^+2).

(** Source for [aer_bulk_cell_sum]: blueprint in:collar,
    eq:in:bulksigned. W includes the normalisation, the value
    of the radial weight, the volume factor and the multiplier
    bound. The quantities A, P and Z are the integrals of the
    partitioned test against M, D and Lambda, respectively. *)
Lemma aer_bulk_cell_sum (C u : R) :
  (forall i, 2*A i <= P i + C*Z i + u*(W i*(x i+y))) ->
  2*(\sum_(i < n) A i) <= (\sum_(i < n) P i) + C*(\sum_(i < n) Z i)
    + u*((\sum_(i < n) W i*x i) + (\sum_(i < n) W i)*y).
Proof.
move=> each.
rewrite !big_distrr /= big_distrl /= -!big_split /= big_distrr /= -big_split /=.
apply: ler_sum=> i _.
by rewrite -mulrDr; apply: each.
Qed.

End CollarBulk.
Section BulkSigned.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (Q : nat) (B J t0 : R).
Local Notation kappa := (1/(8*(2*J+4))).

(** Source for [aer_bulk_signed]: blueprint in:collar,
    eq:in:localscalar and eq:in:bulksigned. Apply the signed
    estimate with the individual parameter of each cell.
    Only the sum of the radial weights times the cell volumes
    enters the estimate for the floor. *)
Theorem aer_bulk_signed :
  (0 < Q)%N -> 1 <= B -> 0 < J ->
  exists delta, 0 < delta /\ forall d r H,
    0 < d <= delta -> 0 < r -> 0 < H ->
    pow d J <= B*(H/r^+2) -> H/r^+2 <= B*d^+2 ->
    let T := -L (H/r^+2) in
    let g := (T^+20)^-1 in
    [ /\ 1 <= T, B * pow d (1/4) <= g &
    forall (n : nat) (A P Z W x gamma : 'I_n -> R) (C E0 G : R),
      0 <= C ->
      (forall i, 0 <= W i) ->
      (forall i, 0 <= x i <= B*pow d (3/2)) ->
      (forall i, gamma i <= B*pow d (1/4)) ->
      (forall i t, t0 <= t -> x i <= E (-t) -> gamma i <= E (-(kappa*t)) ->
        2*A i <= P i + C*Z i + E (-rate Q t)*(W i*E (-t))) ->
      (\sum_(i < n) P i) <= E0 -> (\sum_(i < n) Z i) <= G ->
      (\sum_(i < n) W i*x i) <= C*(E0+G) ->
      (\sum_(i < n) W i) <= C*r^+2 ->
      2*(\sum_(i < n) A i) <= E0 + C*G + g*(C*(E0+G)+C*H) ].
Proof.
move=> qp b1 jp.
have [delta [small cell]] := aer_collar_cell t0 qp b1 jp.
exists delta; split=> // d r H dd rp hp low high T g.
have yp := divr_gt0 hp (exprn_gt0 2 rp).
have [t1 err floor part] := cell _ _ dd yp low high.
split=> // n A P Z W x gamma C E0 G c0 wp xp phys signed tilt ref local vol.
have gp : 0 <= g by rewrite invr_ge0 exprn_ge0 //; exact (le_trans ler01 t1).
have each i : 2*A i <= P i+C*Z i + g*(W i*(x i+H/r^+2)).
  have [th /andP[dlo dhi] ok decay] := part _ (xp i).
  apply: (le_trans (signed _ _ th dlo (le_trans (phys i) ok))).
  rewrite lerD2l.
  apply: (ler_pM (ltW (real_exponential_positive laws _))
    (mulr_ge0 (wp i) (ltW (real_exponential_positive laws _))) decay).
  exact (ler_wpM2l (wp i) (le_trans dhi (lerD (lexx _) floor))).
apply: (le_trans (aer_bulk_cell_sum each)).
apply: (lerD (lerD tilt (ler_wpM2l c0 ref))).
apply: (ler_wpM2l gp); apply: (lerD local).
apply: (le_trans (ler_wpM2r (ltW yp) vol)).
by rewrite -mulrA (mulrC (r^+2)) divfK // gt_eqF // exprn_gt0.
Qed.

End BulkSigned.
