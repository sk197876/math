(** OpenAI (2026), Lemma 8.1. The normalisations in the sum of the signed estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed RealPower.
From OpenAI2026aer Require Import SignedExcessRates CollarConclusion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InwardCellTotals.
Variables (R : realType) (m k Q : nat).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (r l a d E0 Z0 T G B C J t0 : R).
Variables (phi u A P Z : 'I_k -> R).
Local Notation scale := (a*r^+2).
Local Notation W := (fun i => scale*G*phi i).
Local Notation x := (fun i => (T*u i)/l^+m).
Local Notation kappa := (1/(8*(2*J+4))).
Hypotheses (rp : 0 < r) (lp : 0 < l) (an : 0 <= a) (one : a*r^+m = 1)
  (tn : 0 <= T) (gn : 0 <= G) (fn : forall i, 0 <= phi i <= 1)
  (cap : (k%:R:R)* l^+m <= 8^+m*r^+m).


(** Source for [aer_inward_total_sizes]: blueprint eq:in:bulksigned.
    The weights include the physical volume of a cell only
    in the remainder of the signed estimate. *)
Lemma aer_inward_total_sizes :
  (forall i, 0 <= W i) /\
  (\sum_i W i* l^+m) <= G*8^+m*r^+2.
Proof.
have sn := mulr_ge0 an (sqr_ge0 r).
have nn := mulr_ge0 sn gn.
split=> [i|]; first exact (mulr_ge0 nn (andP (fn i)).1).
have bound i : W i* l^+m <= scale*G* l^+m :=
  ler_wpM2r (ltW (exprn_gt0 m lp)) (ler_piMr nn (andP (fn i)).2).
apply: (le_trans (y := \sum_(i < k) scale*G* l^+m)).
  by apply: ler_sum=> i _; exact (bound i).
have sum0 : \sum_(i < k) scale*G* l^+m = scale*G* l^+m*k%:R.
  by rewrite sumr_const card_ord mulr_natr.
rewrite sum0.
have eqn : scale*G* l^+m*k%:R = scale*G*(k%:R* l^+m) by ring.
rewrite eqn; apply: (le_trans (ler_wpM2l nn cap)).
have eq1 : scale*G*(8^+m*r^+m) = G*8^+m*r^+2*(a*r^+m) by ring.
by rewrite eq1 one mulr1.
Qed.

(** Source for [aer_inward_total_charge]: blueprint eq:in:bulkvariation.
    Here u i denotes the value of the sum of the tilt and
    reference measures on the enlarged cell. *)
Lemma aer_inward_total_charge H :
  (\sum_i scale*phi i*u i) <= H*(E0+Z0) ->
  (\sum_i W i* l^+m*x i) <= G*T*H*(E0+Z0).
Proof.
move=> high.
have nz := lt0r_neq0 (exprn_gt0 m lp).
have eqn i : W i* l^+m*x i = G*T*(scale*phi i*u i).
  change (scale*G*phi i* l^+m*(T*u i/l^+m) = G*T*(scale*phi i*u i)).
  rewrite -mulrA [l^+m*_]mulrC (divfK nz); ring.
under eq_bigr do rewrite eqn.
by rewrite -mulr_sumr -[G*T*H*(_+_)]mulrA; exact (ler_wpM2l (mulr_ge0 gn tn) high).
Qed.

(** Source for [aer_inward_cell_totals]: blueprint eq:in:bulksigned.
    Retain uniformity in the parameter of the signed estimate.
    Its value can then be chosen separately on each ball. *)
Theorem aer_inward_cell_totals (H e gamma C0 : R) :
  (forall i, 0 <= u i <= e* l^+m) ->
  T*e <= B*pow d (3/2) -> gamma <= B*pow d (1/4) ->
  0 <= E0+Z0 -> G*8^+m <= C -> G*T*H <= C -> C0 <= C ->
  (\sum_i scale*phi i*u i) <= H*(E0+Z0) ->
  (forall i, 0 <= Z i) ->
  (\sum_i W i*P i) <= E0 -> (\sum_i W i*Z i) <= Z0 ->
  (forall i t, t0 <= t -> T*u i <= E (-t)* l^+m -> gamma <= E (-(kappa*t)) ->
    2*A i <= P i+C0*Z i+E (-rate Q t)*E (-t)* l^+m) ->
  aer_bulk_cells Q B J t0 d r E0 Z0 C (\sum_i W i*A i).
Proof.
move=> bound size phys nn c1 c2 c3 bulk zn tilt ref signed.
have pos := exprn_gt0 m lp.
have [wn volume] := aer_inward_total_sizes.
exists k,(fun i => W i*A i),(fun i => W i*P i),(fun i => W i*Z i),
  (fun i => W i* l^+m),x,(fun _ => gamma).
split=> //; split; first by move=> i; exact (mulr_ge0 (wn i) (ltW pos)).
split.
- move=> i; have [un hi] := andP (bound i); apply/andP; split.
  + exact (divr_ge0 (mulr_ge0 tn un) (ltW pos)).
  rewrite ler_pdivrMr //.
  by apply: (le_trans (ler_wpM2l tn hi)); rewrite mulrA; exact (ler_wpM2r (ltW pos) size).
split=> //; split.
- move=> i t low small ph.
  rewrite ler_pdivrMr // in small.
  have test := signed i t low small ph.
  have err := ler_wpM2r (zn i) c3.
  have src : 2*A i <= P i+C*Z i+E (-rate Q t)*E (-t)* l^+m by lra.
  have eqn : W i*(P i+C*Z i+E (-rate Q t)*E (-t)* l^+m) =
      W i*P i+C*(W i*Z i)+E (-rate Q t)*(W i* l^+m*E (-t)) by ring.
  by have := ler_wpM2l (wn i) src; rewrite eqn [W i*(2*_)]mulrCA.
split=> //; split=> //; split.
- exact (le_trans (aer_inward_total_charge bulk) (ler_wpM2r nn c2)).
exact (le_trans volume (ler_wpM2r (sqr_ge0 r) c1)).
Qed.
End InwardCellTotals.
