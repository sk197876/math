(** OpenAI (2026), Lemma 8.1. Combining the signed estimates after the changes of chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed RealPower.
From OpenAI2026aer Require Import SignedExcessRates CollarConclusion InwardCellTotals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InwardAggregate.
Variables (R : realType) (m k Q : nat).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (r l a d E0 Z0 T G B C J t0 : R).
Variables (phi u v A P Z : 'I_k -> R).
Local Notation scale := (a*r^+2).
Local Notation W := (fun i => scale*G*phi i).
Local Notation kappa := (1/(8*(2*J+4))).
Hypotheses (lp : 0 < l) (an : 0 <= a) (one : a*r^+m = 1)
  (tn : 0 <= T) (gn : 0 <= G) (fn : forall i, 0 <= phi i <= 1)
  (cap : (k%:R:R)* l^+m <= 8^+m*r^+m).
Variables (X : Type) (D Lambda : set X -> \bar R) (patch : 'I_k -> set X).
Local Notation tau := (fun i => (D (patch i)+Lambda (patch i))%E).
Local Notation y := (fun i => u i+v i).


(** Source for [aer_inward_joint_charges]: blueprint eq:in:localdensity
    and eq:in:bulkvariation. Add the actual charges on the enlarged
    balls before multiplying by the values at their centres. *)
Theorem aer_inward_joint_charges H e :
  (forall i, 0 <= u i /\ D (patch i) = (u i)%:E) ->
  (forall i, 0 <= v i /\ Lambda (patch i) = (v i)%:E) ->
  (forall i, (tau i <= (e* l^+m)%:E)%E) ->
  (\sum_i scale*phi i*u i) <= H*E0 ->
  (\sum_i scale*phi i*v i) <= H*Z0 ->
  [ /\ (forall i, 0 <= y i <= e* l^+m), (forall i, tau i = (y i)%:E) &
    (\sum_i scale*phi i*y i) <= H*(E0+Z0) ].
Proof.
move=> tilt ref size first second.
have eqn i : tau i = (y i)%:E by rewrite (tilt i).2 (ref i).2 EFinD.
split=> //.
- move=> i; apply/andP; split; first exact (addr_ge0 (tilt i).1 (ref i).1).
  by move: (size i); rewrite (eqn i) lee_fin.
under eq_bigr do rewrite mulrDr.
by rewrite big_split /= mulrDr; exact (lerD first second).
Qed.

(** Source for [aer_inward_joint_totals]: blueprint eq:in:bulksigned.
    Normalising after the linear change of parameters divided
    the weights by two. Undo that normalisation in the sum.
    The coefficient of the tilt integral remains one. *)
Theorem aer_inward_joint_totals (H e gamma C0 : R) :
  (forall i, 0 <= y i <= e* l^+m) ->
  (1+T)*e <= B*pow d (3/2) -> gamma <= B*pow d (1/4) ->
  0 <= E0+Z0 ->
  2*G*8^+m <= C -> 2*G*(1+T)*H <= C -> C0 <= C ->
  (\sum_i scale*phi i*y i) <= H*(E0+Z0) ->
  (forall i, 0 <= Z i) ->
  (\sum_i W i*P i) <= E0 -> (\sum_i W i*Z i) <= Z0 ->
  (forall i t, t0 <= t -> (1+T)*y i <= E (-t)* l^+m -> gamma <= E (-(kappa*t)) ->
    2*(A i/2) <= P i/2+C0*(Z i/2)+E (-rate Q t)*E (-t)* l^+m) ->
  aer_bulk_cells Q B J t0 d r E0 Z0 C (\sum_i W i*A i).
Proof.
move=> bound size phys nn c1 c2 c3 bulk zn tilt ref signed.
have restore (g : 'I_k -> R) :
    \sum_i scale*(2*G)*phi i*(g i/2) = \sum_i W i*g i.
  apply: eq_bigr=> i _.
  change (scale*(2*G)*phi i*(g i/2) = scale*G*phi i*g i).
  have eqn : scale*(2*G)*phi i = scale*G*phi i*2 by ring.
  by rewrite eqn -mulrA [2*(g i/2)]mulrC (divfK (lt0r_neq0 (ltr0n R 2))).
rewrite -(restore A).
apply: (@aer_inward_cell_totals R m k Q r l a d E0 Z0 (1+T) (2*G) B C J t0
  phi y (fun i => A i/2) (fun i => P i/2) (fun i => Z i/2)
  lp an one (addr_ge0 ler01 tn) (mulr_ge0 (ler0n R 2) gn) fn cap
  H e gamma C0 bound size phys nn c1 c2 c3 bulk).
- move=> i; exact (divr_ge0 (zn i) (ler0n R 2)).
- by rewrite (restore P).
- by rewrite (restore Z).
exact signed.
Qed.
End InwardAggregate.
