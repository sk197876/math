(** Federer (1969), 4.2.29, p. 435, following the descending
    support induction in 4.2.28, p. 434. Each original stratum
    contributes the integer multiples of its finite family
    of components, after the higher strata are subtracted. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  CurrentSpaces CurrentSupportGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicStratumDescendingSum.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n W hW p).
Local Notation spt := (@current_support R h2 n W hW p).
Variable V : set X.
Variable N : nat.
Variable S : 'I_N -> set X.
Variable I : finType.
Variable level : I -> nat.
Variable Q : I -> C.
Variable good : C -> Prop.
Local Notation remaining r T :=
  (spt T `&` V `<=` \bigcup_(j in [set j : 'I_N | (j<r)%N]) S j).
Local Notation sum D k := (\sum_(i | D i) (k i)%:~R *: Q i).

(** Source for [holomorphic_descending_strata_sum]: the
    finite signed integer subtraction in Federer 4.2.29,
    p. 435 retains every original component current. *)
Theorem holomorphic_descending_strata_sum (T : C) :
  (forall r, (r < N)%N -> forall P, good P -> remaining r.+1 P ->
    exists k : I -> int,
      good (P - sum (fun i => level i == r) k) /\
      remaining r (P - sum (fun i => level i == r) k)) ->
  good T -> remaining N T ->
  (forall i, (level i < N)%N) ->
  exists k : I -> int, spt (T - \sum_i (k i)%:~R *: Q i) `<=` W `\` V.
Proof.
move=> hStep hT hRest hLevel.
have hInd r : (r <= N)%N -> forall P, good P -> remaining r P ->
    exists k : I -> int, remaining 0%N (P - sum (fun i => (level i < r)%N) k).
  elim: r=> [|r IH] hR P hP hRemain.
  - exists (fun _ => 0%Z).
    by rewrite big_pred0 ?subr0 //; move=> i; rewrite ltn0.
  have hr : (r < N)%N := hR.
  have [kR [hPR hRemainR]] := @hStep r hr P hP hRemain.
  have [kS hS] := IH (ltnW hr) _ hPR hRemainR.
  pose k i := if (level i < r)%N then kS i else kR i.
  exists k.
  have e : sum (fun i => (level i < r.+1)%N) k =
      sum (fun i => level i == r) kR + sum (fun i => (level i < r)%N) kS.
    have hEqual i : ((level i < r.+1)%N && ~~ (level i < r)%N) = (level i == r).
      rewrite ltnS leq_eqVlt; case: (eqVneq (level i) r)=> [-> | _].
      - by rewrite ltnn.
      by rewrite /= andbN.
    rewrite (bigID (fun i => (level i < r)%N)) /= addrC.
    congr (_ + _).
    + apply: eq_big.
      * exact hEqual.
      move=> i; rewrite hEqual=> /eqP hi; by rewrite /k hi ltnn.
    apply: eq_big.
    + move=> i /=; case hi: (level i < r)%N; rewrite ?andbF //.
      by rewrite ltnS (ltnW hi).
    move=> i /andP [_ hi]; by rewrite /k hi.
  rewrite e opprD addrA; exact hS.
have [k hK] := hInd N (leqnn N) T hT hRest.
have e : sum (fun i => (level i < N)%N) k = \sum_i (k i)%:~R *: Q i.
  apply: eq_bigl; by move=> i; rewrite hLevel.
rewrite e in hK.
exists k; move=> x hx; split; first exact hx.1.
move=> hxV; have [j hj _] := @hK x (conj hx hxV).
change (is_true ((j < 0)%N)) in hj.
by rewrite ltn0 in hj.
Qed.
End HolomorphicStratumDescendingSum.
