(** Giusti (2003), Theorem 2.10, p. 54.
    Give the dyadic subdivisions of the initial axis-parallel cube,
    retaining a single representative on each shared face. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DyadicCubes.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Variable corner : R_n R n.
Variable side : R.
Hypothesis hSide : 0 < side.

Definition giusti_calderon_zygmund_side (k : nat) : R :=
  side/((2^k)%N)%:R.

Definition giusti_calderon_zygmund_domain : set E :=
  [set x | forall i, corner i <= x i < corner i + side].

Definition giusti_calderon_zygmund_cube (k : nat) (j : I) : set E :=
  [set x | (forall i, (j i < 2^k)%N) /\
    forall i, corner i+(j i)%:R*giusti_calderon_zygmund_side k <= x i <
      corner i+(j i).+1%:R*giusti_calderon_zygmund_side k].

Definition giusti_calderon_zygmund_parent (_ : nat) (j : I) : I :=
  [ffun i => ((j i)%/2)%N].

Lemma giusti_calderon_zygmund_side_positive k : 0 < giusti_calderon_zygmund_side k.
Proof. by rewrite /giusti_calderon_zygmund_side divr_gt0 // ltr0n expn_gt0. Qed.

Lemma giusti_calderon_zygmund_side_product k :
  giusti_calderon_zygmund_side k*((2^k)%N)%:R = side.
Proof. by rewrite /giusti_calderon_zygmund_side divfK // pnatr_eq0 expn_eq0. Qed.

Lemma giusti_calderon_zygmund_side_step k :
  giusti_calderon_zygmund_side k = 2*giusti_calderon_zygmund_side k.+1.
Proof.
have h2 : (2:R) != 0 by rewrite pnatr_eq0.
rewrite /giusti_calderon_zygmund_side expnSr natrM invfM.
pose d := (((2^k)%N)%:R : R)^-1.
change (side*d = 2*(side*(d*2^-1))).
have -> : 2*(side*(d*2^-1)) = (2*2^-1)*(side*d) by ring.
by rewrite mulfV // mul1r.
Qed.

Lemma giusti_calderon_zygmund_cube_within k j :
  giusti_calderon_zygmund_cube k j `<=` giusti_calderon_zygmund_domain.
Proof.
move=> x [hj hx] i.
have /andP [hl hu] := hx i.
have hW := giusti_calderon_zygmund_side_positive k.
apply/andP; split.
- apply: le_trans _ hl.
  by rewrite lerDl mulr_ge0 ?ler0n ?ltW.
apply: lt_le_trans hu _.
rewrite lerD2l -(giusti_calderon_zygmund_side_product k) [giusti_calderon_zygmund_side k * _]mulrC.
rewrite ler_pM2r // ler_nat.
exact: hj i.
Qed.

Lemma giusti_calderon_zygmund_cube_parent k j :
  giusti_calderon_zygmund_cube k.+1 j `<=`
  giusti_calderon_zygmund_cube k (giusti_calderon_zygmund_parent k j).
Proof.
move=> x [hj hx]; split.
- move=> i; rewrite /giusti_calderon_zygmund_parent ffunE ltn_divLR // -expnSr.
  exact: hj.
move=> i.
have /andP [hl hu] := hx i.
have hW := giusti_calderon_zygmund_side_positive k.+1.
rewrite /giusti_calderon_zygmund_parent ffunE giusti_calderon_zygmund_side_step.
apply/andP; split.
- apply: le_trans _ hl.
  rewrite lerD2l mulrA ler_pM2r // -natrM ler_nat.
  exact: leq_divM.
apply: lt_le_trans hu _.
rewrite lerD2l mulrA ler_pM2r // -natrM ler_nat.
by rewrite -ltn_divLR // ltnSn.
Qed.

Lemma giusti_calderon_zygmund_cube_disjoint k j l (x : E) :
  giusti_calderon_zygmund_cube k j x -> giusti_calderon_zygmund_cube k l x -> j = l.
Proof.
move=> [_ hJ] [_ hL].
have hW := giusti_calderon_zygmund_side_positive k.
apply/ffunP=> i.
have /andP [hjLow hjHigh] := hJ i.
have /andP [hlLow hlHigh] := hL i.
have notEarlier (j' l' : nat) : (j' < l')%N ->
    x i < corner i+j'.+1%:R*giusti_calderon_zygmund_side k ->
    corner i+l'%:R*giusti_calderon_zygmund_side k <= x i -> False.
  move=> h hU hLw.
  have hOrder : corner i+j'.+1%:R*giusti_calderon_zygmund_side k <=
      corner i+l'%:R*giusti_calderon_zygmund_side k.
    by rewrite lerD2l ler_pM2r // ler_nat.
  by move: (lt_le_trans hU (le_trans hOrder hLw)); rewrite ltxx.
case: (ltngtP (j i) (l i))=> // h.
- exact: False_ind _ (notEarlier _ _ h hjHigh hlLow).
exact: False_ind _ (notEarlier _ _ h hlHigh hjLow).
Qed.

Lemma giusti_calderon_zygmund_cube_cover k (x : E) :
  giusti_calderon_zygmund_domain x -> exists j, giusti_calderon_zygmund_cube k j x.
Proof.
move=> hX.
pose w := giusti_calderon_zygmund_side k.
have hw : 0 < w := giusti_calderon_zygmund_side_positive k.
pose y i := (x i - corner i)/w.
have hy0 i : 0 <= y i.
  have /andP [h _] := hX i.
  have h0 : 0 <= x i-corner i by rewrite subr_ge0.
  exact: divr_ge0 h0 (ltW hw).
have hy1 i : y i < ((2^k)%N)%:R.
  have /andP [_ h] := hX i.
  rewrite /y ltr_pdivrMr // mulrC /w giusti_calderon_zygmund_side_product.
  by rewrite ltrBlDr addrC.
pose j : I := [ffun i => Num.truncn (y i)].
exists j; split.
- move=> i; rewrite /j ffunE -(@ltr_nat R).
  have /andP [hl _] := truncn_itv (hy0 i).
  exact: le_lt_trans hl (hy1 i).
move=> i; rewrite /j ffunE.
have /andP [hl hu] := truncn_itv (hy0 i).
apply/andP; split.
- by move: hl; rewrite /y ler_pdivlMr // lerBrDl.
by move: hu; rewrite /y ltr_pdivrMr // ltrBlDl.
Qed.
End DyadicCubes.
