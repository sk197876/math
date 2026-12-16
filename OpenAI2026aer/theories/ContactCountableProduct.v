(** OpenAI (2026), Lemma 4.1. Factor a nonnegative sum
    over integer vectors into scalar nonnegative sums. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology
  ereal normedtype ring lra.
From Federer Require Import Biorthogonal NonnegativeSum NonnegativeSumSupport
  NonnegativeSumProduct NonnegativeSumScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LatticeProduct.
Variable R : realType.
Local Notation L n := {ffun 'I_n -> int}.

Section Split.
Variable n : nat.
Local Notation J := ((int * L n)%type).
Local Notation A := ((@setT int) `*` (@setT (L n))).

Local Definition put (p : J) : L n.+1 :=
  [ffun i => ordinal_cons p.1 p.2 i].

Local Definition cut (z : L n.+1) : J :=
  (z ord0, [ffun i => z (lift ord0 i)]).

Local Lemma splitK : cancel put cut.
Proof.
move=> [z w]; rewrite /cut /put /= ffunE ordinal_cons0.
by congr (_, _); apply/ffunP=> i; rewrite !ffunE ordinal_consS.
Qed.

Local Lemma joinK : cancel cut put.
Proof.
move=> z; apply/ffunP=> i.
case: (unliftP ord0 i)=> [j ->|->]; rewrite /put /cut ffunE /=.
- by rewrite ordinal_consS ffunE.
- by rewrite ordinal_cons0.
Qed.

Local Lemma split_sum (g : L n.+1 -> \bar R) :
    (forall z, (0 <= g z)%E) ->
    nonnegative_sum setT g = nonnegative_sum setT (fun i : int =>
      nonnegative_sum setT (fun z : L n => g (put (i,z)))).
Proof.
move=> gp.
have img : put @` A = setT.
  apply/seteqP; split; first exact: subsetT.
  by move=> z _; exists (cut z); [split | exact: joinK].
rewrite -[in LHS]img (@nonnegative_sum_injective_image R J _ A put g
  (fun x y _ _ e => can_inj splitK e) (fun _ _ => gp _)).
exact (@nonnegative_sum_product_first R int (L n) setT setT _
  (fun t _ => gp (put t))).
Qed.

Local Lemma factors (f : 'I_n.+1 -> int -> R) (i : int) (z : L n) :
    \prod_j f j (put (i,z) j) =
    f ord0 i * \prod_w f (lift ord0 w) (z w).
Proof.
rewrite big_ord_recl /put ffunE /= ordinal_cons0.
by congr (_ * _); apply: eq_bigr=> w _; rewrite ffunE /= ordinal_consS.
Qed.
End Split.

(** Source for [aer_contact_lattice_sum]: blueprint ct:new-kernels.
    Separate the first integer coordinate, apply the
    nonnegative product formula of Federer (1969), 2.1.1(10),
    and take the scalar factors out of the sums. *)
Theorem aer_contact_lattice_sum n (f : 'I_n -> int -> R) (b : 'I_n -> R) :
    (forall j i, 0 <= f j i) ->
    (forall j, nonnegative_sum setT (fun i => (f j i)%:E) = (b j)%:E) ->
    nonnegative_sum setT (fun z : L n => (\prod_j f j (z j))%:E) =
      (\prod_j b j)%:E.
Proof.
elim: n f b=> [|n ih] f b fp total.
- pose z : L 0 := [ffun _ => 0].
  have single : (@setT (L 0)) = [set z].
    apply/seteqP; split; last exact: subsetT.
    by move=> w _; apply/ffunP=> i; move: (ltn_ord i); rewrite ltn0.
  rewrite single nonnegative_sum_singleton; first by rewrite !big_ord0.
  by rewrite big_ord0 lee_fin.
pose g (j : 'I_n) := f (lift ord0 j).
pose h (j : 'I_n) := b (lift ord0 j).
pose B := \prod_j h j.
have rest := ih g h (fun j => fp _) (fun j => total _).
have bp : 0 <= B.
  rewrite -lee_fin /B -rest; exact: nonnegative_sum_nonnegative.
have pos (z : L n.+1) : (0 <= (\prod_j f j (z j))%:E)%E.
  rewrite lee_fin; apply: prodr_ge0=> i _; exact: fp.
rewrite (@split_sum n _ pos).
have one i :
    nonnegative_sum setT
      (fun z : L n => (\prod_j f j (@put n (i,z) j))%:E) =
    (B%:E * (f ord0 i)%:E)%E.
  transitivity ((f ord0 i)%:E *
    nonnegative_sum setT (fun z : L n => (\prod_j g j (z j))%:E))%E.
  - rewrite -nonnegative_sum_scale; last 2 first.
    + exact: fp.
    + move=> z _; rewrite lee_fin; apply: prodr_ge0=> j _; exact: fp.
    apply: nonnegative_sum_ext=> z _.
    by rewrite factors EFinM.
  - by rewrite rest muleC.
under nonnegative_sum_ext do rewrite one.
rewrite nonnegative_sum_scale //; last by move=> i _; rewrite lee_fin; exact: fp.
by rewrite total -EFinM [in RHS]big_ord_recl mulrC.
Qed.
End LatticeProduct.
