(** Federer (1969), 5.2.5, pp. 538–539, the normalized Hilbert
    length of an iterated differential. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom InnerProductUP InnerNorm MultilinearArguments
  SobolevHilbertDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_hilbert_differential_length_factorial_square]:
    Federer 5.2.5, p. 539, first displayed identity, using the
    coordinate-word formula of 1.10.6, p. 49. *)
Lemma elliptic_hilbert_differential_length_factorial_square (R : realType)
    (X Y Z : lmodType R) (C : Y -> Y -> R) (hC : is_inner_product C)
    m i (e : 'I_m -> X) (ev : {ffun 'I_i -> X} -> Hom Z Y) (z : Z) :
  (i`!)%:R * (sobolev_hilbert_differential_length hC e ev z)^+2 =
  \sum_(s : {ffun 'I_i -> 'I_m}) (inner_norm hC (ev [ffun j => e (s j)] z))^+2.
Proof.
have hFact : (0 < ((i`!)%:R : R)) by rewrite ltr0n fact_gt0.
have hSum : 0 <= \sum_(s : {ffun 'I_i -> 'I_m})
    (inner_norm hC (ev [ffun j => e (s j)] z))^+2.
  by apply: sumr_ge0=>s _; exact: sqr_ge0.
have hInv : 0 < ((i`!)%:R : R)^-1 by rewrite invr_gt0.
have hArg := mulr_ge0 (ltW hInv) hSum.
rewrite /sobolev_hilbert_differential_length (sqr_sqrtr hArg) mulrA.
by rewrite (mulfV (lt0r_neq0 hFact)) mul1r.
Qed.

(** Source for [elliptic_coordinate_words_join_sum]: the ordered
    decomposition of the coordinate words in the second displayed
    identity of Federer 5.2.5, p. 539. *)
Lemma elliptic_coordinate_words_join_sum (R : realType) m i q
    (F : {ffun 'I_(q+i) -> 'I_m} -> R) :
  (\sum_(w : {ffun 'I_(q+i) -> 'I_m}) F w) =
    \sum_(s : {ffun 'I_i -> 'I_m})
      \sum_(t : {ffun 'I_q -> 'I_m}) F (multilinear_arguments_join t s).
Proof.
pose join (st : {ffun 'I_i -> 'I_m} * {ffun 'I_q -> 'I_m}) :=
  multilinear_arguments_join st.2 st.1.
have hJoin : bijective join.
  exists (fun w => (multilinear_arguments_right w, multilinear_arguments_left w)).
  - by move=> [s t]; rewrite /join /= multilinear_arguments_right_join multilinear_arguments_left_join.
  - by move=> w; rewrite /join /= multilinear_arguments_join_split.
by rewrite (reindex join (onW_bij _ hJoin)) pair_bigA.
Qed.

(** Source for [elliptic_basis_arguments_join]: applying the coordinate
    basis to the joined word gives the joined vectors in Federer
    5.2.5, p. 539, and the grouping law of 3.1.11, p. 219. *)
Lemma elliptic_basis_arguments_join (X : Type) m i q (e : 'I_m -> X)
    (s : {ffun 'I_i -> 'I_m}) (t : {ffun 'I_q -> 'I_m}) :
  multilinear_arguments_join [ffun j => e (t j)] [ffun j => e (s j)] =
    [ffun j => e (multilinear_arguments_join t s j)].
Proof.
apply/ffunP=>j; case: (split_ordP j)=>a ->.
- have hLeft :
      multilinear_arguments_join [ffun j => e (t j)] [ffun j => e (s j)] (lshift i a) =
      e (t a).
    by rewrite multilinear_arguments_join_left ffunE.
  have hRight : [ffun j => e (multilinear_arguments_join t s j)] (lshift i a) = e (t a).
    by rewrite ffunE multilinear_arguments_join_left.
  by rewrite hLeft hRight.
- have hLeft :
      multilinear_arguments_join [ffun j => e (t j)] [ffun j => e (s j)] (rshift q a) =
      e (s a).
    by rewrite multilinear_arguments_join_right ffunE.
  have hRight : [ffun j => e (multilinear_arguments_join t s j)] (rshift q a) = e (s a).
    by rewrite ffunE multilinear_arguments_join_right.
  by rewrite hLeft hRight.
Qed.

(** Source for [elliptic_grouped_hilbert_factorial_square]:
    Federer 5.2.5, p. 539, the identity
    (q+i)! |D^(q+i)f|^2 = i! q! |D^i D^q f|^2.
    The inner target has its normalized degree-q Hilbert length.
    Joined evaluations are the grouping law of 3.1.11, p. 219. *)
Theorem elliptic_grouped_hilbert_factorial_square (R : realType)
    (X Y Z W V : lmodType R) (C : Y -> Y -> R) (H : Z -> Z -> R)
    (hC : is_inner_product C) (hH : is_inner_product H)
    m i q (e : 'I_m -> X)
    (evZ : {ffun 'I_q -> X} -> Hom Z Y)
    (evW : {ffun 'I_i -> X} -> Hom W Z)
    (evV : {ffun 'I_(q+i) -> X} -> Hom V Y) (w : W) (v : V) :
  (forall z, inner_norm hH z = sobolev_hilbert_differential_length hC e evZ z) ->
  (forall u t, evZ u (evW t w) = evV (multilinear_arguments_join u t) v) ->
  (q+i)`!%:R * (sobolev_hilbert_differential_length hC e evV v)^+2 =
    q`!%:R * (i`!%:R * (sobolev_hilbert_differential_length hH e evW w)^+2).
Proof.
move=>hNorm hEval.
rewrite !elliptic_hilbert_differential_length_factorial_square.
rewrite elliptic_coordinate_words_join_sum mulr_sumr.
apply: eq_bigr=>s _.
rewrite hNorm elliptic_hilbert_differential_length_factorial_square.
apply: eq_bigr=>t _.
by rewrite -elliptic_basis_arguments_join hEval.
Qed.
