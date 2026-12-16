(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    When averaging preserves each first differential, the
    averaged words give the actual higher partial derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialUP NormDifferentialLocal RegularityStatement RegularityJetPartials RegularityJetRecursion FiniteCoordinates Hom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetAveragedPartials.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation I := ('I_m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GS := (inner_norm_real_norm SP).
Local Notation NX := (inner_norm IP).
Local Notation NS := (inner_norm SP).
Local Notation e := (@coordinate_basis R m).
Local Notation Dp := (regularity_partial SP).
Variables (U : set X) (F : seq I -> X -> R^o).
Variables (L : seq I -> X -> Hom X R^o).

Theorem mk2_10_5_averaged_words_are_partials (J : nat) :
  (forall w, (size w <= J)%N -> norm_class_zero NX NS U (F w)) ->
  (forall w, (size w < J)%N ->
    (forall x, U x -> has_norm_differential NX NS U (F w) x (L w x)) /\
    norm_field_continuous NX NS U (L w) /\
    forall x i, U x -> L w x (e i)=F (i::w) x) ->
  norm_class GX GS U (F [::]) J /\
  forall w x, (size w <= J)%N -> U x -> Dp U (F [::]) w x = F w x.
Proof.
move=> continuous_F derivatives.
have one w : (size w < J)%N -> norm_class GX GS U (F w) 1.
  move=> size_w; apply/norm_class_firstP; exists (L w).
  have [actual [near _]] := derivatives w size_w.
  exact: (Build_is_norm_class_one_field (continuous_F w (ltnW size_w)) actual near).
have next w i x : (size w < J)%N -> U x -> Dp U (F w) [::i] x = F (i::w) x.
  move=> size_w Ux.
  have [diff [_ eval]] := derivatives w size_w.
  by rewrite (regularity_partial_first i (diff x Ux)) eval.
have cls j w : (size w+j <= J)%N -> norm_class GX GS U (F w) j.
  elim: j w=> [|j ih] w hsize.
    by apply/norm_class_zeroP; apply: continuous_F; move: hsize; rewrite addn0.
  have wl : (size w < J)%N.
    apply: leq_trans _ hsize.
    by rewrite addnS ltnS leq_addr.
  apply: regularity_class_succ (one w wl) _=> i.
  apply: norm_class_domain_agreement _ (ih (i::w) _).
    by move=> x Ux; symmetry; exact: next w i x wl Ux.
  by rewrite /= addSn -addnS.
have F0 := cls J [::] (leqnn J).
split; first exact F0.
elim=> [|i w ih] x.
- move=> _ Ux.
  apply: (@regularity_partial_value R m R^o _ SP U (F [::]) [::] x (F [::] x)).
  by split.
move=> size_word Ux.
have size_w : (size w < J)%N := size_word.
rewrite (@regularity_partial_cons R m R^o _ SP U (F [::]) w i x
  (norm_class_lower size_word F0) Ux).
have [actual [_ evaluates]] := derivatives w size_w.
have differentiated : has_norm_differential NX NS U (Dp U (F [::]) w) x (L w x).
  apply: (@norm_differential_domain_agreement R X R^o NX NS GX U (F w)
    (Dp U (F [::]) w) x (L w x) _ (actual x Ux)).
  move=> y Uy; symmetry; exact: ih y (ltnW size_w) Uy.
by rewrite (regularity_partial_first i differentiated) evaluates.
Qed.

End DecayJetAveragedPartials.
