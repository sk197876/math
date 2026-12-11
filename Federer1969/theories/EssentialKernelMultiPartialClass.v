(** Federer (1969), 5.2.7, p. 542: the coordinate derivative
    criterion turns the iterated convolution identities into class p. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness FiniteCoordinates RealNormUP NormClassOneUP NormRegularity
  NormIteratedDirectionalUP NormIteratedDirectionalLaws NormHigherMultiPartialUP
  NormMultiPartialClassCriterion MultiPartialOrderedIdentification
  SymmetricMonomials SymmetricMultiIndices SymmetricExponentWords SymmetricIndexBounds
  ContinuousMultilinearUP ContinuousMultilinearSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [kernel_multiindex_coordinate_word]: Federer 5.2.7,
    p. 542, the word of coordinate directions belonging to a multiindex.
    Its multiplicities are the monomial multiplicities of 1.10.5,
    p. 48, as used by 3.1.11, p. 223. *)
Lemma kernel_multiindex_coordinate_word m k (alpha:symmetric_indices m k) :
  exists nu:seq 'I_m, size nu=k /\ forall i,count_mem i nu=symmetric_indices_unbound alpha i.
Proof.
exists (symmetric_monomial_word idfun (symmetric_indices_unbound alpha)); split.
- by rewrite symmetric_monomial_word_size symmetric_indices_unbound_degree.
- move=>i.
  have h:=congr1 (fun a:symmetric_multi_index m=>a i)
    (symmetric_exponent_word_count_monomial (symmetric_indices_unbound alpha)).
  by rewrite /symmetric_exponent_word_count ffunE in h.
Qed.

Section OrderedKernelPartial.
Variable R:realType.
Variable m:nat.
Variable Y:lmodType R.
Variable NY:Y->R.
Hypothesis hNY:is_real_norm NY.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation Z := (fun j=>@ContinuousMultilinear.space R j X Y N NY hN hNY).
Local Notation E := (fun j=>@ContinuousMultilinear.evaluation R j X Y N NY hN hNY).
Local Notation ZN := (fun j=>@ContinuousMultilinear.norm R j X Y N NY hN hNY).
Local Notation hZ := (fun j=>@ContinuousMultilinear.laws R j X Y N NY hN hNY).

(** Source for [kernel_ordered_multi_partial]: Federer 5.2.7,
    p. 542, identification of an ordered recurrence with the actual
    multiindex value once the map has the asserted differentiability class. *)
Lemma kernel_ordered_multi_partial (A:X->Prop) (f q:X->Y) k
    (alpha:symmetric_indices m k) (nu:seq 'I_m) :
  size nu=k -> (forall i,count_mem i nu=symmetric_indices_unbound alpha i) ->
  norm_class hN hNY A f k ->
  (forall x,A x -> has_norm_iterated_directional NY A f
    [seq (@coordinate_basis R m) i|i<-nu] x (q x)) ->
  forall x,A x ->has_norm_multi_partial N E ZN A f alpha x (q x).
Proof.
move=>hSize hCount [_ [D [hD _]]] hWord x hx.
pose value := E k (norm_multi_partial_arguments R alpha) (D x).
have hMulti : has_norm_multi_partial N E ZN A f alpha x value.
  exists (D x); split; first exact: hD x hx.
  reflexivity.
have hExact := @norm_multi_partial_to_ordered R m Y NY hNY Z E ZN hZ
  A f k alpha nu x value hSize hCount hMulti.
have hSame := norm_iterated_directional_unique hNY (hWord x hx) hExact.
by rewrite hSame.
Qed.
End OrderedKernelPartial.

(** Source for [kernel_class_from_iterated_partials]: Federer
    5.2.7, p. 542, the assertion of class p. The coordinate recurrence
    of 3.1.11 gives the actual lower-order partials. Their class-one
    regularity lets the printed criterion raise the class by one. *)
Theorem kernel_class_from_iterated_partials (R:realType) m (Y:lmodType R)
    (NY:Y->R) (hNY:is_real_norm NY) (f:R_n R m->Y) p :
  norm_class_zero (inner_norm (@euclidean_inner_productP R m)) NY (fun _=>True) f ->
  (forall nu:seq 'I_m, (size nu<p)%N -> exists q:R_n R m->Y,
    norm_class_one (inner_norm (@euclidean_inner_productP R m)) NY (fun _=>True) q /\
    forall x,has_norm_iterated_directional NY (fun _=>True) f
      [seq (@coordinate_basis R m) i|i<-nu] x (q x)) ->
  norm_class (inner_norm_real_norm (@euclidean_inner_productP R m)) hNY (fun _=>True) f p.
Proof.
pose X := R_n R m.
pose N := inner_norm (@euclidean_inner_productP R m).
pose hN := inner_norm_real_norm (@euclidean_inner_productP R m).
pose Z j := @ContinuousMultilinear.space R j X Y N NY hN hNY.
pose E j := @ContinuousMultilinear.evaluation R j X Y N NY hN hNY.
pose ZN j := @ContinuousMultilinear.norm R j X Y N NY hN hNY.
pose hZ j := @ContinuousMultilinear.laws R j X Y N NY hN hNY.
move=>hContinuous.
elim:p=>[|p IH] hIter; first exact: (norm_class_zeroP hN hNY (fun _=>True) f).2 hContinuous.
have hP : norm_class hN hNY (fun _=>True) f p.
  apply: IH=>nu hL; exact: hIter nu (ltn_trans hL (ltnSn p)).
apply: (@norm_multi_partial_class_criterion R m Y NY hNY Z E ZN hZ (fun _=>True) f p).2.
move=>j hj alpha.
have [nu [hNu hCount]] := kernel_multiindex_coordinate_word alpha.
have hs : (size nu<p.+1)%N by rewrite hNu ltnS.
have [q [hQ hWord]] := hIter nu hs.
exists q; split; last exact hQ.
exact: (@kernel_ordered_multi_partial R m Y NY hNY (fun _=>True) f q j alpha nu
  hNu hCount (norm_class_lower hj hP) (fun x _=>hWord x)).
Qed.
