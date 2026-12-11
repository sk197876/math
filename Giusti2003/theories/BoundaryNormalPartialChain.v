(** Giusti (2003), section 10.2, equation (10.21). Read the
    tangential and normal first partials in the order in which
    the weak derivative families were constructed. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm NormDifferentialUP EllipticSystemForms SymmetricForms
  SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomials SymmetricMonomialFactors SymmetricMonomialTuples.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHomogeneousNormalLayers.
From Giusti2003 Require Import BoundaryIteratedWeakPartial.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalPartialChain.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable A : S_m H R^o 2.
Local Notation layer := (@giusti_10_5_homogeneous_normal_layer R n k U hU A).
Local Notation normal := (@giusti_10_5_homogeneous_normal_chain R n k U hU).
Local Notation Chain := (@giusti_10_21_weak_partial_chain R m U hU).
Local Notation tangent := (fun s : 'I_n => lift ord0 s).
Local Notation ValueFamily := (seq 'I_n -> X -> Y).
Local Notation GradientFamily := (seq 'I_n -> X -> H).

Lemma giusti_10_21_tangential_coordinate_chain d (u : ValueFamily) (F : GradientFamily) :
  layer d u F -> forall w, (size w <= d)%N -> forall i j,
  Chain (map tangent (rev w)) (coord (F [::]) i j) (coord (F w) i j).
Proof.
move=> [hF hT].
elim=> [|s w ih] hw i j /=.
- split=> //.
  by have [_ hLoc _] := ((hF [::] hw).2 i j).2.
have hw0 := ltnW hw.
have hBefore := ih hw0 i j.
rewrite rev_cons map_rcons -cats1.
apply: (@giusti_10_21_weak_partial_chain_cat R m U hU _ [:: tangent s] _ _ _ hBefore).
have hg := @hT w s hw i j.
exists (coord (F (s::w)) i j); split=> //.
by have [_ hLoc _] := hg; split.
Qed.

Lemma giusti_10_21_normal_coordinate_chain d t (u v : ValueFamily) (F Z : GradientFamily) :
  normal d t u F v Z -> layer d v Z -> forall w, (size w <= d)%N -> forall i j,
  Chain (nseq t ord0) (coord (F w) i j) (coord (Z w) i j).
Proof.
elim: t u F=> [|t ih] u F /=.
- move=> [_ ->] [hF _] w hw i j.
  have [_ hLoc _] := ((hF w hw).2 i j).2.
  by split.
move=> [B [hStep hRest]] hZ w hw i j.
exists (coord (B w) i j); split.
- apply: hStep; exact: leq_trans hw (leq_addr t d).
exact: (@ih _ _ hRest hZ w hw i j).
Qed.

Local Notation word alpha := (rev (symmetric_monomial_word (@id 'I_n)
  (symmetric_multi_tail (symmetric_indices_unbound alpha)))).
Local Notation tCount alpha := (symmetric_multi_head (symmetric_indices_unbound alpha)).

Lemma giusti_10_21_split_coordinate_monomial q (alpha : symmetric_indices m q) :
  let w := word alpha in
  let t := tCount alpha in
  (size w + t)%N = q /\
  perm_eq (map e (map tangent (rev w) ++ nseq t ord0)) (symmetric_monomial_tuple e alpha).
Proof.
move=> w t.
have hWord : (symmetric_monomial_tuple e alpha : seq X) =
    nseq t (e ord0) ++ map e (map tangent (rev w)).
  rewrite /w revK -map_comp symmetric_monomial_word_map.
  change (symmetric_monomial_word e (symmetric_indices_unbound alpha) =
    nseq t (e ord0) ++ symmetric_monomial_word (fun i => e (tangent i))
      (symmetric_multi_tail (symmetric_indices_unbound alpha))).
  rewrite -{1}(symmetric_multi_head_tail (symmetric_indices_unbound alpha)).
  exact: symmetric_monomial_word_cons.
split.
- have hSize : size (symmetric_monomial_tuple e alpha : seq X)=q by rewrite size_tuple.
  by rewrite hWord size_cat size_nseq !size_map size_rev addnC in hSize.
by rewrite hWord map_cat map_nseq perm_catC.
Qed.

Theorem giusti_10_21_actual_gradient_multiindex q (alpha : symmetric_indices m q)
    (u v : ValueFamily) (F Z : GradientFamily) :
  (0 < q)%N ->
  let w := word alpha in
  let t := tCount alpha in
  layer (size w+t)%N u F -> normal (size w) t u F v Z -> layer (size w) v Z ->
  forall i j, has_weak_derivative hU alpha (coord (F [::]) i j) (coord (Z w) i j).
Proof.
move=> hq w t hu hChain hZ i j.
have hBefore := @giusti_10_21_tangential_coordinate_chain (size w+t)%N u F hu
  w (leq_addr t (size w)) i j.
have hAfter := @giusti_10_21_normal_coordinate_chain (size w) t u v F Z hChain hZ
  w (leqnn _) i j.
have [eLen hPerm] := @giusti_10_21_split_coordinate_monomial q alpha.
have hNonempty : (map tangent (rev w) ++ nseq t ord0) <> [::].
  move=> hEmpty.
  have eLen0 := congr1 size hEmpty.
  by rewrite size_cat size_map size_rev size_nseq eLen in eLen0; move: hq; rewrite eLen0.
exact: (@giusti_10_21_weak_multiindex_of_partial_chain R m U hU q alpha _ _ _
  hNonempty (@giusti_10_21_weak_partial_chain_cat R m U hU _ _ _ _ _ hBefore hAfter) hPerm).
Qed.
End BoundaryNormalPartialChain.
