(** MK2, Lemma 6.21(b), pp. 22–23. The coordinate product rule
    indexed by the two increasing blocks of a shuffle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology fingroup perm.
From Federer Require Import ExteriorIndices Shuffles Hom GrassmannAbbreviations
  EuclideanInnerProduct ScalarInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP InnerProductUP NormBoundedLinearTopology NormRegularityLinearMaps
  NormDifferentialUP NormRegularity NormRegularityOperations NormRegularityBilinear
  NormRegularityFiniteSum RegularityStatement RegularityJetPartials
  RegularityOmegaClasses RegularityLinearCalculus RegularityLinearStep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateSelection.
Variable m : nat.

(** The chosen positions are retained in their order, even when two
    positions carry the same coordinate letter. *)
Fixpoint mk2_6_21_selected_word (s : seq 'I_m) :
    selection_index (size s) -> seq 'I_m :=
  match s as t return selection_index (size t) -> seq 'I_m with
  | [::] => fun _ => [::]
  | i :: t => fun b =>
      if b.1 then i :: @mk2_6_21_selected_word t b.2
      else @mk2_6_21_selected_word t b.2
  end.
Arguments mk2_6_21_selected_word s b : clear implicits.

Lemma mk2_6_21_selected_word_size s b :
  size (mk2_6_21_selected_word s b) = size (selected_indices (size s) b).
Proof.
elim: s b=> [|i s ih] b //=.
by case: (b.1); rewrite /= size_map ih.
Qed.

(** The positions selected by Federer 1.3.3 give the same subword. *)
Lemma mk2_6_21_selected_word_positions s b :
  mk2_6_21_selected_word s b =
    [seq tnth (@Tuple (size s) 'I_m s (eqxx (size s))) i | i <- selected_indices (size s) b].
Proof.
elim: s b=> [|i s ih] b //=.
have e : (fun j : 'I_(size s) => tnth (@Tuple (size (i::s)) 'I_m (i::s) (eqxx (size (i::s)))) (lift ord0 j)) =
    (fun j => tnth (@Tuple (size s) 'I_m s (eqxx (size s))) j).
  apply: funext=> j.
  by rewrite !(tnth_nth i) lift0.
have eTail : mk2_6_21_selected_word s b.2 =
    [seq tnth (@Tuple (size (i::s)) 'I_m (i::s) (eqxx (size (i::s)))) j
      | j <- map (lift ord0) (selected_indices (size s) b.2)].
  rewrite ih -map_comp; apply: eq_map=> j.
  exact: esym (congr1 (fun F => F j) e).
case: (b.1)=> /=; rewrite -eTail //.
Qed.
End CoordinateSelection.

Section CoordinateProduct.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hS := (@scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (inner_norm_real_norm hS).
Local Notation GA := (@scalar_absolute_value_norm R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x.
Local Notation P := (regularity_partial hS U).
Local Notation W s b := (@mk2_6_21_selected_word m s b).
Local Notation F b := (selection_flip _ b).

Local Lemma scalar_partial_nil f x : U x -> P f [::] x = f x.
Proof. by move=> hx; apply: regularity_partial_value; split. Qed.

(** Source for [mk2_6_21_coordinate_leibniz]: the product rule used
    in the last paragraph of the proof of Lemma 6.21, p. 23.
    Appending a derivative to the evaluation operator amounts to
    assigning its coordinate to one of the two factors. *)
Lemma mk2_6_21_coordinate_leibniz (f g : X -> R^o) (s : seq 'I_m) x :
  norm_class GX GS U f (size s) -> norm_class GX GS U g (size s) -> U x ->
  P (fun z => f z * g z) s x =
    \sum_(b : selection_index (size s))
      P f (W s b) x * P g (W s (F b)) x.
Proof.
elim: s x=> [|i s ih] x hf hg hx.
  rewrite scalar_partial_nil //.
  rewrite (big_pred1 tt); last by case.
  by rewrite !scalar_partial_nil.
have hF : norm_class GX GA U f (size s).+1 by apply/regularity_scalar_class.
have hProd : norm_class GX GS U (fun z => f z * g z) (size s).+1.
  exact: norm_class_scalar_product hF hg.
pose terms (b : selection_index (size s)) z := P f (W s b) z * P g (W s (F b)) z.
have hSize b : (size (W s b) <= size s)%N.
  by rewrite mk2_6_21_selected_word_size; exact: selected_size.
have hPartial t (f0 : X -> R^o) : (size t <= size s)%N ->
    norm_class GX GS U f0 (size s).+1 -> norm_class GX GS U (P f0 t) 1.
  move=> ht hf0; apply: regularity_partial_seq_class.
  apply: norm_class_lower hf0; rewrite addn1.
  change ((size t) < (size s).+1)%N.
  by rewrite ltnS.
have hPf b := hPartial (W s b) f (hSize b) hf.
have hPg b := hPartial (W s (F b)) g (hSize _) hg.
have hTerms b : norm_class GX GS U (terms b) 1.
  apply: norm_class_scalar_product (hPg b).
  by apply/regularity_scalar_class.
have hSum := norm_class_finite_sum hU hTerms.
have hAgreement z : U z -> \sum_b terms b z = P (fun w => f w * g w) s z.
  move=> hz; symmetry.
  exact: (ih z (norm_class_lower (leqnSn _) hf) (norm_class_lower (leqnSn _) hg) hz).
rewrite (regularity_partial_cons i hProd hx).
rewrite -(regularity_partial_agree i hAgreement hSum hx).
rewrite (regularity_partial_sum i hU hTerms hx).
have hTerm b : P (terms b) [:: i] x =
    P f (i :: W s b) x * P g (W s (F b)) x +
    P f (W s b) x * P g (i :: W s (F b)) x.
  rewrite /terms (regularity_partial_product i (hPf b) (hPg b) hx).
  have hOrder t : ((size (W s t)).+1 <= (size s).+1)%N.
    change (size (W s t) < (size s).+1)%N.
    by rewrite ltnS hSize.
  have hf' := norm_class_lower (hOrder b) hf.
  have hg' := norm_class_lower (hOrder (F b)) hg.
  by rewrite -(regularity_partial_cons i hf' hx) -(regularity_partial_cons i hg' hx).
rewrite (eq_bigr _ (fun b _ => hTerm b)).
rewrite big_split.
transitivity (\sum_(a : bool) \sum_(b : selection_index (size s))
  P f (W (i::s) (a,b)) x * P g (W (i::s) (selection_flip (size (i::s)) (a,b))) x).
  by rewrite big_bool.
exact: pair_bigA.
Qed.
(** The same product rule indexed by the shuffles of the coordinate
    positions, using Federer's bijection with selections. *)
Lemma mk2_6_21_coordinate_leibniz_shuffles (f g : X -> R^o) (s : seq 'I_m) x :
  norm_class GX GS U f (size s) -> norm_class GX GS U g (size s) -> U x ->
  let t := @Tuple (size s) 'I_m s (eqxx (size s)) in
  P (fun z => f z * g z) s x =
    \sum_(p : shuffle_index (size s))
      P f [seq tnth t i | i <- take (val (val p).1) (permutation_sequence (val p).2)] x *
      P g [seq tnth t i | i <- drop (val (val p).1) (permutation_sequence (val p).2)] x.
Proof.
move=> hf hg hx.
have hb : bijective (@shuffle_selection (size s)).
  exists (@selection_shuffle (size s));
    [exact: shuffle_selectionK | exact: selection_shuffleK].
rewrite (mk2_6_21_coordinate_leibniz hf hg hx)
  (reindex (@shuffle_selection (size s)) (onW_bij _ hb)).
apply: eq_bigr=> p _.
by rewrite !mk2_6_21_selected_word_positions shuffle_selection_left shuffle_selection_right.
Qed.

(** Scalar evaluations in the shuffle formula may be expanded in a
    finite basis before or after taking the ordered partial. *)
Lemma mk2_coordinate_partial_linear_sum (I : finType) (c : I -> R)
    (f : I -> X -> R^o) (s : seq 'I_m) x :
  (forall j, norm_class GX GS U (f j) (size s)) -> U x ->
  P (fun z => \sum_j c j *: f j z) s x = \sum_j c j *: P (f j) s x.
Proof.
elim: s x=> [|i s ih] x hf hx.
  rewrite scalar_partial_nil //; apply: eq_bigr=> j _.
  by rewrite scalar_partial_nil.
have hSum : norm_class GX GS U (fun z => \sum_j c j *: f j z) (size s).+1.
  apply: norm_class_finite_sum=> // j.
  exact: norm_class_scale (hf j).
have hF j : norm_class GX GS U (P (f j) s) 1.
  by apply: regularity_partial_seq_class; rewrite addn1.
have hScaled j : norm_class GX GS U (fun z => c j *: P (f j) s z) 1.
  exact: norm_class_scale (hF j).
have hClass := norm_class_finite_sum hU hScaled.
have hI z : U z -> \sum_j c j *: P (f j) s z = P (fun v => \sum_j c j *: f j v) s z.
  by move=> hz; symmetry; exact: (ih z (fun j => norm_class_lower (leqnSn _) (hf j)) hz).
rewrite (regularity_partial_cons i hSum hx).
rewrite -(regularity_partial_agree i hI hClass hx) (regularity_partial_sum i hU hScaled hx).
apply: eq_bigr=> j _.
by rewrite (regularity_partial_scale (c j) i (hF j) hx) -(regularity_partial_cons i (hf j) hx).
Qed.
End CoordinateProduct.

Section CoordinateLinearMap.
Variables (R : realType) (m : nat) (Y : lmodType R) (Q : Y -> Y -> R).
Hypothesis hY : is_inner_product Q.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hS := (@scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (inner_norm_real_norm hS).
Variable U : set X.
Local Notation D := (regularity_partial hY U).
Local Notation P := (regularity_partial hS U).

Lemma mk2_coordinate_partial_hom (L : Hom Y R^o) (f : X -> Y) s x :
  norm_bounded_linear (inner_norm hY) (inner_norm hS) L ->
  norm_class GX GY U f (size s) -> U x ->
  P (fun z => L (f z)) s x = L (D f s x).
Proof.
move=> hL; elim: s x=> [|i s ih] x hf hx.
  rewrite scalar_partial_nil //.
  have e : D f [::] x = f x by apply: regularity_partial_value; split.
  by rewrite e.
have hC : norm_class GX GS U (fun z => L (f z)) (size s).+1.
  exact: norm_class_postcompose_linear hL hf.
have hD : norm_class GX GY U (D f s) 1.
  by apply: regularity_partial_seq_class; rewrite addn1.
have hC' : norm_class GX GS U (fun z => L (D f s z)) 1.
  exact: norm_class_postcompose_linear hL hD.
have hA z (hz : U z) : L (D f s z) = P (fun y => L (f y)) s z.
  by symmetry; exact: (ih z (norm_class_lower (leqnSn _) hf) hz).
rewrite (regularity_partial_cons i hC hx).
rewrite -(regularity_partial_agree i hA hC' hx) (regularity_partial_hom i hL hD hx).
by rewrite -(regularity_partial_cons i hf hx).
Qed.

Lemma mk2_coordinate_partial_agreement (f g : X -> Y) s x :
  (forall z, U z -> f z = g z) -> norm_class GX GY U f (size s) -> U x ->
  D f s x = D g s x.
Proof.
move=> hA; elim: s x=> [|i s ih] x hf hx.
  have eF : D f [::] x = f x by apply: regularity_partial_value; split.
  have eG : D g [::] x = g x by apply: regularity_partial_value; split.
  by rewrite eF eG hA.
have hg : norm_class GX GY U g (size s).+1 := norm_class_domain_agreement hA hf.
have hF : norm_class GX GY U (D f s) 1.
  by apply: regularity_partial_seq_class; rewrite addn1.
rewrite (regularity_partial_cons i hf hx) (regularity_partial_cons i hg hx).
apply: regularity_partial_agree hF hx=> z hz.
exact: (ih z (norm_class_lower (leqnSn _) hf) hz).
Qed.
End CoordinateLinearMap.
