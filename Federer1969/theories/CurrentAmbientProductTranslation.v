(** Federer (1969), 4.3.20, p. 461. The Cartesian
    product of the translated factors is the translation by
    their ordered pair, using the product current of 4.1.8,
    p. 361, and the proper pushforward of 4.1.7, p. 359. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassZeroTopology EuclideanAdditiveGroup EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanCartesianMap CurrentSpaces CurrentTranslations CurrentWholeTranslation
  CurrentCartesianDomain CurrentCartesianMapClass CurrentCartesianMapPullback CurrentCartesianProductSealed
  CurrentAmbientCartesianProduct CurrentCartesianProductSupportProperPushforward
  CurrentDomainTransport CurrentProperSupport CurrentProperSupportDomain CurrentInvertibleMapProperSupport CurrentProperMapTransport
  CurrentProperSupportMapAgreement CurrentPushforwardSealed CurrentPushforwardMapAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientProductTranslation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation d := (m+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation tau i := (@euclidean_translation R i).
Local Notation tr i j a T := (@current_translation_pushforward R h2 i j a T).
Local Notation AB := (@euclidean_cartesian_set R m n (Full m) (Full n)).
Local Notation hAB := (@current_cartesian_domain_open R m n (Full m) (Full n) (hFull m) (hFull n)).
Local Notation eAB := (@current_cartesian_full_domain R m n).
Local Notation Car k := (@current_space R h2 d AB hAB k).
Local Notation TrC k := (@current_domain_transport R h2 d AB hAB (Full d) eAB (hFull d) k).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation join := (@euclidean_block_join R m n).
Local Notation split_block := (@euclidean_block_split R m n).

(** Source for [euclidean_cartesian_translation_map]: the
    simultaneous translation in Federer 4.3.20, p. 461. *)
Lemma euclidean_cartesian_translation_map (a : X m) (b : X n) x :
  @euclidean_cartesian_map R m n m n (tau m a) (tau n b) x = tau d (join (a,b)) x.
Proof.
rewrite /euclidean_cartesian_map /euclidean_translation.
have e : (a+(split_block x).1,b+(split_block x).2) = (a,b) + split_block x by [].
rewrite e (linD (@euclidean_block_join_linear R m n)).
by rewrite euclidean_block_splitK.
Qed.

Variables (a : X m) (b : X n).
Local Notation F := (@euclidean_cartesian_map R m n m n (tau m a) (tau n b)).
Local Notation G := (@euclidean_cartesian_map R m n m n (tau m (-a)) (tau n (-b))).
Local Notation Class i z := (@current_translation_smooth R i z).
Local Definition cartesian_translation_smooth (y : X m) (z : X n) :=
  @current_cartesian_map_on_open_product_smooth R m n m n
    (tau m y) (tau n z) (Class m y) (Class n z) (Full m) (Full n) (hFull m) (hFull n).
Local Notation ClassAB := cartesian_translation_smooth.
Local Notation OldRange y z := (fun w hw => @current_cartesian_map_domain_image R m n m n
  (Full m) (Full n) (Full m) (Full n) (tau m y) (tau n z) (Range m) (Range n) w hw).
Local Notation WholeT := (tau d (join (a,b))).
Local Notation Along k T := (@is_current_proper_on_support R h2 d d k (Full d) (hFull d) (Full d)
  T F (Range d)).

Local Lemma cartesian_translation_cancel : cancel F G.
Proof.
move=> w; apply: (can_inj (@euclidean_block_splitK R m n)).
rewrite !euclidean_cartesian_map_coordinates !current_whole_translationK.
by case: (split_block w).
Qed.

Local Lemma cartesian_translation_cancel_rev : cancel G F.
Proof.
move=> w; apply: (can_inj (@euclidean_block_splitK R m n)).
rewrite !euclidean_cartesian_map_coordinates /euclidean_translation !addrA !addrN !add0r.
by case: (split_block w).
Qed.

(** Source for [current_ambient_product_translate]: the
    block translation on the product current in Federer
    4.3.20, p. 461, with no compactness of the factors. *)
Theorem current_ambient_product_translate k l (S : C m k) (T : C n l) :
  tr d (k+l)%N (join (a,b)) (@current_ambient_cartesian_product R h2 m n k l S T) =
  @current_ambient_cartesian_product R h2 m n k l (tr m k a S) (tr n l b T).
Proof.
pose A := @CartesianCurrentProduct.value R h2 m n k l (Full m) (Full n) (hFull m) (hFull n) S T.
have hpF : @is_current_proper_on_support R h2 d d (k+l)%N AB hAB AB A F (OldRange a b).
  apply: (@current_invertible_map_proper_on_support R h2 d d (k+l)%N AB AB hAB
    A F G (OldRange a b) (OldRange (-a) (-b))).
  - by move=> w _; exact: cartesian_translation_cancel.
  - by move=> w _; exact: cartesian_translation_cancel_rev.
  - exact: norm_class_continuous (ClassAB (-a) (-b) 0%N).
have h := @current_cartesian_product_support_proper_pushforward R h2 m n m n
  (Full m) (Full n) (Full m) (Full n) (hFull m) (hFull n) (hFull m) (hFull n)
  (tau m a) (tau n b) (Class m a) (Class n b) (Range m) (Range n) k l S T
  (@current_translation_proper R h2 m k a S) (@current_translation_proper R h2 n l b T) hpF.
have eF : F=WholeT by apply: funext=> x; exact: euclidean_cartesian_translation_map.
have hFW : norm_class_all_orders (hN d) (hN d) (Full d) F.
  by rewrite eF; exact: (Class d (join (a,b))).
have hPW : Along (k+l)%N (TrC (k+l)%N A).
  apply: (@current_proper_support_map_agreement R h2 d d (k+l)%N (Full d) (Full d) (hFull d)
    (TrC (k+l)%N A) WholeT F (Range d) (Range d)).
  - by move=> w _; rewrite eF.
  - exact: current_translation_proper.
have hE := @current_proper_map_domain_transport R h2 d d AB AB hAB hAB F (OldRange a b) (ClassAB a b)
  (Full d) (Full d) (hFull d) (hFull d) eAB eAB (Range d) hFW (k+l)%N A hpF hPW.
have hTr := congr1 (TrC (k+l)%N) h.
rewrite hE in hTr.
have eI := @current_pushforward_map_agreement R h2 d d (k+l)%N (Full d) (Full d)
  (hFull d) (hFull d) F WholeT (Range d) (Range d) hFW (Class d (join (a,b)))
  (TrC (k+l)%N A) hPW (@current_translation_proper R h2 d (k+l)%N (join (a,b)) (TrC (k+l)%N A))
  (fun w _ => euclidean_cartesian_translation_map a b w).
rewrite eI in hTr.
have eS := Prop_irrelevance
  (@current_cartesian_factor_open_class R m m (Full m) (hFull m) (tau m a) (Class m a)) (Class m a).
have eT := Prop_irrelevance
  (@current_cartesian_factor_open_class R n n (Full n) (hFull n) (tau n b) (Class n b)) (Class n b).
rewrite eS eT in hTr.
exact hTr.
Qed.
End CurrentAmbientProductTranslation.
