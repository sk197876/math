(** Menne (2010), proof of Lemma 3.6, p. 382. Assemble the
    translated restrictions to the components of the open union.
    The mass is the sum of the component masses, and on a translated
    component the other pieces make no contribution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground NormMetricScaleContinuity MeasureUP MeasureBasic MeasurePushforward MeasureRestriction MeasureScaleIntegral.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardAmbientOpenRestriction AllardFiniteIntegralSum
  AllardLocalFiniteAmbient AllardVarifoldBlowup AllardFirstVariationFunctional AllardFirstVariationLocality.
From Menne2010 Require Import MultilayerPieceTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerTranslatedSum.
Variables (R : realType) (n k j : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (O : 'I_j -> set X) (shift : 'I_j -> E) (V : set GB -> \bar R).
Local Notation g i := (fun x : X => (x+shift i : X)).
Local Notation h i := (fun z : GB => ((g i z.1, z.2) : GB)).

Definition menne_translated_component (i : 'I_j) : set X := [set y | O i (y-shift i)].
Local Notation O' := menne_translated_component.

Definition menne_translated_piece (i : 'I_j) (A : set GB) : \bar R :=
  V ((h i @^-1` A) `&` (pi @^-1` O i)).
Local Notation W_ := menne_translated_piece.

Definition menne_translated_sum (A : set GB) : \bar R := (\sum_(i : 'I_j) W_ i A)%E.
Local Notation W := menne_translated_sum.

Lemma menne_translated_component_open i : open (O i) -> open (O' i).
Proof.
move=> open_i.
have continuous_back : continuous (fun y : X => (y-shift i : X)).
  apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
  by rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
exact: (@continuousP X X _).1 continuous_back _ open_i.
Qed.

Lemma menne_translated_component_preimage i x : O' i (g i x) <-> O i x.
Proof. by rewrite /menne_translated_component /mkset addrK. Qed.

Lemma menne_3_6_translated_piece_integral (i : 'I_j) :
  open (O i) -> is_integral_varifold V -> (V setT < +oo)%E ->
  is_integral_varifold (W_ i).
Proof.
move=> open_i integral_V finite_V.
have image x : O' i (allard_similarity 1 (-shift i) x) <-> O i x.
  by rewrite /allard_similarity scale1r opprK menne_translated_component_preimage.
pose local := @allard_ambient_open_restrict R n k (O i) V.
pose moved := @allard_local_similarity R n k 1 (-shift i) (O i) (O' i) image local.
have open_image := menne_translated_component_open open_i.
have integral_piece := @menne_3_6_similarity_piece_integral R n k (O i) (O' i) 1 (-shift i)
  ltr01 open_i open_image image V integral_V finite_V.
have equal : W_ i = allard_local_to_ambient moved.
  apply: funext=> A.
  rewrite /W_ (@menne_3_6_similarity_piece_value R n k (O i) (O' i) 1 (-shift i) image V A) expr1n mul1e.
  congr V; apply/seteqP; split=> z; move=> [in_A in_O]; split=> //;
    by move: in_A; rewrite /preimage /mkset /= /allard_bundle_similarity /allard_similarity scale1r opprK.
by rewrite equal.
Qed.

Theorem menne_3_6_translated_sum_integral :
  (forall i, open (O i)) -> is_integral_varifold V -> (V setT < +oo)%E ->
  is_integral_varifold W.
Proof.
move=> open_O integral_V finite_V.
apply: allard_finite_integral_varifold_sum=> i.
exact: menne_3_6_translated_piece_integral (open_O i) integral_V finite_V.
Qed.

Lemma menne_3_6_translated_sum_weight (A : set X) :
  varifold_weight W A = (\sum_(i : 'I_j) varifold_weight V ((g i @^-1` A) `&` O i))%E.
Proof.
rewrite /W varifold_weightE; apply: eq_bigr=> i _.
by rewrite /W_ varifold_weightE.
Qed.

Lemma menne_3_6_translated_sum_agrees (i : 'I_j) (A : set GB) :
  is_varifold V -> (forall l, i <> l -> O' i `&` O' l = set0) ->
  A `<=` pi @^-1` O' i -> W A = W_ i A.
Proof.
move=> is_V disjoint inside.
rewrite /W (bigD1 i) //=.
suff -> : (\sum_(l : 'I_j | l != i) W_ l A)%E = 0%E by rewrite adde0.
apply: big1=> l /eqP different.
have empty : (h l @^-1` A) `&` (pi @^-1` O l) = set0.
  apply/seteqP; split=> z; last by [].
  move=> [in_A in_O].
  have in_first := inside (h l z) in_A.
  have in_second := (menne_translated_component_preimage l z.1).2 in_O.
  have overlap : (O' i `&` O' l) (g l z.1) := conj in_first in_second.
  by move: overlap; rewrite (disjoint l (not_eq_sym different)).
by rewrite /W_ empty (measure_empty (varifold_measure is_V)).
Qed.

Lemma menne_3_6_translated_piece_blowup (i : 'I_j) :
  open (O i) -> is_varifold V -> (V setT < +oo)%E ->
  let cut := measure_restrict V (pi @^-1` O i) in
  is_varifold cut /\ W_ i = varifold_blowup cut (-shift i) 1.
Proof.
move=> open_i is_V finite_V cut.
pose local := @allard_ambient_open_restrict R n k (O i) V.
have is_local := allard_ambient_open_restrict_varifold open_i is_V.
have finite_local : (local setT < +oo)%E.
  rewrite /local allard_ambient_open_restrictE.
  exact: le_lt_trans (@measure_mono R GB V (varifold_measure is_V) _ _ (subsetT _)) finite_V.
have cut_equal : cut = allard_local_to_ambient local.
  by apply: funext=> A; rewrite /cut /measure_restrict /local allard_ambient_open_restrict_ambient setIC.
have is_cut : is_varifold cut by rewrite cut_equal;
  exact: (@allard_finite_local_to_ambient_varifold R n k (O i) local open_i is_local finite_local).
split; first exact: is_cut.
rewrite (@allard_blowup_similarity R n k 1 (-shift i) ltr01 cut is_cut).
apply: funext=> A.
rewrite /measure_scale /measure_pushforward expr1n mul1e /cut /measure_restrict setIC /W_.
congr V; apply/seteqP; split=> z; move=> [in_A in_O]; split=> //;
  by move: in_A; rewrite /preimage /mkset /= /allard_bundle_similarity /allard_similarity scale1r opprK.
Qed.

Lemma menne_3_6_translated_piece_variation (i : 'I_j) (G : set X) :
  open (O i) -> is_varifold V -> (V setT < +oo)%E ->
  open G -> G `<=` O' i ->
  (total_first_variation (W_ i) G <= total_first_variation V (g i @^-1` G))%E.
Proof.
move=> open_i is_V finite_V open_G inside.
pose cut := measure_restrict V (pi @^-1` O i).
have [is_cut equal] := @menne_3_6_translated_piece_blowup i open_i is_V finite_V.
have weight_agreement A : A `<=` pi @^-1` O i -> cut A = V A.
  by move=> A_O; rewrite /cut /measure_restrict (setIidr A_O).
have preimage_inside : g i @^-1` G `<=` O i.
  by move=> x near; apply/(menne_translated_component_preimage i x); exact: inside _ near.
have bound := @allard_blowup_open_variation R n k cut (-shift i) 1 G is_cut ltr01 open_G.
have preimage_equal : @allard_similarity R n 1 (-shift i) @^-1` G = g i @^-1` G.
  by apply/seteqP; split=> x; rewrite /preimage /mkset /= /allard_similarity scale1r opprK.
rewrite expr1n divr1 mul1e preimage_equal in bound.
rewrite equal.
rewrite -(@allard_first_variation_locality R n k cut V (O i) is_cut is_V open_i weight_agreement
  (g i @^-1` G) preimage_inside).
exact: bound.
Qed.

Theorem menne_3_6_translated_sum_variation (i : 'I_j) (G : set X) :
  (forall l, open (O l)) -> is_integral_varifold V -> (V setT < +oo)%E ->
  (forall l, i <> l -> O' i `&` O' l = set0) -> open G -> G `<=` O' i ->
  (total_first_variation W G <= total_first_variation V (g i @^-1` G))%E.
Proof.
move=> open_O integral_V finite_V disjoint open_G inside.
have integral_sum := menne_3_6_translated_sum_integral open_O integral_V finite_V.
have open_i := open_O i.
have open_O' := menne_translated_component_open open_i.
have is_V := integral_V.1.
have is_piece := (menne_3_6_translated_piece_integral open_i integral_V finite_V).1.
rewrite (@allard_first_variation_locality R n k W (W_ i) (O' i) integral_sum.1 is_piece open_O'
  (fun A => @menne_3_6_translated_sum_agrees i A is_V disjoint) G inside).
exact: menne_3_6_translated_piece_variation open_i is_V finite_V open_G inside.
Qed.

End MultilayerTranslatedSum.
