(** Menne (2010), proof of Lemma 3.6, p. 382. A piece is the
    restriction to an open component of the unit ball union.
    Similarities of each piece preserve integrality and multiply
    the weight by the dimensional power of the scale. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward MeasureScaleIntegral.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardLocalFiniteAmbientIntegral
  AllardAmbientOpenRestriction AllardVarifoldScalings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PieceTransport.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U U' : set X) (c : R) (a : E).
Local Notation f := (@allard_similarity R n c a).
Local Notation fs := (@allard_bundle_similarity R n k c a).
Hypotheses (c0 : 0 < c) (open_U : open U) (open_U' : open U') (image_U : forall x, U' (f x) <-> U x).
Variable V : set GB -> \bar R.
Hypotheses (integral_V : is_integral_varifold V) (finite_V : (V setT < +oo)%E).
Local Notation piece := (@allard_ambient_open_restrict R n k U V).
Local Notation image := (@allard_local_similarity R n k c a U U' image_U piece).

Lemma menne_3_6_similarity_piece_value (A : set GB) :
  allard_local_to_ambient image A = ((c^+k)%:E * V ((fs @^-1` A) `&` (pi @^-1` U)))%E.
Proof.
rewrite /allard_local_to_ambient /allard_local_similarity /measure_scale /measure_pushforward
  allard_ambient_open_restrictE.
congr (_ * V _)%E; apply/seteqP; split=> z.
- move=> [w in_A <-].
  split; first exact: in_A.
  exact: set_valP w.
- move=> [in_A in_U].
  by exists (SigSub (mem_set in_U)).
Qed.

Theorem menne_3_6_similarity_piece_integral : is_integral_varifold (allard_local_to_ambient image).
Proof.
have integral_piece := allard_ambient_open_restrict_integral open_U integral_V.
have integral_image := @allard_local_similarity_integral R n k c a c0 U U' image_U open_U' piece integral_piece.
apply: (@allard_finite_local_to_ambient_integral R n k U' image open_U' integral_image).
have mass : image setT = allard_local_to_ambient image setT.
  by rewrite /allard_local_to_ambient /measure_pushforward preimage_setT.
rewrite mass menne_3_6_similarity_piece_value.
have below : (V ((fs @^-1` setT) `&` (pi @^-1` U)) <= V setT)%E.
  exact: (@measure_mono R GB V (varifold_measure integral_V.1) _ _ (subsetT _)).
have mass_finite := le_lt_trans below finite_V.
by apply: lte_mul_pinfty=> //; rewrite lee_fin exprn_ge0 ?ltW.
Qed.

End PieceTransport.
