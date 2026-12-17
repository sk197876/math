(** Federer (1969), 4.3.20, p. 461. For almost every pair of
    translations, translate the original (b-a)-slice to the
    zero slice of the translated product. The signed zero
    slice is the diagonal image of the intersection. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanAdditiveGroup EuclideanBlockCoordinates EuclideanCartesianMap
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic ProductMeasure
  LipschitzUP LipschitzBasic CurrentSpaces CurrentTranslationLocallyFlat CurrentTranslations
  CurrentWholeTranslation CurrentProperSupport CurrentPushforwardSealed CurrentProperMapTransport
  CurrentDegreeTransport CurrentAmbientCartesianProduct CurrentAmbientProductTranslation
  CurrentEuclideanLinearSmooth CurrentLipschitzPushforwardSealed
  FlatCurrentsUP MapSliceDefinition MapSliceLocalFlat MapSliceSmoothLimit SliceLocalFlatAlmost
  SliceLocalIsometricCovariance EuclideanDifferenceConull CurrentIntersectionMaps CurrentIntersectionDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionTranslation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k l d : nat.
Variable e : (k+l = d+n)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i j := (@current_space R h2 i (U i) (hU i) j).
Local Notation Loc i j := (@is_locally_flat_current R h2 i j (U i) (hU i)).
Local Notation tr i j a T := (@current_translation_pushforward R h2 i j a T).
Local Notation trP i j a T := (@current_translation_proper R h2 i j a T).
Local Notation tau i := (@euclidean_translation R i).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Definition intersection_linear_lipschitz i j (F : Hom (X i) (X j)) :=
  @map_slice_smooth_local_lipschitz R i j (U i) F
    (@current_euclidean_linear_smooth R i j F (U i) (hU i)).
Local Notation lp := (@intersection_linear_lipschitz).
Local Notation Join := (@euclidean_block_join R n n).
Local Notation Deg := (@current_degree_transport R h2 M (U M) (hU M) (k+l)%N (d+n)%N e).
Local Notation Both S T := (@current_ambient_cartesian_product R h2 n n k l S T).
Local Notation Pair S T := (Deg (Both S T)).
Local Notation Has P hP z Z := (@is_map_slice_local_at R h2 M n d (U M) (hU M) f (lp M n f) P hP z Z).
Local Notation Intersection S T := (@is_current_intersection R h2 n k l d e S T).
Local Notation gdProper Q := (@is_current_proper_on_support R h2 n M d (U n) (hU n) (U M) Q g (Range n)).
Local Notation diag_image Q hQ hp := (@CurrentLipschitzPushforward.value R h2 n M d
  (U n) (U M) (hU n) (hU M) g (Range n) (lp n M g) Q hQ hp).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation σ := ((-1:R)^+((n + k) * l)%N).

Local Lemma intersection_translation_difference (a b : X n) w :
  f (tau M (Join (a,b)) w) = tau n (a-b) (f w).
Proof.
rewrite -(@euclidean_block_splitK R n n w).
case: (@euclidean_block_split R n n w)=> x y.
rewrite -(@euclidean_cartesian_translation_map R n n a b) /euclidean_cartesian_map
  euclidean_block_joinK !current_intersection_differenceE /euclidean_translation.
by rewrite opprD addrACA.
Qed.

Local Lemma intersection_translation_product a b (S : C n k) (T : C n l) :
  tr M (d+n)%N (Join (a,b)) (Pair S T) =
  Pair (tr n k a S) (tr n l b T).
Proof.
pose w := Join (a,b).
have h := @current_proper_map_degree_transport R h2 M M (U M) (U M) (hU M) (hU M)
  (tau M w) (Range M) (@current_translation_smooth R M w) (k+l)%N (d+n)%N e
  (Both S T) (trP M (k+l)%N w (Both S T)) (trP M (d+n)%N w (Pair S T)).
change (Deg (tr M (k+l)%N w (Both S T)) = tr M (d+n)%N w (Pair S T)) in h.
exact: (etrans (esym h) (congr1 Deg (@current_ambient_product_translate R h2 n n a b k l S T))).
Qed.

Local Lemma intersection_translation_level z : tau n (-z) z=0.
Proof. by rewrite /euclidean_translation addNr. Qed.

(** Source for [federer_4_3_20_intersection_translation]: the
    almost-everywhere translate on p. 461. The degree equation
    is the dimension condition from p. 460. *)
Theorem federer_4_3_20_intersection_translation (S : C n k) (T : C n l)
    (hP : Loc M (d+n)%N (Pair S T)) :
  measure_almost_everywhere (product_measure hLeb hLeb) [set y : (IT n * IT n)%type |
    let a := y.1 in let b := y.2 in
    exists (Z W : C M d) (Q : C n d)
      (hST : Loc M (d+n)%N (Pair (tr n k a S) (tr n l b T))),
      Has (Pair S T) hP (b-a) Z /\
      Intersection (tr n k a S) (tr n l b T) hST W Q /\
      exists (hQ : Loc n d Q) (hp : gdProper Q),
        diag_image Q hQ hp = σ *: tr M d (Join (a,b)) Z].
Proof.
have hAE := @slice_local_flat_almost R h2 M n d (U M) (hU M) f (lp M n f) (Pair S T) hP.
have hPair := @euclidean_difference_pullback_conull R n _ hAE.
apply: (measure_almost_everywhere_mono (product_measure_is_measure hLeb hLeb) _ hPair).
case=> a b hAB.
have [hZ hZL] := hAB.
pose z := b-a.
pose Z := @map_slice_local R h2 M n d (U M) (hU M) f (lp M n f) (Pair S T) hP z.
pose w := Join (a,b).
pose S' := tr n k a S.
pose T' := tr n l b T.
have eP : tr M (d+n)%N w (Pair S T) = Pair S' T' := intersection_translation_product a b S T.
have hST : Loc M (d+n)%N (Pair S' T').
  by rewrite -eP; exact: current_translation_locally_flat.
pose H := tau n (a-b).
pose I := tau n (-(a-b)).
have hLeft : cancel H I := @current_whole_translationK R n (a-b).
have hRight : cancel I H.
  move=> x; have h := @current_whole_translationK R n (-(a-b)) x.
  by rewrite opprK in h.
pose W := tr M d w Z.
have hWL : Loc M d W := @current_translation_locally_flat R h2 M w d Z hZL.
have h := @slice_local_isometric_covariance R h2 M n d
  (tau M w) (@current_translation_smooth R M w)
  (metric_lipschitz_is_local (@current_whole_translation_lipschitz R M w))
  (@current_whole_translation_proper R M w) (fun j A => @current_translation_proper R h2 M j w A)
  H I (@current_whole_translation_lipschitz R n (a-b)) hLeft hRight
  (@current_whole_translation_dist R n (a-b)) 1 (@current_whole_translation_sign R n (a-b))
  f f (lp M n f) (lp M n f) (@intersection_translation_difference a b)
  (Pair S T) (Pair S' T') hP hST eP z Z hZ.
have eH : H z=0.
  have eZ : a-b = -z by rewrite /z opprB.
  by rewrite /H eZ intersection_translation_level.
rewrite eH scale1r in h.
have [Q [hQ _]] := @federer_4_3_20_intersection R h2 n k l d e S' T' hST W h hWL.
exists Z,W,Q,hST; split; first exact hZ.
split; first exact hQ.
exact hQ.2.2.
Qed.
End CurrentIntersectionTranslation.
