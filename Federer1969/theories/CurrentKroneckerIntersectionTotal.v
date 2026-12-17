(** Federer (1969), 4.3.20, p. 463. The total of the
    degree-zero original intersection equals the Kronecker index. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps AlternatingZero CurrentSpaces CurrentSupportGeometry
  CurrentDegreeTransport CurrentScalarCutoffs CurrentScalarSupportPlateau
  CurrentCompactSmoothValue CurrentCompactSmoothAlgebra CurrentCompactSmoothZero
  CurrentCompactCurrentArithmetic CurrentCompactZeroPushforwardTotal CurrentConstantFields
  CurrentContraction CurrentProperSupport CurrentPushforwardSealed CurrentPushforwardNormality
  CurrentEuclideanLinearSmooth CurrentLipschitzCompactImage
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth
  FlatCurrentsUP FlatCurrentFinite SmoothTestSpaces CurrentAmbientCartesianProduct
  CurrentLocalSupportSectionRecovery CurrentIntersectionMaps CurrentIntersectionSigns
  CurrentIntersectionDefinition CurrentKroneckerProductIndex CurrentKroneckerSlicePairing
  MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat MapSliceSmoothLimit SliceLocalFibreSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerIntersectionTotal.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation d := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hN i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i k := (@current_space R h2 i (U i) (hU i) k).
Local Notation spt i k := (@current_support R h2 i (U i) (hU i) k).
Local Notation Flat i k := (@is_flat_current R h2 i k (U i) (hU i)).
Local Notation Loc i k := (@is_locally_flat_current R h2 i k (U i) (hU i)).
Local Notation Cut k gamma T := (@current_contraction R h2 d 0%N k (U d) (hU d)
  (smooth_test_inclusion (@current_smooth_space_laws R h2 d (U d) (hU d) 0%N) gamma) T).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation smooth i j a := (@current_euclidean_linear_smooth R i j a (U i) (hU i)).
Local Notation lip i j a := (@map_slice_smooth_local_lipschitz R i j (U i) a (smooth i j a%function)).
Local Notation range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Proper i j k T a := (@is_current_proper_on_support R h2 i j k
  (U i) (hU i) (U j) T a (range i)).
Local Notation Push i j a T hT hp := (@CurrentLipschitzPushforward.value R h2 i j 0%N
  (U i) (U j) (hU i) (hU j) a (range i) (lip i j a) T hT hp).
Local Notation Law i j a T hT hp := (@CurrentLipschitzPushforward.laws R h2 i j 0%N
  (U i) (U j) (hU i) (hU j) a (range i) (lip i j a) T hT hp).
Local Notation SmoothPush i j a T hp := (@CurrentPushforward.value R h2 i j 0%N
  (U i) (U j) (hU i) (hU j) T a (range i) (smooth i j a%function) hp).
Local Notation At P hP Z := (@is_map_slice_at R h2 d n 0%N
  (U d) (hU d) f (lip d n f) P hP 0 Z).
Local Notation LocalAt P hP Z := (@is_map_slice_local_at R h2 d n 0%N
  (U d) (hU d) f (lip d n f) P hP 0 Z).
Local Notation total i T hT := (@current_compact_total R h2 i (U i) (hU i) T hT).
Local Notation Pair k l e S T := (@current_degree_transport R h2 d (U d) (hU d)
  (k+l)%N n e (@current_ambient_cartesian_product R h2 n n k l S T)).

Local Lemma current_kronecker_slice_congruence (P P' : C d n) (hP : Flat d n P)
    (hP' : Flat d n P') (Z Z' : C d 0%N) :
  P' = P -> Z' = Z -> At P' hP' Z' -> At P hP Z.
Proof.
move=> eP eZ; subst P' Z'.
by rewrite (Prop_irrelevance hP' hP).
Qed.

(** Source for [current_kronecker_compact_slice_agreement]:
    the slice of a compact flat current defined by all scalar
    cutoffs in Federer 4.3.1, p. 437, gives the compact slice
    there. Choose the cutoff equal to one near the source
    support and hence near the slice support. *)
Lemma current_kronecker_compact_slice_agreement (P : C d n)
    (hP : Flat d n P) (hL : Loc d n P) (Z : C d 0%N) :
  LocalAt P hL Z -> At P hP Z.
Proof.
move=> hZ.
have [K hK] := hP.
have hPK := @flat_current_supported_support R h2 d n (U d) (hU d) K P hK.
have hF := @slice_local_fibre_support R h2 d n 0%N f (lip d n f) P hL 0 Z hZ.
have [gamma [W [hW [hKW [hWU hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 d (U d) (hU d) K.
have hPW := subset_trans hPK hKW.
have hZW : spt d 0%N Z `<=` W := fun x hx => hPW x (hF x hx).2.
have eP := @current_scalar_support_plateau R h2 d n (U d) (hU d) P
  (smooth_test_inclusion (@current_smooth_space_laws R h2 d (U d) (hU d) 0%N) gamma)
  W hW hPW hWU hOne.
have eZ := @current_scalar_support_plateau R h2 d 0%N (U d) (hU d) Z
  (smooth_test_inclusion (@current_smooth_space_laws R h2 d (U d) (hU d) 0%N) gamma)
  W hW hZW hWU hOne.
exact: (@current_kronecker_slice_congruence P (Cut n gamma P) hP (hL gamma)
  Z (Cut 0%N gamma Z) (esym eP) (esym eZ) (hZ gamma)).
Qed.

(** Source for [federer_4_3_20_kronecker_intersection_total]:
    \((S\cap T)(1)=c\), Federer 4.3.20, p. 463. The
    diagonal equation on p. 460 uses the sign \((-1)^l\)
    in complementary degrees. The section recovery of
    4.1.15, pp. 371–373, gives compact support of the
    intersection, and the original projection formula
    of 4.1.8, p. 361, preserves its total. *)
Theorem federer_4_3_20_kronecker_intersection_total k l (e : (k+l=n)%N)
    (S : C n k) (T : C n l) (hP : Flat d n (Pair k l e S T))
    (hL : Loc d n (Pair k l e S T)) (hp : Proper d n n (Pair k l e S T) f)
    c (Z : C d 0%N) (J : C n 0%N) :
  @is_current_kronecker_product_index R h2 n l (Pair k l e S T) hp c ->
  @is_current_intersection R h2 n k l 0%N e S T hL Z J ->
  exists hJ : @compact (M n) (spt n 0%N J), total n J hJ = c.
Proof.
move=> hc [hZ [_ [hJ [hpJ hDiag]]]].
pose P := Pair k l e S T.
have hAt := @current_kronecker_compact_slice_agreement P hP hL Z hZ.
have [hCZ hIndex] := @current_kronecker_zero_slice_total R h2 n l P hP hp c Z hc hAt.
pose s := (-1:R)^+l.
have eSign : (-1:R)^+((n+k) * l)%N = s.
  rewrite -e /s; exact: (@current_intersection_kronecker_sign R k l).
rewrite eSign in hDiag.
have hScaled := @current_compact_scaled_support R h2 d 0%N (U d) (hU d) Z s hCZ.
pose Jg := Push n d g J hJ hpJ.
have hCg : @compact (M d) (spt d 0%N Jg) by rewrite /Jg hDiag.
have [hpJ' [hpgJ hRecover]] := @current_local_support_section_recovery R h2 n d 0%N
  g p (lip n d g) (lip d n p) J hJ (fun x _ => current_intersection_diagonal_section x).
pose Jg' := Push n d g J hJ hpJ'.
pose hJg' := (Law n d g J hJ hpJ').1.
have hCg' : @compact (M d) (spt d 0%N Jg').
  rewrite /Jg' (@current_lipschitz_pushforward_proof_independent R h2 n d 0%N
    (U n) (U d) (hU n) (hU d) g (range n) (lip n d g) J hJ hJ hpJ' hpJ).
  exact: hCg.
have hC : @compact (M n) (spt n 0%N J).
  rewrite -hRecover (@current_lipschitz_pushforward_smooth R h2 d n 0%N
    (U d) (U n) (hU d) (hU n) p (range d) (lip d n p) (smooth d n p) Jg' hJg' hpgJ).
  exact: (@current_pushforward_compact_support R h2 d n (U d) (U n) (hU d) (hU n)
    p (range d) (smooth d n p) 0%N Jg' hpgJ hCg').
pose Q := SmoothPush n d g J hpJ.
have eQ : Q = s*:Z.
  rewrite /Q -(@current_lipschitz_pushforward_smooth R h2 n d 0%N
    (U n) (U d) (hU n) (hU d) g (range n) (lip n d g) (smooth n d g) J hJ hpJ).
  exact hDiag.
have hCQ : @compact (M d) (spt d 0%N Q) by rewrite eQ.
have eTotal := @current_compact_zero_pushforward_total R h2 n d g (smooth n d g) J hpJ hC hCQ.
have eAct := @current_compact_smooth_congruence R h2 d 0%N (U d) (hU d)
  Q (s*:Z) hCQ hScaled eQ.
have h0 := @current_compact_zero_support R h2 d 0%N (U d) (hU d).
have hSum := @current_compact_linear_support R h2 d 0%N (U d) (hU d) s Z 0 hCZ h0.
pose one := @current_constant_form R h2 d (U d) (hU d) 0%N (@zero_form R (X d) R^o 1).
have hLin := @current_compact_smooth_linear R h2 d 0%N (U d) (hU d) s Z 0 hCZ h0 hSum one.
rewrite (@current_compact_smooth_congruence R h2 d 0%N (U d) (hU d)
  (s*:Z+0) (s*:Z) hSum hScaled (addr0 _))
  (@current_compact_smooth_zero R h2 d 0%N (U d) (hU d) 0 h0 (erefl _) one) addr0 in hLin.
exists hC; rewrite -eTotal /current_compact_total eAct hLin.
exact hIndex.
Qed.
End CurrentKroneckerIntersectionTotal.
