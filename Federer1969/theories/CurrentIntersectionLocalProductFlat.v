(** Federer (1969), 4.3.20, p. 461. The Cartesian product of
    a locally flat current with a smooth Lebesgue current is
    locally flat, by the normal-factor product law of 4.1.12,
    p. 369, and the germ criterion of p. 368. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCartesianMap EuclideanBlockLinearMaps EuclideanCartesianSwapLinear AlternatingForms
  CurrentSpaces CurrentDegreeTransport CurrentDomainTransport CurrentBoundary
  CurrentVectorSpaces CurrentIntegrationCriterion CurrentRepresentableLinear
  CurrentSmoothLebesgue CurrentSmoothLebesgueFullRepresentation CurrentSmoothLebesgueBoundary
  CurrentCartesianDomain CurrentCartesianCompact CurrentCartesianProductSealed
  CurrentAmbientCartesianProduct CurrentAmbientCartesianSupport CurrentSupportLinearUnion FlatCurrentCartesianNormalFactor
  CurrentAmbientProperProductSwap FlatCurrentsUP FlatCurrentUnion FlatCurrentFinite
  NormalCurrentsUP LocallyFlatPointCriterion LocallyNormalScalarContraction
  CurrentContraction CurrentSupportAgreement CurrentSupportGeometry CurrentScalarCutoffs SmoothTestSpaces SmoothCompactSet
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentLipschitzPushforwardSmooth CurrentPushforwardSealed
  MapSliceLocalFlat MapSliceContractionLaw MapSliceSmoothLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionLocalProductFlat.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i k := (@current_space R h2 i (U i) (hU i) k).
Local Notation Ev i k := (@current_value R h2 i (U i) (hU i) k).
Local Notation Spt i k := (@current_support R h2 i (U i) (hU i) k).
Local Notation Flat i k := (@is_flat_current R h2 i k (U i) (hU i)).
Local Notation Loc i k := (@is_locally_flat_current R h2 i k (U i) (hU i)).
Local Notation Nor k := (@is_normal_current R h2 n (U n) (hU n) k).
Local Notation LNor k := (@is_locally_normal_current R h2 n (U n) (hU n) k).
Local Notation L j := (@current_smooth_lebesgue_map R h2 n j).
Local Notation V j := (@current_vector_smooth_space R h2 n (U n) (hU n) j).
Local Notation Prod j k := (@current_ambient_cartesian_product R h2 n n j k).
Local Notation AB := (@euclidean_cartesian_set R n n (U n) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R n n (U n) (U n) (hU n) (hU n)).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation w := (@euclidean_cartesian_swap_map R n n).
Local Notation rw := (fun (_ : X M) (_ : True) => (Logic.I : True)).
Local Notation hw := (@euclidean_cartesian_swap_smooth R n n (U M) (hU M)).
Local Notation hwLip := (@map_slice_smooth_local_lipschitz R M M (U M) w hw).
Local Notation Cut := (smooth_test_inclusion (@current_smooth_space_laws R h2 n (U n) (hU n) 0%N)).
Local Notation contract k gamma := (@current_contraction R h2 n 0%N k (U n) (hU n) (Cut gamma)).

Local Lemma intersection_flat_domain_transport (A B : set (X M)) (e : A=B)
    (hA : forall x, A x -> norm_domain_interior (N M) A x)
    (hB : forall x, B x -> norm_domain_interior (N M) B x)
    d (P : @current_space R h2 M A hA d) :
  @is_flat_current R h2 M d A hA P ->
  @is_flat_current R h2 M d B hB (@current_domain_transport R h2 M A hA B e hB d P).
Proof.
case: B / e in hB *.
have h : hB = hA := Prop_irrelevance _ _.
subst hB.
by rewrite current_domain_transport_refl.
Qed.

Local Lemma intersection_flat_degree_transport a b (e : a=b) (P : C M a) :
  Flat M a P -> Flat M b (@current_degree_transport R h2 M (U M) (hU M) a b e P).
Proof. by case: b / e. Qed.

Local Lemma intersection_flat_normal_product k l (S : C n k) (T : C n l) :
  Flat n k S -> Nor l T -> Flat M (l+k)%N (Prod l k T S).
Proof.
move=> [K hK] hT.
pose A := @Build_smooth_compact_set R (X n) (N n) (hN n) (U n)
  (Spt n l T) (subsetT _) hT.2.
pose P := @euclidean_cartesian_set R n n (smooth_compact_carrier A) (smooth_compact_carrier K).
have hP : @compact (XT M) P := @current_cartesian_compact R n n _ _
  (smooth_compact_is_compact A) (smooth_compact_is_compact K).
have hABP : P `<=` AB by move=> z _; split.
pose B := @Build_smooth_compact_set R (X M) (N M) (hN M) AB P hABP hP.
have hFlat := @flat_current_cartesian_normal_factor R h2 n n l k
  (U n) (U n) (hU n) (hU n) A K B erefl T S (conj hT (subset_refl _)) hK.
apply: (@intersection_flat_domain_transport AB (U M) (@current_cartesian_full_domain R n n)
  hAB (hU M) (l+k)%N).
exists B; exact: hFlat.
Qed.

(** Source for [current_intersection_normal_flat_product]: the
    normal-factor Cartesian product of Federer 4.1.12, p. 369,
    using the original signed product interchange of 4.1.8,
    p. 361, when the normal factor is on the right. *)
Lemma current_intersection_normal_flat_product k l (S : C n k) (T : C n l) :
  Flat n k S -> Nor l T -> Flat M (k+l)%N (Prod k l S T).
Proof.
move=> hS hT.
pose P := Prod l k T S.
pose hP := intersection_flat_normal_product hS hT.
pose hLoc := @map_slice_flat_locally_flat R h2 M (U M) (hU M) (l+k)%N P hP.
pose hp := @current_ambient_swap_support_proper R h2 n n (l+k)%N P.
have hImage := (@CurrentFlatLipschitzPushforward.laws R h2 M M (l+k)%N
  (U M) (U M) (hU M) (hU M) w rw hwLip P hP).1.
rewrite -(@current_lipschitz_pushforward_compact R h2 M M (l+k)%N (U M) (U M)
  (hU M) (hU M) w rw hwLip P hLoc hp hP) in hImage.
rewrite (@current_lipschitz_pushforward_smooth R h2 M M (l+k)%N (U M) (U M)
  (hU M) (hU M) w rw hwLip hw P hLoc hp) in hImage.
have hScaled := intersection_flat_degree_transport (addnC l k) hImage.
rewrite /P (@current_ambient_proper_product_swap R h2 n n l k T S) in hScaled.
pose s := (-1:R)^+(l*k)%N.
have hZero := @flat_current_zero R h2 M (k+l)%N (U M) (hU M).
have h := @flat_current_linear_combination R h2 M (k+l)%N (U M) (hU M)
  s (s*:Prod k l S T) 0 hScaled hZero.
have hs : s*s = 1 by rewrite -expr2 sqrr_sign.
by rewrite addr0 scalerA hs scale1r in h.
Qed.

(** Source for [current_intersection_locally_flat_product]: the
    normal smooth factor in Federer 4.3.20, p. 461, can be
    cut to a compact normal factor around each point by 4.1.7,
    p. 358, before applying the normal-factor result. *)
Lemma current_intersection_locally_flat_product k l (S : C n k) (T : C n l) :
  Loc n k S -> LNor l T -> Loc M (k+l)%N (Prod k l S T).
Proof.
move=> hS hT.
apply: (@locally_flat_point_criterion R h2 M (k+l)%N (U M) (hU M) (Prod k l S T)).2=> z _.
have [S0 [hS0 hDiffS]] := (@locally_flat_point_criterion R h2 n k (U n) (hU n) S).1 hS (p z) Logic.I.
pose y := q z.
pose K := @Build_smooth_compact_set R (X n) (N n) (hN n) (U n) [set y]
  (subsetT _) (@compact_set1 (XT n) y).
have [gamma [W [hW [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 n (U n) (hU n) K.
pose V0 := contract l gamma T.
have hNor := @locally_normal_compact_scalar_contraction R h2 n (U n) (hU n) l gamma T hT.
exists (Prod k l S0 V0); split.
  exact: current_intersection_normal_flat_product hS0 hNor.
have eProd : Prod k l S T-Prod k l S0 V0 = Prod k l (S-S0) T + Prod k l S0 (T-V0).
  rewrite (linB ((@current_ambient_cartesian_product_bilinear R h2 n n k l).1 T))
    (linB ((@current_ambient_cartesian_product_bilinear R h2 n n k l).2 S0)).
  by rewrite addrA subrK.
have hSupp := @current_support_linear_union R h2 M (k+l)%N (U M) (hU M) 1
  (Prod k l (S-S0) T) (Prod k l S0 (T-V0)).
rewrite scale1r in hSupp.
rewrite eProd=> hz.
case: (hSupp z hz); rewrite current_ambient_cartesian_support.
- by move=> [hx _]; exact: hDiffS hx.
move=> [_ hy].
have hAgree psi (hPsi : @current_test_support R h2 n l (U n) (hU n) psi `<=` W) :
    Ev n l T psi = Ev n l V0 psi.
  by rewrite /V0 current_contraction_evaluation
    (@map_slice_cutoff_test_fix R h2 n (U n) (hU n) l gamma W psi hOne hPsi).
have hDiff := @current_support_difference_agreement R h2 n l (U n) (hU n) T V0 W hW hAgree.
exact: ((hDiff y hy).2 (hKW y erefl)).
Qed.

(** Source for [current_intersection_smooth_factor_normal]:
    a smooth density factor in Federer 4.3.20, p. 461, is locally
    normal by the divergence identity of 4.1.7, p. 356,
    and the definition of local normality on p. 358. *)
Lemma current_intersection_smooth_factor_normal l (eta : V l) : LNor l (L l eta).
Proof.
case: l eta=> [|l] eta; split; try exact: current_smooth_lebesgue_representable; first by [].
rewrite /has_representable_current_boundary (@current_smooth_lebesgue_boundary R h2 n l eta).
rewrite -sub0r.
apply: (@represented_current_difference R h2 n l (U n) (hU n) 0 _).
- exact: represented_current_zero.
- exact: current_smooth_lebesgue_representable.
Qed.
End CurrentIntersectionLocalProductFlat.
