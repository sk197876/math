(** Federer (1969), 4.3.20, p. 461. Every shifted-diagonal
    slice for the smooth factor is locally flat. Smooth
    contraction and the proper original image preserve the
    local flatness of the first factor. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentDegreeTransport CurrentContraction CurrentContractionSupport
  CurrentVectorSpaces CurrentSmoothLebesgue CurrentSmoothDuality CurrentAmbientCartesianProduct
  FlatCurrentsUP FlatCurrentUnion FlatCurrentSmoothContraction LocallyFlatPointCriterion
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardSmooth MapSliceLocalFlat MapSliceSmoothLimit
  CurrentEuclideanLinearSmooth CurrentIntersectionMaps CurrentIntersectionSmoothFibreMaps
  CurrentIntersectionSmoothPullback CurrentIntersectionSmoothFibreAction
  CurrentIntersectionLocalProductFlat CurrentIntersectionSmoothFibreLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothFibreFlat.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation E i a := (@current_smooth_space R h2 i (U i) (hU i) a).
Local Notation V a := (@current_vector_smooth_space R h2 n (U n) (hU n) a).
Local Notation Loc i a := (@is_locally_flat_current R h2 i a (U i) (hU i)).
Local Notation L a := (@current_smooth_lebesgue_map R h2 n a).
Local Notation Prod a b := (@current_ambient_cartesian_product R h2 n n a b).
Local Notation f := (@current_intersection_difference R n).
Local Notation hf := (@current_euclidean_linear_smooth R M n f (U M) (hU M)).
Local Notation hfLip := (@map_slice_smooth_local_lipschitz R M n (U M) f hf).
Local Notation gz := (@current_intersection_shifted_diagonal R n).
Local Notation hgz z := (@current_intersection_shifted_diagonal_smooth R n z).
Local Notation hlip z := (@map_slice_smooth_local_lipschitz R n M (U n) (gz z) (hgz z)).
Local Notation Tr a d e := (@current_degree_transport R h2 M (U M) (hU M) a d e).

(** Source for [current_intersection_locally_flat_contraction]:
    smooth contraction in Federer 4.1.12, p. 368, preserves a
    flat germ, by the restriction formula of 4.1.7, p. 355. *)
Lemma current_intersection_locally_flat_contraction j d (psi : E n j) (S : C n (j+d)%N) :
  Loc n (j+d)%N S -> Loc n d (@current_contraction R h2 n j d (U n) (hU n) psi S).
Proof.
move=> hS.
pose P := @current_contraction R h2 n j d (U n) (hU n) psi.
apply: (@locally_flat_point_criterion R h2 n d (U n) (hU n) (P S)).2=> x _.
have [A [[K hK] hDiff]] := (@locally_flat_point_criterion R h2 n (j+d)%N (U n) (hU n) S).1 hS x Logic.I.
exists (P A); split.
  exists K.
  exact (@flat_current_smooth_contraction_supported R h2 n j d (U n) (hU n) K psi A hK).
rewrite -(linB (hom_linear P)).
move=> hx; exact: (hDiff (@current_contraction_support_subset R h2 n j d (U n) (hU n) psi (S-A) x hx)).
Qed.

(** Source for [current_intersection_shifted_fibre_flat]: the
    fibre current in Federer 4.3.20, p. 461, by the proper
    Lipschitz image of 4.1.14, p. 371. *)
Lemma current_intersection_shifted_fibre_flat j d (S : C n (j+d)%N) (psi : E n j) z :
  Loc n (j+d)%N S -> Loc M d (@current_intersection_smooth_fibre R h2 n j d S psi z).
Proof.
move=> hS.
pose A := @current_contraction R h2 n j d (U n) (hU n)
  (@current_intersection_translated_form R h2 n j z psi) S.
pose hA := @current_intersection_locally_flat_contraction j d
  (@current_intersection_translated_form R h2 n j z psi) S hS.
pose hp := @current_intersection_shifted_support_proper R h2 n z d A.
rewrite /current_intersection_smooth_fibre /current_intersection_shifted_image -/A.
rewrite -(@current_lipschitz_pushforward_smooth R h2 n M d (U n) (U M) (hU n) (hU M)
  (gz z) (Range n) (hlip z) (hgz z) A hA hp).
exact: (@CurrentLipschitzPushforward.laws R h2 n M d (U n) (U M) (hU n) (hU M)
  (gz z) (Range n) (hlip z) A hA hp).1.
Qed.

(** Source for [federer_4_3_20_smooth_fibres]: the actual
    every-level slice in Federer 4.3.20, p. 461, with the
    locally flat product and locally flat fibre certified. *)
Theorem federer_4_3_20_smooth_fibres l d (hl : (l<=n)%N)
    (e : (n-l+d+l=d+n)%N) (S : C n (n-l+d)%N) (eta : V l) :
  let k := (n-l+d)%N in
  let P := Tr (k+l)%N (d+n)%N e (Prod k l S (L l eta)) in
  let Z := @current_intersection_smooth_fibre R h2 n (n-l)%N d S
    (@current_smooth_duality_lower R h2 n l hl (U n) (hU n) eta) in
  Loc n k S -> exists hP : Loc M (d+n)%N P,
    forall z, let W := (-1:R)^+((n+k) * l)%N *: Z z in
      @is_map_slice_local_at R h2 M n d (U M) (hU M) f hfLip P hP z W /\ Loc M d W.
Proof.
move=> k P Z hS.
have hRaw := @current_intersection_locally_flat_product R h2 n k l S (L l eta) hS
  (@current_intersection_smooth_factor_normal R h2 n l eta).
have hTransport a a' (aE : a=a') (A : C M a) : Loc M a A -> Loc M a' (Tr a a' aE A).
  by case: a' / aE.
pose hP := @hTransport (k+l)%N (d+n)%N e (Prod k l S (L l eta)) hRaw.
exists hP=> z W; split.
  exact: (@federer_4_3_20_smooth_fibre_limit R h2 n l d hl e S eta hP z).
have hZ := @current_intersection_shifted_fibre_flat (n-l)%N d S
  (@current_smooth_duality_lower R h2 n l hl (U n) (hU n) eta) z hS.
have h0 : Loc M d (0 : C M d) by move=> gamma; rewrite linear0; exact: flat_current_zero.
have h := @locally_flat_current_linear_combination R h2 M d (U M) (hU M)
  ((-1:R)^+((n+k) * l)%N) (Z z) 0 hZ h0.
by rewrite addr0 in h.
Qed.
End CurrentIntersectionSmoothFibreFlat.
