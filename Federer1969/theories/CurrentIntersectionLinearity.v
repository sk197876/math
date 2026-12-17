(** Federer (1969), 4.3.20, p. 460. In either variable,
    a linear combination of existing intersections exists
    by the linear action of the original product and slice. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentDegreeTransport CurrentProperSupport CurrentProperSupportLinear
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentEuclideanLinearSmooth CurrentAmbientCartesianProduct FlatCurrentsUP FlatCurrentUnion
  MapSliceLocalFlat MapSliceSmoothLimit SliceLocalLinearity CurrentIntersectionMaps
  CurrentIntersectionDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionLinearity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k l d : nat.
Hypothesis e : (k+l=d+n)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation Loc i a := (@is_locally_flat_current R h2 i a (U i) (hU i)).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation rg := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation hf := (@current_euclidean_linear_smooth R M n f (U M) (hU M)).
Local Notation hg := (@current_euclidean_linear_smooth R n M g (U n) (hU n)).
Local Notation hfLip := (@map_slice_smooth_local_lipschitz R M n (U M) f hf).
Local Notation hgLip := (@map_slice_smooth_local_lipschitz R n M (U n) g hg).
Local Notation Prod := (@current_ambient_cartesian_product R h2 n n k l).
Local Notation Tr := (@current_degree_transport R h2 M (U M) (hU M) (k+l)%N (d+n)%N e).
Local Notation P S T := (Tr (Prod S T)).
Local Notation Int S T hP Z J := (@is_current_intersection R h2 n k l d e S T hP Z J).

Local Lemma intersection_linearity_from_products c
    (S S' A : C n k) (T T' B : C n l)
    (hP : Loc M (d+n)%N (P S T)) (hP' : Loc M (d+n)%N (P S' T'))
    (Z Z' : C M d) (J J' : C n d) :
  P A B = c*:P S T+P S' T' ->
  Int S T hP Z J -> Int S' T' hP' Z' J' ->
  exists hAB : Loc M (d+n)%N (P A B), Int A B hAB (c*:Z+Z') (c*:J+J').
Proof.
move=> eAB [hZ [hZLoc [hJ [hpJ hgJ]]]] [hZ' [hZLoc' [hJ' [hpJ' hgJ']]]].
pose hSum := locally_flat_current_linear_combination c hP hP'.
have hAB : Loc M (d+n)%N (P A B) by rewrite eAB.
have hW := @slice_local_linearity R h2 M n d (U M) (hU M) f hfLip
  c (P S T) (P S' T') hP hP' hSum Z Z' 0 hZ hZ'.
have hWAB := @slice_local_at_source_congruence R h2 M n d (U M) (hU M)
  f hfLip (c*:P S T+P S' T') (P A B) hSum hAB 0 (c*:Z+Z') (esym eAB) hW.
exists hAB; split; first exact hWAB.
split; first exact: (@locally_flat_current_linear_combination R h2 M d (U M) (hU M) c Z Z' hZLoc hZLoc').
pose hQ := locally_flat_current_linear_combination c hJ hJ'.
pose hpQ := @current_proper_support_linear R h2 n M d (U n) (hU n) (U M)
  g rg c J J' hpJ hpJ'.
exists hQ, hpQ.
rewrite (@current_lipschitz_pushforward_linear R h2 n M d (U n) (U M) (hU n) (hU M)
  g rg hgLip c J J' hJ hJ' hpJ hpJ' hpQ) hgJ hgJ' scalerDr !scalerA.
by rewrite [c * _]mulrC.
Qed.

(** Source for [current_intersection_left_linear]: left
    linearity of the intersection defined in Federer 4.3.20,
    p. 460, by the original product in 4.1.8, p. 361,
    the slice in 4.3.1, pp. 435–437, and the proper image
    in 4.1.14, p. 371. *)
Theorem current_intersection_left_linear c (S S' : C n k) (T : C n l)
    (hP : Loc M (d+n)%N (P S T)) (hP' : Loc M (d+n)%N (P S' T))
    (Z Z' : C M d) (J J' : C n d) :
  Int S T hP Z J -> Int S' T hP' Z' J' ->
  exists hSum : Loc M (d+n)%N (P (c*:S+S') T),
    Int (c*:S+S') T hSum (c*:Z+Z') (c*:J+J').
Proof.
apply: (@intersection_linearity_from_products c S S' (c*:S+S') T T T hP hP' Z Z' J J').
by rewrite (((@current_ambient_cartesian_product_bilinear R h2 n n k l).1 T) c S S')
  (hom_linear Tr).
Qed.

(** Source for [current_intersection_right_linear]: right
    linearity of the intersection defined in Federer 4.3.20,
    p. 460, by the same product, slice and proper image laws
    in 4.1.8, p. 361, 4.3.1, pp. 435–437, and 4.1.14, p. 371. *)
Theorem current_intersection_right_linear c (S : C n k) (T T' : C n l)
    (hP : Loc M (d+n)%N (P S T)) (hP' : Loc M (d+n)%N (P S T'))
    (Z Z' : C M d) (J J' : C n d) :
  Int S T hP Z J -> Int S T' hP' Z' J' ->
  exists hSum : Loc M (d+n)%N (P S (c*:T+T')),
    Int S (c*:T+T') hSum (c*:Z+Z') (c*:J+J').
Proof.
apply: (@intersection_linearity_from_products c S S S T T' (c*:T+T') hP hP' Z Z' J J').
by rewrite (((@current_ambient_cartesian_product_bilinear R h2 n n k l).2 S) c T T')
  (hom_linear Tr).
Qed.
End CurrentIntersectionLinearity.
