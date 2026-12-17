(** Federer (1969), 4.3.20, p. 461. The signed swap in 4.1.8,
    p. 361, expresses each test of S times T as a fixed
    compact test of S, which permits weak regularisation of S. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCartesianSwapLinear CurrentSpaces CurrentPointEvaluation CurrentDegreeTransport
  CurrentAmbientCartesianProduct CurrentAmbientProperProductSwap CurrentWholeProperPullbackTest
  CurrentIntersectionProductTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionProductFirstTest.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i p := (@current_space R h2 i (U i) (hU i) p).
Local Notation DT i p := (@current_test_space R h2 i (U i) (hU i) p).
Local Notation Ev i p := (@current_value R h2 i (U i) (hU i) p).
Local Notation Prod j k := (@current_ambient_cartesian_product R h2 n n j k).
Local Notation w := (@euclidean_cartesian_swap_map R n n).
Local Notation hw := (@euclidean_cartesian_swap_smooth R n n (U M) (hU M)).

(** Source for [current_intersection_product_first_test]: weak
    regularisation of the first factor in Federer 4.3.20, p. 461,
    by the actual iterated product action and graded interchange
    of 4.1.8, pp. 360–361. *)
Lemma current_intersection_product_first_test k l (T : C n l) (phi : DT M (k+l)%N) :
  exists psi : DT n k, forall S : C n k, Ev M (k+l)%N (Prod k l S T) phi = Ev n k S psi.
Proof.
pose theta := @current_test_degree_transport R h2 M (U M) (hU M)
  (k+l)%N (l+k)%N (esym (addnC l k)) phi.
have [tau hTau] := @current_whole_proper_pullback_test R h2 M M (l+k)%N w hw theta
  (@current_ambient_swap_whole_proper R n n).
have [chi hChi] := @current_intersection_product_second_test R h2 n l k T tau.
pose s := (-1:R)^+(l*k)%N.
exists (s*:chi)=> S.
have h := congr1 (fun Q => Ev M (k+l)%N Q phi)
  (@current_ambient_proper_product_swap R h2 n n l k T S).
rewrite current_degree_transport_evaluation -/theta current_value_scale in h.
rewrite (@current_whole_pullback_action R h2 M M (l+k)%N w hw (Prod l k T S) theta tau
  (@current_ambient_swap_support_proper R h2 n n (l+k)%N (Prod l k T S)) hTau) hChi in h.
have h1 := congr1 (fun t : R => s*t) h.
have hs : s*s = 1 by rewrite -expr2 sqrr_sign.
rewrite (linZ (hom_linear (Ev n k S))).
by rewrite -/s mulrA hs mul1r in h1.
Qed.
End CurrentIntersectionProductFirstTest.
