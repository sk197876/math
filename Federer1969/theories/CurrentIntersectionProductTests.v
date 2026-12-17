(** Federer (1969), 4.1.8, p. 360, as used in 4.3.20,
    p. 461. The Cartesian product with a fixed first factor
    acts on a fixed test of the second factor. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCartesianMap CurrentSpaces CurrentDomainTransport
  CurrentCartesianDomain CurrentCartesianSliceSealed CurrentCartesianProductSealed
  CurrentCartesianProductAction CurrentAmbientCartesianProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionProductTests.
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
Local Notation AB := (@euclidean_cartesian_set R n n (U n) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R n n (U n) (U n) (hU n) (hU n)).
Local Notation Prod j k := (@current_ambient_cartesian_product R h2 n n j k).

(** Source for [current_intersection_product_domain_test]:
    identifying the equal whole-domain presentation in the
    original product action of Federer 4.1.8, p. 360. *)
Lemma current_intersection_product_domain_test
    (A B : set (X M)) (e : A=B)
    (hA : forall x, A x -> norm_domain_interior (N M) A x)
    (hB : forall x, B x -> norm_domain_interior (N M) B x)
    p (phi : @current_test_space R h2 M B hB p) :
  exists psi : @current_test_space R h2 M A hA p,
    (forall x, @current_test_value R h2 M B hB p phi x = @current_test_value R h2 M A hA p psi x) /\
    (forall T : @current_space R h2 M A hA p,
      @current_value R h2 M B hB p (@current_domain_transport R h2 M A hA B e hB p T) phi =
      @current_value R h2 M A hA p T psi).
Proof.
case: B / e in hB phi *.
have h : hB = hA := Prop_irrelevance _ _.
subst hB.
exists phi; split=> // T.
by rewrite current_domain_transport_refl.
Qed.

(** Source for [current_intersection_product_second_test]: the
    original product action T(phi_S) in Federer 4.1.8, p. 360,
    identified on the whole Euclidean product. *)
Lemma current_intersection_product_second_test j k (T : C n j) (phi : DT M (j+k)%N) :
  exists psi : DT n k, forall S : C n k, Ev M (j+k)%N (Prod j k T S) phi = Ev n k S psi.
Proof.
have [theta [_ hTheta]] := @current_intersection_product_domain_test AB (U M)
  (@current_cartesian_full_domain R n n) hAB (hU M) (j+k)%N phi.
exists (@CartesianSlice.value R h2 n n j k (U n) (U n) (hU n) (hU n) T theta)=> S.
rewrite /current_ambient_cartesian_product hTheta.
exact: (@current_cartesian_product_action R h2 n n j k (U n) (U n) (hU n) (hU n) T S theta).
Qed.
End CurrentIntersectionProductTests.
