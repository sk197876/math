(** Federer (1969), 4.1.8–9, pp.360–363,
    supporting the example in 4.1.31, p.390:
    products of actual point-vector currents are
    point currents with the original Cartesian
    exterior coefficient. Use only actual slice
    pairing and point-current public laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanCartesianMap ExteriorGrading ExteriorPowers
  AlternatingPairing CurrentSpaces CurrentEvaluation CurrentDirac CurrentDiracDensity
  CurrentDomainTransport CurrentAmbientCartesianProduct CurrentCartesianDomain
  CurrentCartesianPointInclusion
  CurrentCartesianProductSealed CurrentCartesianProductAction CurrentCartesianSliceSealed
  CurrentCartesianSliceTestSealed CurrentCartesianSliceTestPairing CurrentCartesianVectorProduct
  PointMultivectorCurrentUP PointMultivectorCurrentSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [point_multivector_scalar_unit_dirac]:
    the actual scalar unit point current
    is the preceding original Dirac current.
    See Federer 4.1.8–9, pp. 360–363. *)
Lemma point_multivector_scalar_unit_dirac (R : realType) (h2 : (1+1:R)!=0)
    n (U : (R_n R n)->Prop)
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (c : R_n R n) (hc : U c) :
  @PointMultivectorCurrent.value R h2 n 0%N U hU c hc
    (@current_scalar_multivector_unit R n)=@dirac_current R h2 n U hU c.
Proof.
apply: (@current_values_extensional R h2 n 0%N U hU)=> phi.
by rewrite (@PointMultivectorCurrent.laws R h2 n 0%N U hU c hc)
  dirac_current_evaluation current_scalar_multivector_unit_pairing.
Qed.

(** Source for [current_domain_transport_point_vector]:
    equal original domain presentations preserve
    each actual point multivector current, with
    arbitrary original point-membership evidence.
    See Federer 4.1.8–9, pp. 360–363. *)
Lemma current_domain_transport_point_vector (R : realType) (h2 : (1+1:R)!=0) n j
    (U V : (R_n R n)->Prop)
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV : forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (e : U=V) (c : R_n R n) (hC : U c) (hD : V c)
    (xi : exterior_power (R_n R n) j) :
  @current_domain_transport R h2 n U hU V e hV j
    (@PointMultivectorCurrent.value R h2 n j U hU c hC xi)=
  @PointMultivectorCurrent.value R h2 n j V hV c hD xi.
Proof.
subst V.
have hOpen : hV=hU := Prop_irrelevance _ _; subst hV.
have hPoint : hD=hC := Prop_irrelevance _ _; subst hD.
by rewrite current_domain_transport_refl.
Qed.

(** Source for [current_cartesian_point_vector_product]:
    the original product of two point
    currents is the point at (a,b),
    with the literal block-inclusion exterior product.
    Both coefficient vectors may be zero.
    See Federer 4.1.8–9, pp. 360–363. *)
Theorem current_cartesian_point_vector_product (R : realType) (h2 : (1+1:R)!=0)
    m n i j (A : (R_n R m)->Prop) (B : (R_n R n)->Prop)
    (hA : forall x,A x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) A x)
    (hB : forall x,B x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) B x)
    (a : R_n R m) (ha : A a) (b : R_n R n) (hb : B b)
    (xi : exterior_power (R_n R m) i) (eta : exterior_power (R_n R n) j) :
  @CartesianCurrentProduct.value R h2 m n i j A B hA hB
    (@PointMultivectorCurrent.value R h2 m i A hA a ha xi)
    (@PointMultivectorCurrent.value R h2 n j B hB b hb eta)=
  @PointMultivectorCurrent.value R h2 (m+n)%N (i+j)%N
    (@euclidean_cartesian_set R m n A B)
    (@current_cartesian_domain_open R m n A B hA hB)
    (@euclidean_block_join R m n (a,b))
    (@current_cartesian_point_inclusion_image R m n A B a ha b hb)
    (@current_cartesian_vector_product R m n i j xi eta).
Proof.
apply: (@current_values_extensional R h2 (m+n)%N (i+j)%N
  (@euclidean_cartesian_set R m n A B)
  (@current_cartesian_domain_open R m n A B hA hB))=> phi.
apply: (eq_trans _ (esym (@PointMultivectorCurrent.laws R h2 (m+n)%N (i+j)%N
  (@euclidean_cartesian_set R m n A B) (@current_cartesian_domain_open R m n A B hA hB)
  (@euclidean_block_join R m n (a,b)) (@current_cartesian_point_inclusion_image R m n A B a ha b hb)
  (@current_cartesian_vector_product R m n i j xi eta) phi))).
rewrite current_cartesian_product_action
  (@PointMultivectorCurrent.laws R h2 n j B hB b hb eta).
rewrite (@CartesianSlice.laws R h2 m n i j A B hA hB
  (@PointMultivectorCurrent.value R h2 m i A hA a ha xi) phi b hb eta)
  (@PointMultivectorCurrent.laws R h2 m i A hA a ha xi).
exact: (@current_cartesian_slice_test_pairing R h2 m n i j A B hA hB b hb eta phi a ha xi).
Qed.

Section AmbientPointVectors.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n i j : nat.
Local Notation Full := (fun d => fun _ : R_n R d => True).
Local Notation hFull := (fun d (x : R_n R d) (_ : True) =>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).

(** Source for [current_ambient_point_vector_product]:
    the same point-vector product identity in
    the equal whole-space domain presentation.
    See Federer 4.1.8–9, pp. 360–363. *)
Theorem current_ambient_point_vector_product
    (a : R_n R m) (b : R_n R n)
    (xi : exterior_power (R_n R m) i) (eta : exterior_power (R_n R n) j) :
  @current_ambient_cartesian_product R h2 m n i j
    (@PointMultivectorCurrent.value R h2 m i (Full m) (hFull m) a Logic.I xi)
    (@PointMultivectorCurrent.value R h2 n j (Full n) (hFull n) b Logic.I eta)=
  @PointMultivectorCurrent.value R h2 (m+n)%N (i+j)%N
    (Full (m+n)%N) (hFull (m+n)%N) (@euclidean_block_join R m n (a,b))
    Logic.I (@current_cartesian_vector_product R m n i j xi eta).
Proof.
rewrite /current_ambient_cartesian_product current_cartesian_point_vector_product.
exact: current_domain_transport_point_vector.
Qed.
End AmbientPointVectors.
