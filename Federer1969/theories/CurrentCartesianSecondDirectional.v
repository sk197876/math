(** Federer (1969), 4.1.8, p.360,
    supporting the planar example in 4.1.31,
    p.390: the Cartesian product commutes
    with a directional current derivative in
    its second factor. Transpose the preceding
    actual slice/test differentiation identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps EuclideanCartesianMap CurrentSpaces CurrentEvaluation
  CurrentDirectionalDerivative CurrentDomainTransport CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianProductAction
  CurrentCartesianSliceSealed CurrentCartesianSliceDirectional
  CurrentAmbientCartesianProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_domain_transport_directional]:
    equal original domain presentations preserve
    the actual directional current derivative.
    See Federer 4.1.8, p. 360. *)
Lemma current_domain_transport_directional (R : realType) (h2 : (1+1:R)!=0) n m
    (U V : (R_n R n)->Prop)
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV : forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (e : U=V) (v : R_n R n) (T : @current_space R h2 n U hU m) :
  @current_domain_transport R h2 n U hU V e hV m
    (@current_directional_derivative R h2 n m U hU v T)=
  @current_directional_derivative R h2 n m V hV v
    (@current_domain_transport R h2 n U hU V e hV m T).
Proof.
subst V.
have hProof : hV=hU := Prop_irrelevance _ _; subst hV.
by rewrite !current_domain_transport_refl.
Qed.

(** Source for [current_cartesian_second_directional]:
    D_(0,v)(S times T)=S times D_v T
    on the original Cartesian domain, for
    arbitrary original currents and every direction.
    See Federer 4.1.8, p. 360. *)
Theorem current_cartesian_second_directional (R : realType) (h2 : (1+1:R)!=0)
    m n i j (A : (R_n R m)->Prop) (B : (R_n R n)->Prop)
    (hA : forall x,A x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) A x)
    (hB : forall x,B x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) B x)
    (S : @current_space R h2 m A hA i)
    (T : @current_space R h2 n B hB j) (v : R_n R n) :
  @current_directional_derivative R h2 (m+n)%N (i+j)%N
    (@euclidean_cartesian_set R m n A B)
    (@current_cartesian_domain_open R m n A B hA hB)
    (@euclidean_last_injection_map R m n v)
    (@CartesianCurrentProduct.value R h2 m n i j A B hA hB S T)=
  @CartesianCurrentProduct.value R h2 m n i j A B hA hB S
    (@current_directional_derivative R h2 n j B hB v T).
Proof.
apply: (@current_values_extensional R h2 (m+n)%N (i+j)%N
  (@euclidean_cartesian_set R m n A B)
  (@current_cartesian_domain_open R m n A B hA hB))=> phi.
by rewrite current_directional_derivative_evaluation !current_cartesian_product_action
  current_directional_derivative_evaluation current_cartesian_slice_directional_commutation.
Qed.

Section AmbientSecondDirectional.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n i j : nat.
Local Notation Full := (fun d => fun _ : R_n R d => True).
Local Notation hFull := (fun d (x : R_n R d) (_ : True) =>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).

(** Source for [current_ambient_cartesian_second_directional]:
    the same actual derivative identity on
    the equal whole-space domain presentation.
    See Federer 4.1.8, p. 360. *)
Theorem current_ambient_cartesian_second_directional
    (S : @current_space R h2 m (Full m) (hFull m) i)
    (T : @current_space R h2 n (Full n) (hFull n) j) (v : R_n R n) :
  @current_directional_derivative R h2 (m+n)%N (i+j)%N
    (Full (m+n)%N) (hFull (m+n)%N) (@euclidean_last_injection_map R m n v)
    (@current_ambient_cartesian_product R h2 m n i j S T)=
  @current_ambient_cartesian_product R h2 m n i j S
    (@current_directional_derivative R h2 n j (Full n) (hFull n) v T).
Proof.
rewrite /current_ambient_cartesian_product -current_domain_transport_directional.
by rewrite current_cartesian_second_directional.
Qed.
End AmbientSecondDirectional.
