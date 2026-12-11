(** Federer (1969), 4.1.8, p.360,
    supporting the example in 4.1.31,
    p.390: the original exact Cartesian
    support law in the equal whole-space
    domain presentation. No representation is used. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCartesianMap CurrentSpaces CurrentDomainTransport
  CurrentAmbientCartesianProduct CurrentCartesianSupportEquality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_ambient_cartesian_support]: the
    actual full-space product retains the exact
    original product of supports.
    See Federer 4.1.8, p. 360. *)
Theorem current_ambient_cartesian_support (R : realType) (h2 : (1+1:R)!=0)
    m n i j
    (S : @current_space R h2 m (fun _=>True)
      (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x) i)
    (T : @current_space R h2 n (fun _=>True)
      (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x) j) :
  @current_support R h2 (m+n)%N (fun _=>True)
    (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R (m+n)%N)) x)
    (i+j)%N (@current_ambient_cartesian_product R h2 m n i j S T)=
  @euclidean_cartesian_set R m n
    (@current_support R h2 m (fun _=>True)
      (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x) i S)
    (@current_support R h2 n (fun _=>True)
      (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x) j T).
Proof.
by rewrite /current_ambient_cartesian_product current_domain_transport_support
  current_cartesian_support.
Qed.
