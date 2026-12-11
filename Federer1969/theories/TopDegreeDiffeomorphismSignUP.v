(** Federer (1969), 4.1.31, pp. 389, 391:
    the image of the standard orientation
    by a global C1 diffeomorphism has
    one sign on connected R^n. Specify
    that sign by the actual normalized
    exterior differential, independently of choosing it. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorMaps ExteriorNorm FiniteCoordinates FiniteExteriorPowers CurrentMapDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [is_top_degree_diffeomorphism_sign]:
    the two-sign orientation assertion of
    4.1.31, p. 389, applied to
    the global image on p. 391.
    The sign law retains every actual
    normalized differential value; it does not
    assume an orientation-preserving map. *)
Definition is_top_degree_diffeomorphism_sign
    (R : realType) (h2 : (1+1:R)!=0) n
    (f : R_n R n->R_n R n) (s : R) : Prop :=
  (s= 1 \/ s= -1) /\ forall x : R_n R n,
    let top := e_lambda (@coordinate_basis R n) (ord_tuple n) in
    let v := exterior_power_map (hom_as_linear
      (@current_map_differential R n n (fun _=>True) f x)) n top in
    ((@exterior_norm R h2 (R_n R n) (@euclidean_inner_product R n)
      (@euclidean_inner_productP R n) n v)^-1)*:v=s*:top.
