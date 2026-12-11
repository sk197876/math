(** Federer (1969), 5.4.12, p. 634. The constant reference plane
    for a Cartan frame and an orthonormal basis adapted to it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Bilinear Hom AlgebraUP ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations GrassmannHomogeneousSpace FiniteCoordinates LinearBasis
  FiniteBasisComparison FiniteBasisCriterion FiniteDimension FinitePrefixes FiniteSpans FiniteSpanTransfer
  FiniteIndependence OrthonormalFamilies OrthonormalCapacityExtension OrthogonalMaps
  OrthogonalInjectionSpaces EuclideanInnerProduct CoordinateProjection InnerProductUP InnerProductLaws
  AdjointLaws EuclideanAdjoint EuclideanEndomorphismAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CartanReferencePlane.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_product R m).
Local Notation hQ := (@euclidean_inner_productP R m).
Local Notation one := (alg_one A).
Local Notation mul := (alg_mul A).
Local Notation ad := (@euclidean_endomorphism_adjoint R n).

(** Source for [submanifold_cartan_reference_basis]: 5.4.12,
    p. 634, the first m members of the Cartan frame are tangent.
    Supporting choice of a full reference basis with its first m
    members spanning the fixed plane of a straightening chart. *)
Lemma submanifold_cartan_reference_basis (Z : G X m) :
  exists (hmn : (m <= n)%N) (e : 'I_n -> X),
    is_basis e /\ orthonormal_family P e /\
    forall z, grassmann_val Z z <-> in_finite_span (family_prefix hmn e) z.
Proof.
have [f [hf hZ]] := @grassmann_orthogonal_frame R Y X Q P hQ hP m
  (@coordinate_basis R m) (@coordinate_basisP R m) Z.
pose c := fun i=>f (@coordinate_basis R m i).
have hc : orthonormal_family P c.
  by move=> i j; rewrite /c hf euclidean_inner_basis /coordinate_basis ffunE eq_sym.
have hci : finite_independent c := @orthonormal_independent R X P hP (Finite.clone 'I_m _) c hc.
have hmn := @finite_independent_dimension R (finite_basis_vect (@coordinate_basisP R n)) m c hci.
rewrite finite_basis_dimension card_ord in hmn.
have [e [he hEc]] := orthonormal_capacity_extension hP
  (finite_basis_independent (@coordinate_basisP R n)) hc hmn.
exists hmn,e; split; first exact (orthonormal_family_full_basis hP (@coordinate_basisP R n) he).
split; first exact he.
move=> z; rewrite hZ (orthogonal_injection_image_span (@coordinate_basisP R m) f).
exact (@finite_span_extensional R X m c (family_prefix hmn e) (fun i=>esym (hEc i)) z).
Qed.

(** Source for [submanifold_cartan_reference_projection]: 5.4.11,
    p. 633, the orthogonal projection used in 5.4.12, p. 634.
    Supporting identification of its two fixed subspaces. *)
Lemma submanifold_cartan_reference_projection (Z : G X m) :
  exists p : A,
    ad p=p /\ mul p p=p /\
    (forall x, p x=x <-> grassmann_val Z x) /\
    forall x, (one-p) x=x <-> forall y, grassmann_val Z y -> P x y=0.
Proof.
pose p := @grassmann_projection R Y X Q P hQ hP m
  (@coordinate_basis R m) (@coordinate_basisP R m) Z.
have [hp hr] := @grassmann_projectionP R Y X Q P hQ hP m
  (@coordinate_basis R m) (@coordinate_basisP R m) Z.
have hfix x : grassmann_val Z x -> p x=x.
  exact (@grassmann_projection_fixed R Y X Q P hQ hP m
    (@coordinate_basis R m) (@coordinate_basisP R m) Z x).
have hres x : (one-p) x=x-p x.
  change (hom_of_linear (linear_id X) x - p x = x - p x).
  by rewrite hom_of_linearE.
have hsp x y : P (p x) y = P (p x) (p y).
  have he := hr y (p x) (hp x).
  rewrite (inner_symmetric hP) (bilBr (inner_bilinear hP)) in he.
  by apply/eqP; rewrite -subr_eq0 he.
exists p; split.
- change (euclidean_adjoint p=p); apply: hom_ext=> y.
  apply: (inner_vectors_ext hP)=> x.
  rewrite euclidean_adjoint_pairing (hsp x y).
  rewrite (inner_symmetric hP x (p y)) (hsp y x).
  exact (inner_symmetric hP (p x) (p y)).
split.
- apply: hom_ext=> x; change (hom_comp p p x=p x).
  rewrite hom_compE; exact: hfix (hp x).
split.
- move=> x; split; last exact: hfix.
  by move=> <-; exact: hp.
move=> x; rewrite hres; split.
- move=> hx y hy; rewrite -{1}hx; exact: hr y hy.
move=> hx; have hzero : p x=0.
  apply/eqP; rewrite -(inner_self_eq0 hP); apply/eqP.
  have he := hx (p x) (hp x).
  by rewrite (inner_symmetric hP x) (hsp x x) in he.
by rewrite hzero subr0.
Qed.
End CartanReferencePlane.
