(** Federer (1969), 4.3.8 (3), p. 445: zeta(x) is simple whenever
    zeta(x) != 0 (in positive degree m-n, see below).

    Federer: "xi(x) = c v_1 ^ ... ^ v_m ... hence zeta(x) = +-c v_1 ^
    ... ^ v_(m-n)".  Proof route (same content): write xi(x) = c xi_1
    with xi_1 = /\_m f eta, f an orthogonal map of R^m onto
    Tan^m(H^m restricted W, x) and eta a unit m-vector of R^m
    (simple_unit_orthogonal_frame_lift); by the naturality of
    interior multiplication (left_interior_natural),
      xi_1 restricted (/\^n L) Omega
        = /\_(m-n) f (eta restricted (/\^n (L o f)) Omega),
    and eta restricted phi = D^n(phi) is simple for the simple nonzero
    n-covector phi = (/\^n (L o f)) Omega of R^m (1.6.3, p. 25,
    D_upper_simple_nonzero); images and nonzero multiples of simple
    vectors are simple.

    Divergence (degree zero): the library's [simple] is literal (a
    product of m-n vectors).  In degree zero literal simplicity means
    being the empty product 1: this is the library's "literal
    degree-zero exception" of 1.6 (docs/chapter1/1.6.md,
    SimpleZeroDegree.v: simple_zero_iff, scalar_not_simple; compare
    the 1.6.3 row of docs/divergences.md).  For m = n the value
    zeta(x) = +-c is a nonzero scalar, which is literally simple only
    when it equals 1.  Hence the simplicity conclusion is stated for
    0 < k = m-n.  The same restriction is recorded in
    DualitySimplicity.v (1.6.3). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps InnerNorm
  HilbertFormCompactness ExteriorGrading ExteriorMaps ExteriorNorm
  FiniteExteriorPowers Bilinear ExteriorHomogeneousProducts
  AlternatingForms AlternatingDual LeftInterior InteriorNaturality
  AssociatedSubspace SimpleElementary SimpleOrthonormalFactor
  SimpleCovectors SimpleUnitContraction CovectorProducts DualityMaps
  DualitySimplicity ExteriorOperatorEstimate SimpleAdaptedBasis
  SimpleUnitPartialExteriorNorm OrthogonalMaps
  PartialFunctionUP PartialExteriorNormUP
  MapSliceBallForm SliceRectifiableDifferential SliceRectifiableZeta.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableZetaSimple.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation EN d z:=(exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R d) z).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation hn:=(leq_addl k n).

(** Source for [slice_rectifiable_reindex_simple]: the identification
    of the degree (k+n)-n with k, Federer 4.3.8, p. 444, preserves
    simplicity (1.6.1, p. 23).  Supporting lemma. *)
Lemma slice_rectifiable_reindex_simple p q (e:p=q) (z:exterior_power X p):
  simple z->simple (exterior_reindex e z).
Proof. by case:q/e. Qed.

(** Source for [slice_rectifiable_volume_simple]: Omega = DY_1 ^ ...
    ^ DY_n is a product of n covectors, Federer 4.3.1, p. 437, and
    1.6.3, p. 24.  Supporting lemma. *)
Lemma slice_rectifiable_volume_simple:simple_covector h2 Omega.
Proof. by eexists. Qed.

(** Source for [slice_rectifiable_unit_contraction_simple]: "hence
    zeta(x) = +-c v_1 ^ ... ^ v_(m-n)", Federer 4.3.8, p. 445, for a
    unit simple m-vector xi: a nonzero xi restricted (/\^n L) Omega
    is simple in positive degree.  Supporting lemma (route in the
    header). *)
Lemma slice_rectifiable_unit_contraction_simple (L:Hom X Y)
    (xi:exterior_power X (k+n)):
  (0<k)%N->simple xi->EN N xi = 1->
  left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)!=0->
  simple (left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)).
Proof.
move=>hk hSimple hUnit.
have [f [eta [hF [hRange [hMap hEta]]]]]:=
  @simple_unit_orthogonal_frame_lift R (k+n) N xi hSimple hUnit.
rewrite -hMap -left_interior_natural.
set phi:=A_m_dual f (A_m_dual (hom_as_linear L) Omega).
move=>hz.
have hphi:phi!=0.
  apply/eqP=>h0;move:hz;rewrite h0.
  by rewrite (bil0r (@left_interior_bilinear R h2 _ n (k+n) hn)) linear0 eqxx.
have hs:simple_covector h2 phi.
  exact:(simple_covector_pullback f (simple_covector_pullback _
    slice_rectifiable_volume_simple)).
have hkn:(n<k+n)%N by rewrite -{1}(add0n n) ltn_add2r.
have [t ->]:simple (left_interior h2 hn eta phi).
  exact:(@D_upper_simple_nonzero R h2 (R_n R (k+n)) (k+n) _
    (@coordinate_basisP R (k+n)) eta n hn phi hkn hphi hs).
rewrite exterior_map_indexed_product;exact:indexed_product_simple.
Qed.

(** Source for [slice_rectifiable_contraction_simple]: "xi(x) = c v_1
    ^ ... ^ v_m ... hence zeta(x) = +-c v_1 ^ ... ^ v_(m-n)", Federer
    4.3.8, p. 445: a nonzero xi restricted (/\^n L) Omega is simple
    for simple nonzero xi, in positive degree.  Supporting lemma. *)
Lemma slice_rectifiable_contraction_simple (L:Hom X Y)
    (xi:exterior_power X (k+n)):
  (0<k)%N->xi!=0->simple xi->
  left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)!=0->
  simple (left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)).
Proof.
move=>hk hx hs.
have [e [c [he [hc hxi]]]]:=@simple_orthonormal_factor R
  (euclidean_two_nonzero R) X _ (@euclidean_inner_productP R N) (k+n)
  xi hx hs.
have hU:=orthonormal_product_unit_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R N) he.
rewrite hxi (bilZl (@left_interior_bilinear R h2 X n (k+n) hn)).
have hk':(0<k+n-n)%N by rewrite addnK.
move=>hz;apply:simple_scale=>//.
apply:(slice_rectifiable_unit_contraction_simple hk (product_simple e) hU).
by apply:contraNneq hz=>->;rewrite scaler0.
Qed.

Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [federer_4_3_8_3_simple]: "zeta(x) is simple
    ... whenever zeta(x) != 0", Federer 4.3.8 (3), p. 445.  Direct
    formalisation of the second conclusion of (3), in positive degree
    m-n = k (divergence recorded in the header). *)
Theorem federer_4_3_8_3_simple x:(0<k)%N->zeta x!=0->simple (zeta x).
Proof.
move=>hk hz;have hx:=slice_rectifiable_zeta_nonzero_locus hz.
have [hW [hs _]]:=hx.
move:hz;rewrite slice_rectifiable_zetaE // =>hz.
apply:simple_scale=>//;apply:slice_rectifiable_reindex_simple.
apply:slice_rectifiable_contraction_simple=>//.
have hr p q (e:p=q):exterior_reindex e (0:exterior_power X p)=0.
  by case:q/e.
by apply/eqP=>h0;move:hz;rewrite h0 hr scaler0 eqxx.
Qed.

End SliceRectifiableZetaSimple.
