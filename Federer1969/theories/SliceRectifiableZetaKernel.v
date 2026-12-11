(** Federer (1969), 4.3.8 (3), p. 445: ker ap Df(x) is the
    vectorsubspace of R^nu associated with zeta(x) whenever
    zeta(x) != 0.

    Federer: "Whenever zeta(x) != 0 we choose c in R and orthonormal
    base vectors v_1, ..., v_m of Tan^m(H^m restricted W, x) so that
    v_1, ..., v_(m-n) span ker ap Df(x) and xi(x) = c v_1 ^ ... ^
    v_m, then compute ... hence zeta(x) = +-c v_1 ^ ... ^ v_(m-n)."
    Proof route (same content, without choosing the adapted base):
    write xi(x) = c xi_1 with xi_1 = /\_m f eta, f an orthogonal map
    of R^m onto Tan^m(H^m restricted W, x) and eta a unit m-vector of
    R^m (simple_unit_orthogonal_frame_lift); by the naturality of
    interior multiplication,
      xi_1 restricted (/\^n L) Omega = /\_(m-n) f (D^n phi),
    phi = (/\^n (L o f)) Omega; the vectors annihilated by the space
    of covectors associated with phi form both the space associated
    with D^n phi (1.6.3, p. 25, D_upper_associated_annihilator) and
    ker (L o f) (SliceRectifiableKernelAlgebra.v); the associated
    space of the image under /\_(m-n) f is the image under f.  The
    degree m-n = 0 is included: there D^n phi is a nonzero scalar.

    Reading of "ker ap Df(x)".  Federer's ap Df(x) is a linear map on
    Tan^m(H^m restricted W, x) (3.2.16, p. 253); its kernel is
    Tan^m(H^m restricted W, x) intersected with {v : ap Df(x) v = 0}.
    The library represents ap Df(x) by a linear map Df x on all of
    R^nu (SliceRectifiableDifferential.v); any two representatives
    agree on the tangent cone.  Where zeta(x) != 0, the tangent cone
    is the space associated with xi(x) (definition of zeta), so the
    kernel is {v : T(xi(x)) v and Df x v = 0}: federer_4_3_8_3_kernel
    states this, and federer_4_3_8_3_kernel_tangent states it with
    the tangent cone itself. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  ModuleQuotient GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLinearMaps HilbertFormCompactness
  HausdorffMeasure
  MeasureRestriction ExteriorGrading ExteriorMaps ExteriorNorm
  FiniteExteriorPowers Bilinear ExteriorHomogeneousProducts
  AlternatingForms AlternatingDual LeftInterior InteriorNaturality
  AssociatedSubspace SimpleElementary SimpleOrthonormalFactor
  SimpleCovectors SimpleUnitContraction DualityMaps DualitySimplicity
  DualityAnnihilator SimpleUnitPartialExteriorNorm OrthogonalMaps
  MeasureApproximateTangentUP CurrentRectifiableFieldUP
  MapSliceBallForm SliceRectifiableDifferential SliceRectifiableZeta
  SliceRectifiableZetaSimple SliceRectifiableKernelAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableZetaKernel.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation EN d z:=(exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R d) z).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation hn:=(leq_addl k n).

(** Source for [slice_rectifiable_unit_contraction_kernel]: "v_1,
    ..., v_(m-n) span ker ap Df(x) ... hence zeta(x) = +-c v_1 ^ ...
    ^ v_(m-n)", Federer 4.3.8, p. 445, for a unit simple m-vector xi
    and a linear map L: if xi restricted (/\^n L) Omega != 0, its
    associated space is the space associated with xi intersected with
    ker L.  Supporting lemma (route in the header). *)
Lemma slice_rectifiable_unit_contraction_kernel (L:Hom X Y)
    (xi:exterior_power X (k+n)):
  simple xi->EN N xi = 1->
  left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)!=0->
  forall v,FedererSimple.T
    (left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)) v<->
  FedererSimple.T xi v/\hom_as_linear L v=0.
Proof.
move=>hSimple hUnit.
have [f [eta [hF [hRange [hMap hEta]]]]]:=
  @simple_unit_orthogonal_frame_lift R (k+n) N xi hSimple hUnit.
pose phi:=A_m_dual f (A_m_dual (hom_as_linear L) Omega).
have ->:left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)=
    exterior_power_map f (k+n-n) (left_interior h2 hn eta phi).
  by rewrite -hMap -left_interior_natural.
move=>hz v.
have hphi:phi!=0.
  apply/eqP=>h0;move:hz;rewrite h0.
  by rewrite (bil0r (@left_interior_bilinear R h2 _ n (k+n) hn)) linear0 eqxx.
have hs:simple_covector h2 phi.
  exact:(simple_covector_pullback f (simple_covector_pullback _
    (slice_rectifiable_volume_simple h2 n))).
have heta:eta!=0.
  apply/eqP=>h0;move:hz;rewrite h0.
  by rewrite (bil0l (@left_interior_bilinear R h2 _ n (k+n) hn)) linear0 eqxx.
have [c [t hct]]:exists c (t:(k+n-n).-tuple (R_n R (k+n))),
    left_interior h2 hn eta phi=c*:e_lambda idfun t.
  apply:slice_rectifiable_scaled_product.
  have [k0|kpos]:=posnP k;[right;by rewrite k0 add0n subnn|left].
  have hkn:(n<k+n)%N by rewrite -{1}(add0n n) ltn_add2r.
  exact:(@D_upper_simple_nonzero R h2 (R_n R (k+n)) (k+n) _
    (@coordinate_basisP R (k+n)) eta n hn phi hkn hphi hs).
have hT u:FedererSimple.T (left_interior h2 hn eta phi) u<->
    hom_as_linear L (f u)=0.
  apply:(iff_trans (D_upper_associated_annihilator
    (@coordinate_basisP R (k+n)) hn heta hphi hs u)).
  exact:slice_rectifiable_pullback_annihilator.
move:hz;rewrite hct=>hz.
apply:(iff_trans (slice_rectifiable_map_associated h2 hz v));rewrite -hct.
split=>[[u [<- /hT hu]]|[hv hLv]].
- by split=>//;apply/hRange;exists u.
- have [u hu]:=(hRange v).2 hv.
  by exists u;split=>//;apply/hT;rewrite hu.
Qed.

(** Source for [slice_rectifiable_contraction_kernel]: "xi(x) = c v_1
    ^ ... ^ v_m ... v_1, ..., v_(m-n) span ker ap Df(x)", Federer
    4.3.8, p. 445: for simple nonzero xi and linear L, if xi
    restricted (/\^n L) Omega != 0, its associated space is the space
    associated with xi intersected with ker L.  Supporting lemma. *)
Lemma slice_rectifiable_contraction_kernel (L:Hom X Y)
    (xi:exterior_power X (k+n)):
  xi!=0->simple xi->
  left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)!=0->
  forall v,FedererSimple.T
    (left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega)) v<->
  FedererSimple.T xi v/\hom_as_linear L v=0.
Proof.
move=>hx hs.
have [e [c [he [hc hxi]]]]:=@simple_orthonormal_factor R
  (euclidean_two_nonzero R) X _ (@euclidean_inner_productP R N) (k+n)
  xi hx hs.
have hU:=orthonormal_product_unit_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R N) he.
rewrite hxi (bilZl (@left_interior_bilinear R h2 X n (k+n) hn))=>hz v.
have hz':left_interior h2 hn (e_lambda e (ord_tuple (k+n)))
    (A_m_dual (hom_as_linear L) Omega)!=0.
  by apply/eqP=>h0;move:hz;rewrite h0 scaler0 eqxx.
rewrite (propext (associated_scale_nonzero _ hc v)).
rewrite (propext (associated_scale_nonzero _ hc v)).
exact:(slice_rectifiable_unit_contraction_kernel (product_simple e) hU hz').
Qed.

Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation HW:=(measure_restrict Hm (current_rectifiable_field_locus xi)).

(** Source for [federer_4_3_8_3_kernel]: "ker ap Df(x) is the
    vectorsubspace of R^nu associated with zeta(x) whenever zeta(x)
    != 0", Federer 4.3.8 (3), p. 445.  Direct formalisation of the
    last conclusion of (3), all degrees m-n >= 0 included; ker ap
    Df(x) is read as {v : v in T(xi(x)) and Df x v = 0} (see the
    header). *)
Theorem federer_4_3_8_3_kernel x:zeta x!=0->forall v,
  FedererSimple.T (zeta x) v<->FedererSimple.T (xi x) v/\Df x v=0.
Proof.
move=>hz;have hx:=slice_rectifiable_zeta_nonzero_locus hz.
have [hW [hs [_ hJ]]]:=hx.
move:hz;rewrite slice_rectifiable_zetaE // =>hz v.
have hr p q (e:p=q):exterior_reindex e (0:exterior_power X p)=0.
  by case:q/e.
rewrite (propext (associated_scale_nonzero _ _ v));last first.
  by rewrite invr_eq0 gt_eqF.
rewrite (propext (slice_rectifiable_reindex_associated _ _ v)).
apply:slice_rectifiable_contraction_kernel=>//.
by apply/eqP=>h0;move:hz;rewrite h0 hr scaler0 eqxx.
Qed.

(** Source for [federer_4_3_8_3_kernel_tangent]: "ker ap Df(x) is the
    vectorsubspace of R^nu associated with zeta(x) whenever zeta(x)
    != 0", Federer 4.3.8 (3), p. 445, with ap Df(x) defined on
    Tan^m(H^m restricted W, x) (3.2.16, p. 253).  Direct
    formalisation: the kernel taken inside the approximate tangent
    cone. *)
Theorem federer_4_3_8_3_kernel_tangent x:zeta x!=0->forall v,
  FedererSimple.T (zeta x) v<->
  measure_approximate_tangent_cone hNX HW (k+n) x v/\Df x v=0.
Proof.
move=>hz v;have [_ [_ [hTan _]]]:=slice_rectifiable_zeta_nonzero_locus hz.
by rewrite hTan;exact:federer_4_3_8_3_kernel.
Qed.

End SliceRectifiableZetaKernel.
