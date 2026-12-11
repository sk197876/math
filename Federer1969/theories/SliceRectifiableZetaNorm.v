(** Federer (1969), 4.3.8 (3), p. 445: |zeta(x)| = |xi(x)| whenever
    zeta(x) != 0.

    Federer: "Whenever zeta(x) != 0 we choose c in R and orthonormal
    base vectors v_1, ..., v_m of Tan^m(H^m restricted W, x) so that
    v_1, ..., v_(m-n) span ker ap Df(x) and xi(x) = c v_1 ^ ... ^ v_m,
    then compute |<v_(m-n+1) ^ ... ^ v_m, <Y_1 ^ ... ^ Y_n, /\^n ap
    Df(x)>>| = ap J_n f(x), hence zeta(x) = +-c v_1 ^ ... ^ v_(m-n)."
    (Misprint, p. 445, line 3: the printed "v_(m-n+1) ^ ... ^ v_n"
    must read "v_(m-n+1) ^ ... ^ v_m"; the pairing with an n-covector
    needs n vectors.)

    Proof route for the norm (same computation, packaged by the
    library): xi(x) = c xi_1 with xi_1 a unit simple m-vector
    (1.7.5, p. 32); an orthogonal map f of R^m onto Tan with
    /\_m f eta = xi_1 for a unit m-vector eta of R^m
    (simple_unit_orthogonal_frame_lift); by 3.2.22 in isometric
    coordinates (partial_exterior_isometric_chart_norm),
    ap J_n f(x) = ||/\_n (ap Df(x) o f)||; by 1.7.11, p. 36
    (embedded_top_contraction_norm) this operator norm equals
    |xi_1 restricted (/\^n ap Df(x)) Omega|, since |Omega| = 1.
    Hence |xi(x) restricted (/\^n ap Df(x)) Omega| = |c| ap J_n f(x)
    = ap J_n f(x) |xi(x)|, which is Federer's computation (the
    orthonormal base v of Tan adapted to the kernel is not needed for
    the norm). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps InnerNorm
  HilbertFormCompactness ExteriorGrading ExteriorMaps ExteriorNorm
  FiniteExteriorPowers Bilinear
  ExteriorHomogeneousProducts AlternatingForms AlternatingDual
  LeftInterior AssociatedSubspace SimpleElementary SimpleOrthonormalFactor
  SimpleUnitPartialExteriorNorm OrthogonalMaps EuclideanLinearJacobian
  PartialFunctionUP PartialExteriorNormUP PartialExteriorNormLaws
  PartialExteriorIsometricChart EmbeddedTopContractionNorm
  EuclideanCoordinateForms CoordinateProjectionVolume
  EuclideanCoordinateVolumes CurrentCoordinateProjectionVolume
  MapSliceBallForm SliceRectifiableDifferential SliceRectifiableZeta.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableZetaNorm.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation EN d z:=(exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R d) z).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation hn:=(leq_addl k n).

(** Source for [slice_rectifiable_reindex_norm]: the identification
    of the degree (k+n)-n with k in "zeta(x) ... the corresponding
    m-n vectors", Federer 4.3.8, p. 444, preserves |.| (1.7.5,
    p. 32).  Supporting lemma. *)
Lemma slice_rectifiable_reindex_norm p q (e:p=q) (z:exterior_power X p):
  EN N (exterior_reindex e z)=EN N z.
Proof. by case:q/e. Qed.

(** Source for [slice_rectifiable_volume_covector]: Omega = DY_1 ^
    ... ^ DY_n is the unit volume covector of R^n, Federer 4.3.1,
    p. 437, and 1.7.5, p. 33.  Supporting lemma. *)
Lemma slice_rectifiable_volume_covector:
  Omega=euclidean_volume_covector R n.
Proof.
have ->:h2=euclidean_two_nonzero R by apply:eq_irrelevance.
rewrite /map_slice_volume_form /euclidean_volume_covector.
have ->:(@euclidean_coordinate_form R n)=@euclidean_coordinate_covector R n.
  by apply:funext=>i;rewrite current_coordinate_covector_original_form.
by [].
Qed.

(** Source for [slice_rectifiable_unit_contraction_norm]:
    "|<v_(m-n+1) ^ ... ^ v_m, <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)>>| =
    ap J_n f(x)", Federer 4.3.8, p. 445 (misprint corrected), for a
    unit simple m-vector xi whose associated space carries the partial
    map d = L|T: the norm of /\_n of d is |xi restricted (/\^n L)
    Omega|.  Supporting lemma (1.7.11, p. 36, and 3.2.22, p. 259, in
    isometric coordinates). *)
Lemma slice_rectifiable_unit_contraction_norm (L:Hom X Y)
    (d:partial_function X Y) (xi:exterior_power X (k+n)):
  simple xi->EN N xi = 1->
  (forall v w,partial_function_graph d v w<->
    FedererSimple.T xi v /\ L v=w)->
  is_partial_exterior_norm n d
    (EN N (left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega))).
Proof.
move=>hSimple hUnit hGraph.
have [f [eta [hF [hRange [hMap hEta]]]]]:=
  @simple_unit_orthogonal_frame_lift R (k+n) N xi hSimple hUnit.
pose D:=hom_of_linear f.
pose H:=hom_comp L D.
have hCoordinate v w:partial_function_graph d v w<->
    exists x,D x=v /\ H x=w.
  split.
  - move=>hValue;have [hv hw]:=(hGraph v w).1 hValue.
    have [x hx]:=(hRange v).2 hv.
    exists x;split;first exact:hx.
    change (L (f x)=w);by rewrite hx.
  - move=>[x [hx hw]];apply:(hGraph v w).2;split.
    + by apply:(hRange v).1;exists x.
    + by rewrite -hx.
have hNorm:=@partial_exterior_isometric_chart_norm R (k+n) N n n D H d
  hF hCoordinate.
have hE:=@embedded_top_contraction_norm R (euclidean_two_nonzero R)
  (R_n R (k+n)) Y X _ _ _ (@euclidean_inner_productP R (k+n))
  (@euclidean_inner_productP R n) (@euclidean_inner_productP R N)
  (k+n) n _ _ (@coordinate_basisP R (k+n)) (@coordinate_basisP R n) hn
  f hF (hom_as_linear H) (hom_as_linear L) (fun=>erefl) eta hEta
  (euclidean_volume_covector R n) (euclidean_volume_covector_unit R n).
rewrite hMap in hE.
rewrite slice_rectifiable_volume_covector.
have ->:h2=euclidean_two_nonzero R by apply:eq_irrelevance.
by rewrite -hE.
Qed.

(** Source for [slice_rectifiable_contraction_norm]: "xi(x) = c v_1
    ^ ... ^ v_m ... hence zeta(x) = +-c v_1 ^ ... ^ v_(m-n)",
    Federer 4.3.8, p. 445, for the norms: |xi restricted (/\^n L)
    Omega| = J |xi| whenever xi is simple and nonzero, d = L|T with T
    associated with xi, and J = ||/\_n d||.  Supporting lemma. *)
Lemma slice_rectifiable_contraction_norm (L:Hom X Y)
    (d:partial_function X Y) (xi:exterior_power X (k+n)) (J:R):
  xi!=0->simple xi->
  (forall v w,partial_function_graph d v w<->
    FedererSimple.T xi v /\ L v=w)->
  is_partial_exterior_norm n d J->
  EN N (left_interior h2 hn xi (A_m_dual (hom_as_linear L) Omega))=
    J*EN N xi.
Proof.
move=>hx hs hGraph hJ.
have [e [c [he [hc hxi]]]]:=@simple_orthonormal_factor R
  (euclidean_two_nonzero R) X _ (@euclidean_inner_productP R N) (k+n)
  xi hx hs.
have hU:=orthonormal_product_unit_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R N) he.
have hG1 v w:partial_function_graph d v w<->
    FedererSimple.T (e_lambda e (ord_tuple (k+n))) v /\ L v=w.
  rewrite -(associated_scale_nonzero _ hc) -hxi;exact:hGraph.
have hN1:=slice_rectifiable_unit_contraction_norm (product_simple e) hU
  hG1.
rewrite (partial_exterior_norm_unique hJ hN1) hxi.
rewrite (bilZl (@left_interior_bilinear R h2 X n (k+n) hn)).
by rewrite !exterior_norm_scale hU mulr1 mulrC.
Qed.

Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [federer_4_3_8_3_norm]: "|zeta(x)| = |xi(x)|
    ... whenever zeta(x) != 0", Federer 4.3.8 (3), p. 445.  Direct
    formalisation of the first conclusion of (3) (proof route in the
    header). *)
Theorem federer_4_3_8_3_norm x:zeta x!=0->EN N (zeta x)=EN N (xi x).
Proof.
move=>hz;have hx:=slice_rectifiable_zeta_nonzero_locus hz.
have [hW [hs [_ hJ]]]:=hx.
have [d [hNorm hGraph]]:=slice_rectifiable_jacobian_graph hx.
rewrite slice_rectifiable_zetaE // exterior_norm_scale.
rewrite slice_rectifiable_reindex_norm.
rewrite (slice_rectifiable_contraction_norm hW hs hGraph hNorm).
rewrite ger0_norm ?invr_ge0 ?ltW // mulrA mulVf ?mul1r //.
by rewrite gt_eqF.
Qed.

End SliceRectifiableZetaNorm.
