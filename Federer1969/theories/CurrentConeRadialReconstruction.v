(** Federer (1969), 4.3.14, pp. 452–454. Every positive slice
    of the rectifiable cone is its unit slice dilated, and the
    cone is the actual radial image of the ray times that slice. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  EuclideanOneCoordinate EuclideanRadialDifferential
  CurrentSpaces CurrentDegreeTransport CurrentSupportGeometry CurrentSupportAgreement
  CurrentIntegrationCriterion CurrentMassZeroDetection
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws CurrentDilation
  IntegralCurrentClassesUP IntegralCurrentLocalClasses LocallyRectifiableCurrentRepresentation TopologicalGroupUP
  IntegralCurrentUnionInclusions CurrentFiniteMassRepresentation CurrentGermLocalGroup
  FlatCurrentsUP MapSliceLocalFlat MeasureUP MeasureBasic MeasureAlmostBasic
  CurrentOrientedCone CurrentConeRadialProduct CurrentConeRadialSmooth CurrentConeRadialOrientation
  CurrentConeRadialSlices CurrentConeRadialReconstructionAction CurrentConeRadialRectifiableCaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialReconstruction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation spt j := (@current_support R h2 n U hU j).
Local Notation tspt j := (@current_test_support R h2 n j U hU).
Local Notation LRect j := (@is_locally_rectifiable_current R h2 n U hU j).
Local Notation Rect j := (@is_rectifiable_current R h2 n U hU j).
Local Notation m := (k+1)%N.
Local Notation d := (1+k)%N.
Local Notation S := [set x : X | N x = 1].
Local Notation f := (@euclidean_radial_norm R n).
Local Notation hf := (@current_cone_radial_lipschitz R n).
Local Notation Tr := (@current_degree_transport R h2 n U hU m d (addnC k 1)).
Local Notation Dil r hr T := (@current_dilation R h2 n k r hr T).
Local Notation E := (@euclidean_one_embed R).
Local Notation At T hT y A := (@is_map_slice_local_at R h2 n 1 k U hU f hf T hT y A).

Local Lemma current_cone_transport_local_rect i j (e : i=j) (T : C i) :
  LRect i T -> LRect j (@current_degree_transport R h2 n U hU i j e T).
Proof. by case: j /e. Qed.

(** Federer (1969), 4.3.14, p. 454, only tests supported away from
    the origin are used in the displayed calculation. In positive
    degree a locally rectifiable difference supported at the origin
    has zero variation by 4.1.28(5), p. 385, and 2.10.2(1), p. 171. *)
Local Lemma current_cone_punctured_support_zero j (T : C j) :
  (0 < j)%N -> LRect j T -> spt j T `<=` [set 0] -> T=0.
Proof.
move=> hj hR hS.
pose hT := @locally_rectifiable_current_representable R h2 n j U hU T hR.
pose mu := @CurrentOpenAmbientVariation.value R h2 n j U hU T hT.
have hm := @current_open_ambient_variation_measure R h2 n j U hU T hT.
have h0 := @current_cone_positive_degree_origin_null R h2 n j T hT hj hR.
have hC := @current_open_ambient_variation_carried R h2 n j U hU T hT.
have hL := @measure_null_union R XT mu hm [set 0] (~` spt j T) h0 hC.
have eV : [set 0] `|` ~` spt j T = (@setT X).
  apply/seteqP; split=> // x _.
  case: (pselect (spt j T x))=> hx; [left; exact: hS x hx | by right].
rewrite eV /mu current_open_ambient_variation_total in hL.
exact: (@current_mass_zero_implies_zero R h2 n j U hU T hL).
Qed.

(** Federer (1969), 4.3.14, pp. 452–454. The original slice is
    rectifiable and supported on the unit sphere, every positive
    slice is its dilation, and the original ray product reconstructs
    the whole cone. *)
Theorem federer_4_3_14_radial_slices_and_reconstruction (T : C m)
    (hR : LRect m T) (hT : @is_locally_flat_current R h2 n m U hU T) :
  is_oriented_current_cone T ->
  exists Q : C k, exists hQ : spt k Q `<=` S,
    [/\ Rect k Q, At T hT (E 1) Q,
      (forall (r : R) (hr : 0<r), Rect k (Dil r hr Q) /\ At T hT (E r) (Dil r hr Q)) &
      Tr T = @current_cone_radial_product R h2 n k Q hQ ].
Proof.
move=> hC.
have [Q [hQR [hUnit [hQ hAll]]]] := @current_cone_radial_slices R h2 n k T hR hT hC.
exists Q,hQ; split=> //.
pose D := @current_cone_radial_product R h2 n k Q hQ.
pose hRep := @locally_rectifiable_current_representable R h2 n m U hU T hR.
have hm : (0<m)%N by rewrite addn1.
have hd : (0<d)%N by rewrite add1n.
have hOrient := @current_cone_radial_orientation R h2 n m T hRep hm hR hC.
have hQc := @current_cone_radial_sphere_support_compact R h2 n k Q hQ.
have hQRep := current_finite_mass_representation (rectifiable_current_is_flat_finite_mass hQR).2.
have hArc := @current_cone_radial_reconstruction_action R h2 n k T hT hRep Q hQ hQc hQRep
  hOrient (fun t ht => (hAll t ht).2).
pose W := ~` [set (0 : X)].
have hW : @open XT W.
  apply: closed_openC; apply: accessible_closed_set1.
  exact: hausdorff_accessible (@metric_hausdorff R XT).
have hSupp := @current_support_difference_agreement R h2 n d U hU (Tr T) D W hW
  (fun phi hPhi => hArc phi (fun h => hPhi 0 h (erefl _))).
have hDiff : spt d (Tr T-D) `<=` [set 0].
  move=> x hx; apply: contrapT=> hx0.
  exact: (hSupp x hx).2 hx0.
have hCap := @current_cone_rectifiable_unit_cap R h2 n k Q hQ hQR.
have hD := @current_cone_radial_product_locally_rectifiable R h2 n k Q hQ hCap.
have hTR := current_cone_transport_local_rect (addnC k 1) hR.
have hGrp := @locally_rectifiable_current_subgroup R h2 n d U hU.
have hN := @subgroup_inv (C d) _ _ _ (LRect d) hGrp D hD.
have hLocal : LRect d (Tr T-D) := @subgroup_mul (C d) _ _ _ (LRect d) hGrp (Tr T) (-D) hTR hN.
apply/eqP; rewrite -subr_eq0; apply/eqP.
exact: (current_cone_punctured_support_zero hd hLocal hDiff).
Qed.
End CurrentConeRadialReconstruction.
