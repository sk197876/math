(** Federer (1969), 4.1.32, p. 392: the
    affine coordinate changes are the actual flat-current
    images of 4.1.14. The preceding smooth agreement
    identifies them with the original compact affine
    images used in the polyhedral generation proof.
    No finite-mass or normality premise is needed.
     *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  EuclideanAffineSmooth LipschitzUP CurrentSpaces CurrentSupportGeometry
  CurrentCompactPushforwardAlgebra SmoothCompactSet FlatCurrentsUP
  CurrentLipschitzCompactImage CurrentCompactLipschitzPushforwardSmooth
  CurrentFlatLipschitzPushforwardSealed
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralAffineImages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section PolyhedralFlatAffineImages.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation hFullY:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variable f:X->Y.
Hypothesis hAffine:is_affine_map f.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX f.
Local Notation hImage:=(fun (x:X) (_:True)=>I).
Local Notation hSmooth:=(@euclidean_affine_map_smooth R n nu FullX hFullX f hAffine).
Variable T:@current_space R h2 n FullX hFullX m.
Hypothesis hFlat:@is_flat_current R h2 n m FullX hFullX T.
Local Notation Image:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat).

(** Source for [integral_polyhedral_flat_affine_image]: the
    original flat affine image of an integral polyhedral
    chain is integral polyhedral, supporting the reduction
    in Federer 4.1.32, p. 392. The affine
    predicate already guarantees the displayed local
    Lipschitz condition; any evidence is accepted. *)
Theorem integral_polyhedral_flat_affine_image:
  @is_integral_polyhedral_current R h2 n m FullX hFullX T->
  @is_integral_polyhedral_current R h2 nu m FullY hFullY Image.
Proof.
move=>hPoly;have[K hK]:=hFlat.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 n nu m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat K hK).
rewrite (@current_compact_lipschitz_pushforward_smooth R h2 n nu m
  FullX FullY hFullX hFullY f hImage hLocal K T hK hSmooth).
exact:(@integral_polyhedral_affine_union R h2 n nu m f hAffine T
  (@flat_supported_current_compact R h2 n m FullX hFullX K T hK) hPoly).
Qed.

(** Source for [real_polyhedral_flat_affine_image]: the
    same original image preserves the real polyhedral
    class, required by Federer 4.1.32, p. 393,
    final paragraph. *)
Theorem real_polyhedral_flat_affine_image:
  @is_polyhedral_current R h2 n m FullX hFullX T->
  @is_polyhedral_current R h2 nu m FullY hFullY Image.
Proof.
move=>hPoly;have[K hK]:=hFlat.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 n nu m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat K hK).
rewrite (@current_compact_lipschitz_pushforward_smooth R h2 n nu m
  FullX FullY hFullX hFullY f hImage hLocal K T hK hSmooth).
exact:(@real_polyhedral_affine_union R h2 n nu m f hAffine T
  (@flat_supported_current_compact R h2 n m FullX hFullX K T hK) hPoly).
Qed.
End PolyhedralFlatAffineImages.
