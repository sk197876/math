(** Federer (1969), 4.1.32, p. 393: the
    isometric coordinate parametrisation of a containing
    plane preserves each current mass. Apply the
    preceding nonexpanding image inequality in both
    directions, and recover the current by the
    earlier compact inverse-image law.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCartesianMapPullback
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentJoinAffineSourcePushforward CurrentCartesianMapClass
  CurrentCompactInverseImageEquation CurrentDegreeTransportIdentity
  CompactAffineNonexpandingMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactAffineSectionMass.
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
Variables (f:X->Y) (g:Y->X).
Hypotheses (hF:is_affine_map f) (hG:is_affine_map g).
Hypothesis hCancel:cancel f g.
Hypothesis hFNonexpanding:forall x y,NY (f x-f y)<=NX (x-y).
Hypothesis hGNonexpanding:forall x y,NX (g x-g y)<=NY (x-y).
Variable T:@current_space R h2 n FullX hFullX m.
Hypothesis hCompact:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n FullX hFullX m T).
Local Notation Q:=(@current_join_affine_current R h2 n nu f hF m T hCompact).
Local Notation hQ:=(@current_join_affine_current_compact R h2 n nu f hF m T hCompact).

(** Source for [compact_affine_section_mass]:
    the exact mass equality under an isometric
    affine section, supporting the final decomposition
    of 4.1.32, p. 393. Compactness and
    finite mass suffice; normality, flatness and
    a nonzero current are unnecessary. *)
Theorem compact_affine_section_mass:
  (@CurrentMass.value R h2 n m FullX hFullX T< +oo)%E->
  @CurrentMass.value R h2 nu m FullY hFullY Q=
    @CurrentMass.value R h2 n m FullX hFullX T.
Proof.
move=>hFinite.
pose hFS:=@current_cartesian_factor_open_class R n nu FullX hFullX f
  (@euclidean_affine_map_smooth R n nu FullX hFullX f hF).
pose hGS:=@current_cartesian_factor_open_class R nu n FullY hFullY g
  (@euclidean_affine_map_smooth R nu n FullY hFullY g hG).
have hUpper:=@compact_affine_nonexpanding_mass R h2 n nu m f hF
  hFNonexpanding T hCompact hFinite.
have hFiniteQ:(@CurrentMass.value R h2 nu m FullY hFullY Q< +oo)%E.
  exact:le_lt_trans hUpper hFinite.
have hImageEquation:=@current_compact_inverse_image_equation R h2 n nu f g
  hFS hGS hCancel m T hCompact m (erefl m) Q hQ.
rewrite !current_degree_transport_identity in hImageEquation.
have hRecovery:@current_join_affine_current R h2 nu n g hG m Q hQ=T.
  apply:hImageEquation;reflexivity.
have hLower:=@compact_affine_nonexpanding_mass R h2 nu n m g hG
  hGNonexpanding Q hQ hFiniteQ.
rewrite hRecovery in hLower.
apply/eqP; rewrite eq_le; apply/andP; exact: conj hUpper hLower.
Qed.
End CompactAffineSectionMass.
