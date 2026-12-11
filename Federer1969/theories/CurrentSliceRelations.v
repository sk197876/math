(** Federer (1969), 4.2.1, p. 396: boundary, strict-band difference and
    corrected unscaled flat-norm identities for plus slices.  The p. 396
    line 16 erratum changes the preceding F_{m-1,K} subscript only.  No
    Lipschitz factor of u occurs in the flat estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct CurrentDomain
  CurrentSpaces CurrentSpaces CurrentIntegrationCriterion CurrentBoundary
  CurrentBoundarySquared CurrentRepresentableLinear
  CurrentSupportExtensionality CurrentSupportLinearUnion CurrentSupportNegate
  CurrentSupportGeometry SmoothCompactSet CurrentFlatNorm CurrentMassSealed
  NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionIntersection
  CurrentSlicesUP CurrentFlatMassComparison CurrentFiniteMassNegation
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports
  numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_slice_open_closed_band]: the strict lower, closed upper
    band in Federer 4.2.1, p. 396. *)
Definition current_slice_open_closed_band (R:realType) (n:nat)
    (U:set (R_n R n)) (u:R_n R n->R) (r s:R):set (current_domain R n U):=
  @current_slice_strict_superlevel R n U u r `&`
  @current_slice_closed_sublevel R n U u s.

Section CurrentSliceBandPartition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).

(** Source for [current_slice_open_closed_band_measurable]: measurability of
    the band in Federer 4.2.1, p. 396, by 4.1.7, p. 356, 2.2.14, p. 70,
    and 2.1.3(2), p. 55. *)
Theorem current_slice_open_closed_band_measurable k (Q:C k)
    (hQ:@is_integration_representable_current R h2 n k U hU Q) r s:
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU Q hQ)
    (@current_slice_open_closed_band R n U u r s).
Proof.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n k U hU Q hQ)).
apply:(@measure_measurable_intersection R UT _ hm).
- exact:(@current_slice_strict_superlevel_measurable R h2 n U hU u hu k Q hQ r).
- exact:(@current_slice_closed_sublevel_measurable R h2 n U hU u hu k Q hQ s).
Qed.

(** Source for [current_slice_closed_sublevel_restriction_band]: the band
    decomposition behind the difference identity in Federer 4.2.1, p. 396,
    by the finite-partition law of 4.1.7, p. 356.  The arbitrary represented
    current has no normality or finite-mass premise. *)
Theorem current_slice_closed_sublevel_restriction_band k (Q:C k)
    (hQ:@is_integration_representable_current R h2 n k U hU Q) r s:
  (r<s)%R->
  @current_measurable_restriction R h2 n k U hU Q hQ
    (@current_slice_closed_sublevel R n U u s)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu k Q hQ s)=
  @current_measurable_restriction R h2 n k U hU Q hQ
    (@current_slice_closed_sublevel R n U u r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu k Q hQ r)+
  @current_measurable_restriction R h2 n k U hU Q hQ
    (@current_slice_open_closed_band R n U u r s)
    (@current_slice_open_closed_band_measurable k Q hQ r s).
Proof.
move=>hrs.
pose A:=@current_slice_closed_sublevel R n U u r.
pose B:=@current_slice_closed_sublevel R n U u s.
pose G:=@current_slice_strict_superlevel R n U u r.
pose E:=@current_slice_open_closed_band R n U u r s.
pose hA:=@current_slice_closed_sublevel_measurable R h2 n U hU u hu k Q hQ r.
pose hB:=@current_slice_closed_sublevel_measurable R h2 n U hU u hu k Q hQ s.
pose hG:=@current_slice_strict_superlevel_measurable R h2 n U hU u hu k Q hQ r.
pose hE:=@current_slice_open_closed_band_measurable k Q hQ r s.
pose S:=@current_measurable_restriction R h2 n k U hU Q hQ B hB.
pose hS:=@current_measurable_restriction_representable R h2 n k U hU Q hQ B hB.
pose hAS:=@current_measurable_restriction_set_measurable R h2 n k U hU
  Q hQ B hB hS A hA.
pose hGS:=@current_measurable_restriction_set_measurable R h2 n k U hU
  Q hQ B hB hS G hG.
have hComplement x:A x<->~G x.
  change ((u (set_val x)<=r)<->~(r<u (set_val x))).
  split.
  - move=>hle hlt;have:=le_lt_trans hle hlt;by rewrite ltxx.
  - move=>hNot.
    case:(pselect (u (set_val x)<=r))=>[hle|hnle].
    + exact:hle.
    + exfalso;apply:hNot.
      rewrite ltNge;apply/negP;exact:hnle.
have hPartition:=@current_measurable_restriction_complement_pair R h2 n k U hU
  S hS A G hAS hGS hComplement.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n k U hU Q hQ)).
pose hBA:=@measure_measurable_intersection R UT _ hm B A hB hA.
pose hBG:=@measure_measurable_intersection R UT _ hm B G hB hG.
have hNestedA:=@current_measurable_restriction_intersection R h2 n k U hU
  Q hQ B hB hS A hA hAS hBA.
have hNestedG:=@current_measurable_restriction_intersection R h2 n k U hU
  Q hQ B hB hS G hG hGS hBG.
have hBASet:(B `&` A)=A.
  apply/seteqP;split;first by move=>x [_ hx].
  move=>x hx;split=>//;exact:le_trans hx (ltW hrs).
have hBGSet:(B `&` G)=E.
  exact:(@setIC UT B G).
have hRenameA:=@current_measurable_restriction_set_congruence R h2 n k U hU
  Q hQ (B `&` A) A hBA hA hBASet.
have hRenameG:=@current_measurable_restriction_set_congruence R h2 n k U hU
  Q hQ (B `&` G) E hBG hE hBGSet.
change (S=@current_measurable_restriction R h2 n k U hU Q hQ A hA+
  @current_measurable_restriction R h2 n k U hU Q hQ E hE).
by rewrite hNestedA hNestedG hRenameA hRenameG in hPartition.
Qed.
End CurrentSliceBandPartition.

Section CurrentSliceBoundaryRelation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:C m.+2.
Hypothesis hT:@is_integration_representable_current R h2 n m.+2 U hU T.
Hypothesis hBT:@is_integration_representable_current R h2 n m.+1 U hU
  (@current_boundary R h2 n m.+1 U hU T).

(** Source for [current_slice_double_boundary_represented]: representability
    of the double boundary follows from boundary squared zero in Federer
    4.1.7, p. 356. *)
Lemma current_slice_double_boundary_represented:
  @is_integration_representable_current R h2 n m U hU
    (@current_boundary R h2 n m U hU
      (@current_boundary R h2 n m.+1 U hU T)).
Proof. rewrite current_boundary_squared;exact:represented_current_zero. Qed.

(** Source for [current_boundary_slice_plus]: the boundary-of-plus-slice sign
    relation in Federer 4.2.1, p. 396.  The ordinary predecessor boundary is
    absent in degree one; this statement therefore starts with a current of
    degree at least two. *)
Theorem current_boundary_slice_plus r:
  @current_boundary R h2 n m U hU
    (@current_slice_plus R h2 n m.+1 U hU u hu T hT hBT r)=
  -@current_slice_plus R h2 n m U hU u hu
    (@current_boundary R h2 n m.+1 U hU T) hBT
    current_slice_double_boundary_represented r.
Proof.
pose G:=@current_slice_strict_superlevel R n U u r.
pose hG:=@current_slice_strict_superlevel_measurable R h2 n U hU u hu m
  (@current_boundary R h2 n m U hU
    (@current_boundary R h2 n m.+1 U hU T))
  current_slice_double_boundary_represented r.
pose TG:=@current_measurable_restriction R h2 n m.+2 U hU T hT G
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m.+2 T hT r).
pose BG:=@current_measurable_restriction R h2 n m.+1 U hU
  (@current_boundary R h2 n m.+1 U hU T) hBT G
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m.+1
    (@current_boundary R h2 n m.+1 U hU T) hBT r).
have hZeroRestricted:
    @current_measurable_restriction R h2 n m U hU
      (@current_boundary R h2 n m U hU
        (@current_boundary R h2 n m.+1 U hU T))
      current_slice_double_boundary_represented G hG=0.
  pose hSubset:=@current_measurable_restriction_support_subset R h2 n m U hU
    (@current_boundary R h2 n m U hU
      (@current_boundary R h2 n m.+1 U hU T))
    current_slice_double_boundary_represented G hG.
  apply:(@current_empty_support_iff_zero R h2 n m U hU _).1=>x hx.
  have hxSupport:=hSubset x hx.
  rewrite current_boundary_squared in hxSupport.
  exact:((@current_empty_support_iff_zero R h2 n m U hU (0:C m)).2
    (erefl 0) x hxSupport).
rewrite /current_slice_plus.
fold G hG TG BG.
rewrite !linearB hZeroRestricted.
change (@current_boundary R h2 n m U hU BG-
  @current_boundary R h2 n m U hU
    (@current_boundary R h2 n m.+1 U hU TG)=
  -0- -@current_boundary R h2 n m U hU BG).
rewrite current_boundary_squared.
by rewrite subr0 oppr0 sub0r opprK.
Qed.
End CurrentSliceBoundaryRelation.

Section CurrentSliceDifferenceRelation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:C m.+1.
Hypothesis hT:@is_integration_representable_current R h2 n m.+1 U hU T.
Hypothesis hBT:@is_integration_representable_current R h2 n m U hU
  (@current_boundary R h2 n m U hU T).
Variables r s:R.
Hypothesis hrs:(r<s)%R.
Local Notation E:=(@current_slice_open_closed_band R n U u r s).

(** Source for [current_slice_plus_difference_identity]: the strict-band
    difference of plus slices in Federer 4.2.1, p. 396, obtained from the
    closed-sublevel forms and linearity of the boundary. *)
Theorem current_slice_plus_difference_identity:
  @current_slice_plus R h2 n m U hU u hu T hT hBT r-
    @current_slice_plus R h2 n m U hU u hu T hT hBT s=
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT E
    (@current_slice_open_closed_band_measurable R h2 n U hU u hu m
      (@current_boundary R h2 n m U hU T) hBT r s)-
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT E
      (@current_slice_open_closed_band_measurable R h2 n U hU u hu m.+1 T hT r s)).
Proof.
have hRestrictionT:=@current_slice_closed_sublevel_restriction_band
  R h2 n U hU u hu m.+1 T hT r s hrs.
have hRestrictionB:=@current_slice_closed_sublevel_restriction_band
  R h2 n U hU u hu m (@current_boundary R h2 n m U hU T) hBT r s hrs.
have hBoundary:=congr1 (@current_boundary R h2 n m U hU) hRestrictionT.
rewrite linearD in hBoundary.
rewrite !current_slice_plus_closed_sublevel_form hBoundary hRestrictionB.
have hAlgebra (A B P Q:C m):A-P-((A+B)-(P+Q))=Q-B.
  rewrite opprB opprD.
  by rewrite -[P+Q+(-A-B)]addrA subrKA addrA addrACA subrr add0r.
exact:hAlgebra.
Qed.

Variable K:smooth_compact_set hNX U.
Hypothesis hTK:@current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.

(** Source for [current_slice_plus_difference_flat_bound]: the corrected
    unscaled estimate in Federer 4.2.1, p. 396.  In particular the false
    printed Lip(u) factor is absent: the decomposition uses S=-T restricted
    to E. *)
Theorem current_slice_plus_difference_flat_bound:
  (@current_flat_norm R h2 n m U hU K
    (@current_slice_plus R h2 n m U hU u hu T hT hBT r-
      @current_slice_plus R h2 n m U hU u hu T hT hBT s)<=
  @NormalisedCurrent.measure R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT E+
  @NormalisedCurrent.measure R h2 n m.+1 U hU T hT E)%E.
Proof.
pose TE:=@current_measurable_restriction R h2 n m.+1 U hU T hT E
  (@current_slice_open_closed_band_measurable R h2 n U hU u hu m.+1 T hT r s).
pose BE:=@current_measurable_restriction R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT E
  (@current_slice_open_closed_band_measurable R h2 n U hU u hu m
    (@current_boundary R h2 n m U hU T) hBT r s).
have hSupportSlice t:@current_support R h2 n U hU m
    (@current_slice_plus R h2 n m U hU u hu T hT hBT t) `<=`
    smooth_compact_carrier K.
  move=>x hx;exact:hTK x
    (@current_slice_plus_support_current R h2 n m U hU u hu T hT hBT t x hx).
have hSupportDifference:=@current_support_linear_subset R h2 n m U hU K (-1)
  (@current_slice_plus R h2 n m U hU u hu T hT hBT s)
  (@current_slice_plus R h2 n m U hU u hu T hT hBT r)
  (hSupportSlice s) (hSupportSlice r).
rewrite scaleN1r addrC in hSupportDifference.
have hSupportTE:@current_support R h2 n U hU m.+1 TE `<=`
    smooth_compact_carrier K.
  move=>x hx;exact:hTK x
    (@current_measurable_restriction_support_subset R h2 n m.+1 U hU T hT E
      (@current_slice_open_closed_band_measurable R h2 n U hU u hu m.+1 T hT r s)
      x hx).
have hSupportNegTE:@current_support R h2 n U hU m.+1 (-TE) `<=`
    smooth_compact_carrier K.
  by rewrite current_support_negate.
have hResidual:(@current_slice_plus R h2 n m U hU u hu T hT hBT r-
    @current_slice_plus R h2 n m U hU u hu T hT hBT s)-
    @current_boundary R h2 n m U hU (-TE)=BE.
  change ((@current_slice_plus R h2 n m U hU u hu T hT hBT r-
    @current_slice_plus R h2 n m U hU u hu T hT hBT s)-
    @current_boundary R h2 n m U hU (-TE)=BE).
  rewrite current_slice_plus_difference_identity linearN opprK.
  exact:subrK _ _.
have hMassBE:@CurrentMass.value R h2 n m U hU BE=
    @NormalisedCurrent.measure R h2 n m U hU
      (@current_boundary R h2 n m U hU T) hBT E.
  exact:(@current_measurable_restriction_mass R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT E
    (@current_slice_open_closed_band_measurable R h2 n U hU u hu m
      (@current_boundary R h2 n m U hU T) hBT r s)).
have hMassTE:@CurrentMass.value R h2 n m.+1 U hU TE=
    @NormalisedCurrent.measure R h2 n m.+1 U hU T hT E.
  exact:(@current_measurable_restriction_mass R h2 n m.+1 U hU T hT E
    (@current_slice_open_closed_band_measurable R h2 n U hU u hu m.+1 T hT r s)).
pose muB:=@NormalisedCurrent.measure R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT.
pose muT:=@NormalisedCurrent.measure R h2 n m.+1 U hU T hT.
pose hmB:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU
      (@current_boundary R h2 n m U hU T) hBT)).
change ((@current_flat_norm R h2 n m U hU K
  (@current_slice_plus R h2 n m U hU u hu T hT hBT r-
    @current_slice_plus R h2 n m U hU u hu T hT hBT s)<=muB E+muT E)%E).
case:(ltP (muB E+muT E) (+oo)%E)=>hFinite;
  last exact:le_trans (leey _) hFinite.
have hFiniteT:(muT E< +oo)%E.
  exact:le_lt_trans (leeDr _ (measure_nonnegative hmB E)) hFinite.
have hMassTEFinite:(@CurrentMass.value R h2 n m.+1 U hU TE< +oo)%E.
  by rewrite hMassTE.
have hMassNeg:=@current_finite_mass_negation R h2 n m.+1 U hU TE hMassTEFinite.
have hCost:=@current_flat_decomposition_lower_bound R h2 n m U hU K
  (@current_slice_plus R h2 n m U hU u hu T hT hBT r-
    @current_slice_plus R h2 n m U hU u hu T hT hBT s)
  (-TE) hSupportDifference hSupportNegTE.
by rewrite hResidual hMassNeg hMassBE hMassTE in hCost.
Qed.
End CurrentSliceDifferenceRelation.
