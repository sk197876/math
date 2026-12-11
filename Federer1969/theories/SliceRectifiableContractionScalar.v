(** Federer (1969), 4.3.8 (1), p. 444, supplied proof detail: the
    (m-n)-vector field xi restricted <phi o f, /\^n ap Df> of (1)
    depends on phi(F(x)) linearly; since phi(F(x)) = c Omega with
    c = <e_1 ^ ... ^ e_n, phi(F(x))> (SliceRectifiableTopForm), its
    pairing with any (m-n)-form w equals c times the pairing for the
    constant form Omega.  Outside K, where xi = 0 (4.1.30, p. 387), the
    pairing vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenDomainLaws NormDifferentialLinear InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureIntegralUP
  ExteriorGrading ExteriorHomogeneousProducts AlternatingForms
  AlternatingDual AlternatingPairing AlternatingProduct ExteriorMaps
  LeftInterior ScalarCoefficients LipschitzUP
  SmoothCompactSet SmoothTestSpaces SmoothFormPullbackUP
  SmoothFormPullbackSealed SummableRealFunctionUP CurrentSpaces
  FlatCurrentsUP CurrentTestFormProduct CurrentContraction
  CurrentDegreeTransport CurrentCartesianZeroSwapSlice
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableSourceSupport
  EuclideanBlockLinearMaps MapSliceTopAction MapSliceCurrent
  MapSliceSmoothContraction MapSliceSupport SliceGraphMaps
  SliceGraphCurrents SliceRectifiableAlgebra SliceRectifiableDifferential
  SliceRectifiableGraphAction SliceRectifiableProjectionAction
  SliceRectifiableTestBaire PairingLinear LeftInterior
  SliceRectifiableContractionTest MapSliceBallForm SliceRectifiableTopForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_linear_scale]: f(s v) = s f(v) and
    f(0) = 0 for a linear map f, Federer 1.1.1, p. 9; supplied detail
    for 4.3.8 (1), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_linear_scale (R:realType) (V W:lmodType R)
    (f:V->W):
  linear f->(forall s v,f (s*:v)=s*:f v) /\ f 0=0.
Proof.
move=>hf.
have h0:f 0=0.
  by have:=hf (-1) 0 0;rewrite scaler0 addr0 scaleN1r addNr.
by split=>// s v;have:=hf s v 0;rewrite addr0 h0 addr0.
Qed.

Section SliceRectifiableContractionScalar.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation A:=(A_m Y R^o n).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation c:=(@slice_rectifiable_top_coefficient R n).
Variable U:set X.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Local Notation eta:=(@slice_rectifiable_contraction_field R h2 N n k xi F).

(** Source for [slice_rectifiable_contraction_scalar]: <xi restricted
    <phi o f, /\^n ap Df>(x), w> = c(phi(f x)) <xi restricted <Omega,
    /\^n ap Df>(x), w>, Federer 4.3.8 (1), p. 444, with phi(f x) =
    c(phi(f x)) Omega (1.3.4, p. 16).  Supporting lemma. *)
Lemma slice_rectifiable_contraction_scalar (phi:Y->A) (x:X)
    (w:A_m X R^o k):
  pairing (eta phi x) w=c (phi (F x))*pairing (eta (fun=>Omega) x) w.
Proof.
rewrite /slice_rectifiable_contraction_field.
rewrite {1}(slice_rectifiable_top_decomposition h2 (phi (F x))).
rewrite ((slice_rectifiable_linear_scale (@A_m_dual_linear _ _ _ _ _ n)).1).
rewrite (((slice_rectifiable_linear_scale
  ((@left_interior_bilinear _ h2 _ _ _ (leq_addl k n)).2 (xi x)))).1).
rewrite ((slice_rectifiable_linear_scale
  (@exterior_reindex_linear _ _ _ _ (addnK n k))).1).
by rewrite -pairing_leftE linearZ pairing_leftE.
Qed.

(** Source for [slice_rectifiable_contraction_outside]: the field
    xi restricted <phi o f, /\^n ap Df> vanishes outside K, since xi
    does, Federer 4.1.30, p. 387, and 4.3.8 (1), p. 444.  Supporting
    lemma. *)
Lemma slice_rectifiable_contraction_outside (phi:Y->A) (x:X)
    (w:A_m X R^o k):
  ~smooth_compact_carrier K x->pairing (eta phi x) w=0.
Proof.
move=>hK.
rewrite /slice_rectifiable_contraction_field.
rewrite (current_rectifiable_field_outside hXi hK).
rewrite ((slice_rectifiable_linear_scale
  ((@left_interior_bilinear _ h2 _ _ _ (leq_addl k n)).1 _)).2).
rewrite ((slice_rectifiable_linear_scale
  (@exterior_reindex_linear _ _ _ _ (addnK n k))).2).
by rewrite -pairing_leftE linear0.
Qed.
End SliceRectifiableContractionScalar.
