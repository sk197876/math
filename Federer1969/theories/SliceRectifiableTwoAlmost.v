(** Federer (1969), 4.3.8 (2), p. 444: the step from the third to the
    fourth line of the computation in the proof of (2),
      <xi(x) restricted <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)>, psi(x)>
        = <zeta(x), psi(x)> ap J_n f(x)   for H^m almost all x,
    combined with the factor Phi(f(x)) of the form Phi ^ Omega.

    Proof detail supplied (Federer: "for H^m almost all x in W").  By
    the hypothesis of 4.3.8 (current_rectifiable_field_tangent), xi(x)
    is simple and Tan^m(H^m restricted W, x) is associated with xi(x)
    for H^m almost all x in W; by 3.2.19 (as in 4.1.30, through
    current_rectifiable_differential_image_conull_domain) f is
    approximately differentiable at H^m almost all x in W, hence has an
    approximate Jacobian there (measure_approximate_jacobian_domain_iff,
    3.2.20, p. 256).  At such x slice_rectifiable_contraction_jacobian
    applies.  Outside W, xi(x) = 0 and zeta(x) = 0, so both sides
    vanish.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps HausdorffMeasure MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic ExteriorGrading ExteriorNorm
  ExteriorHomogeneousProducts AlternatingForms AlternatingDual
  AlternatingPairing PairingLinear LeftInterior
  AssociatedSubspace PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction MeasureApproximateTangentUP
  MeasureApproximateDifferentialUP PartialExteriorNormUP
  MeasureApproximateJacobianUP MeasureApproximateJacobianLaws
  SmoothCompactSet LipschitzUP NormDifferentialUP
  CurrentRectifiableFieldUP CurrentRectifiableDifferentialImageSealed
  CurrentRectifiableDifferentialImageDomain MapSliceBallForm
  SliceRectifiableDifferential SliceRectifiableTopForm
  SliceRectifiableContractionTest SliceRectifiableContractionScalar
  SlicePropertiesIntegral
  SliceRectifiableZeta SliceRectifiableTwoIntegrand.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoAlmost.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation Omega:=(map_slice_volume_form h2 n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation eta:=(@slice_rectifiable_contraction_field R h2 N n k xi F).

(** Source for [slice_rectifiable_two_jacobian_almost]: "<xi(x)
    restricted <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)>, psi(x)> = <zeta(x),
    psi(x)> ap J_n f(x)" for H^m almost all x, the step from the third
    to the fourth line in the proof of Federer 4.3.8 (2), p. 444, as
    an identity of (m-n)-vectors.  Supporting lemma (proof detail in
    the header). *)
Lemma slice_rectifiable_two_jacobian_almost:
  measure_almost_everywhere Hm [set x|eta (fun=>Omega) x=J x*:zeta x].
Proof.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n).
have hHW:is_measure HW by exact:(measure_restrict_is_measure hm).
have hFD:=@current_rectifiable_differential_image_conull_domain R h2 N n
  (k+n) U hU K xi F hXi hF.
have hTan:=(measure_almost_everywhere_on_implication _ _ _).1
  (current_rectifiable_field_tangent hXi).
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_and hm hFD hTan))=>x [[w hw] hTx] /=.
rewrite /slice_rectifiable_contraction_field.
have[hW|hW]:=pselect (W x).
  have hDiff:measure_approximately_differentiable_at NY hNX HW (k+n) fW x.
    have:=(@CurrentRectifiableDifferentialImage.laws R N n (k+n) W F xi x
      w).1 hw.
    by case=>[[hn _]|[d [_ [_ [hd _]]]]];[|exact:hd.1].
  have hJ:=(@measure_approximate_jacobian_domain_iff R N n _ (k+n) n fW x
    hHW).2 hDiff.
  have[hs hT]:=hTx hW.
  exact:(slice_rectifiable_contraction_jacobian h2 hW hs hT hJ).
have hx0:xi x=0 by case:(eqVneq (xi x) 0)=>// hx;case:(hW hx).
rewrite slice_rectifiable_zeta_other;last by case.
rewrite scaler0 hx0.
rewrite ((slice_rectifiable_linear_scale
  ((@left_interior_bilinear _ h2 _ _ _ (leq_addl k n)).1 _)).2).
by rewrite ((slice_rectifiable_linear_scale
  (@exterior_reindex_linear _ _ _ _ (addnK n k))).2).
Qed.

(** Source for [slice_rectifiable_two_integrand_almost]: the integrand
    of [T restricted F^# (Phi ^ Omega)](psi) = int <xi restricted
    <(Phi ^ Omega) o f, /\^n ap Df>, psi> dH^m (4.3.8 (1)) equals
    Phi(f(x)) <zeta(x), psi(x)> ap J_n f(x) for H^m almost all x,
    Federer 4.3.8 (2), p. 444, second to fourth line of the proof
    (with Phi = 1_E).  Supporting lemma; the H^m null set does not
    depend on Phi or on w. *)
Lemma slice_rectifiable_two_integrand_almost:
  measure_almost_everywhere Hm [set x|forall (Phi:Y->R)
    (w:A_m X R^o k),
    pairing (eta (slice_scalar_volume_form h2 Phi) x) w=
      Phi (F x)*(J x*pairing (zeta x) w)].
Proof.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n).
apply:(measure_almost_everywhere_mono hm _
  slice_rectifiable_two_jacobian_almost)=>x hx Phi w.
rewrite (slice_rectifiable_contraction_scalar h2).
rewrite /= in hx;rewrite hx /slice_scalar_volume_form.
rewrite /slice_rectifiable_top_coefficient -!pairing_rightE linearZ /=.
rewrite pairing_rightE slice_rectifiable_top_unit_pairing.
rewrite -[(Phi (F x))%:A]/(Phi (F x) * 1) mulr1;congr (_ * _).
by rewrite /pairing_right_fun -!pairing_leftE linearZ.
Qed.

End SliceRectifiableTwoAlmost.
