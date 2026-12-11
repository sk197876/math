(** Federer (1969), 4.3.8 (2), p. 444: the mass of zeta, used to
    dominate the fibre integrands in the passage from one test form
    to all test forms.

    Proof details supplied (Federer passes over them).  At a point x of
    the first case of the definition of zeta (x in W, xi(x) simple and
    associated with Tan^m(H^m restricted W, x), ap J_n f(x) > 0) the
    computation of 4.3.8 (3), p. 445, gives |zeta(x)| = |xi(x)| > 0,
    hence zeta(x) != 0.  Therefore, for H^m almost all x,
      ||zeta(x)|| = ||xi(x)|| (JW(x) inv0(JW(x))),
    with JW = ap J_n f on W and 0 off W, and inv0(t) = t^-1 for t > 0
    and 0 otherwise; so ||zeta|| is H^m measurable, and it is H^m
    summable because ||zeta|| <= ||xi|| (mass = Euclidean norm for
    simple vectors, 1.8.1).  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom ModuleQuotient GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps InnerNorm
  HilbertFormCompactness ExteriorGrading ExteriorMaps ExteriorNorm
  FiniteExteriorPowers Bilinear ExteriorHomogeneousProducts
  AlternatingForms AlternatingDual LeftInterior AssociatedSubspace
  SimpleElementary PartialFunctionUP PartialExteriorNormUP
  MapSliceBallForm SliceRectifiableDifferential SliceRectifiableZeta
  SliceRectifiableZetaNorm SliceRectifiableZetaSimple.
From Federer Require Import RealNormUP NormMetric InnerMetric
  AlternatingPairing PairingLinear HausdorffMeasure MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasurableFunctionUP
  MeasurableAlmostModification MeasurableTotalBasic
  ScalarRemainderMeasurability RealTotalMeasurabilityProjection
  RealMetricBackground BorelFunctionUP SummableRealFunctionUP
  SmoothCompactSet LipschitzUP LipschitzBasic NormDifferentialUP
  PartialFunctionBasic PartialFunctionSourceRestriction
  PartialSourceTotalAgreement PartialFunctionExtensionUP MeasureRestriction
  PartialMetricLipschitz RectifiableSetUP MeasureApproximateJacobianUP
  MeasureApproximateJacobian CurrentLipschitzGlobalPlateau
  RectifiableCoareaJacobianAlmostBound TotalScalarCutoff
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureAbsoluteSummability TotalScalarMeasurability
  ScalarCountableEmbedding SliceRectifiableTwoMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoMassLocus.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation EN d z:=(exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R d) z).
Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [slice_rectifiable_zeta_locus_nonzero]: "|zeta(x)| =
    |xi(x)|", Federer 4.3.8 (3), p. 445, at every x of the first case
    of the definition of zeta, p. 444 (where xi(x) != 0), hence
    zeta(x) != 0 there.  Supporting lemma (proof detail in the
    header). *)
Lemma slice_rectifiable_zeta_locus_nonzero x:
  slice_rectifiable_zeta_locus xi F x->zeta x!=0.
Proof.
move=>hx;have [hW [hs [_ hJ]]]:=hx.
have [d [hNorm hGraph]]:=slice_rectifiable_jacobian_graph hx.
have hE:EN N (zeta x)=EN N (xi x).
  rewrite slice_rectifiable_zetaE // exterior_norm_scale.
  rewrite slice_rectifiable_reindex_norm.
  rewrite (slice_rectifiable_contraction_norm h2 hW hs hGraph hNorm).
  rewrite ger0_norm ?invr_ge0 ?ltW // mulrA mulVf ?mul1r //.
  by rewrite gt_eqF.
apply/negP=>/eqP h0;move:hW;rewrite /current_rectifiable_field_locus /=.
rewrite -(exterior_norm_eq0 (euclidean_two_nonzero R)
  (@euclidean_inner_productP R N)) -hE h0.
by rewrite exterior_norm_zero eqxx.
Qed.

End SliceRectifiableTwoMassLocus.

Section SliceRectifiableTwoMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Hm:=(@hausdorff_measure R XI (k+n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) U F.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation JW:=(fun x:XI=>if pselect (W x) then J x else 0).
Local Notation PT f:=(@partial_function_total XI (real_line_metric R) f).
Local Notation VN d:=(@current_vector_mass R h2 N d).

(** Source for [slice_rectifiable_two_mass_zeta]: ||zeta(x)|| =
    ||xi(x)|| whenever zeta(x) != 0, Federer 4.3.8 (3), p. 445, with
    1.8.1, p. 38 (mass = Euclidean norm for simple vectors).
    Supporting lemma. *)
Lemma slice_rectifiable_two_mass_zeta x:zeta x!=0->
  VN k (zeta x)=VN (k+n) (xi x).
Proof.
move=>hz;have[_ [hS _]]:=slice_rectifiable_zeta_nonzero_locus hz.
rewrite !current_simple_vector_euclidean_norm.
- have hN:=federer_4_3_8_3_norm hz.
  by rewrite (bool_irrelevance (euclidean_two_nonzero R) h2) in hN.
- by move=>_.
- by move=>hk;exact:federer_4_3_8_3_simple.
Qed.

(** Source for [slice_rectifiable_two_mass_measurable]: ||zeta|| is
    H^m measurable, a detail of Federer 4.3.8 (2), p. 444 (needed to
    dominate the integrands <zeta_y, psi>).  Supporting lemma (proof
    detail in the header). *)
Lemma slice_rectifiable_two_mass_measurable:
  is_measure_measurable_function Hm (PT (fun x=>VN k (zeta x))).
Proof.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have[b hb]:=current_rectifiable_field_summable hXi.
have hV:=real_total_measurability_projection hm hb.1.
have hJW:=slice_rectifiable_two_jacobian_measurable hU hXi hF.
have hI:=measurable_total_borel_postcomposition hm hJW
  (@slice_rectifiable_inverse_borel R).
have hP:=measurable_total_real_multiply hm hV
  (measurable_total_real_multiply hm hJW hI).
apply:(measurable_function_almost_equal hm hP).
rewrite /measure_almost_equal partial_function_total_agreement.
have hTan:=(measure_almost_everywhere_on_implication _ _ _).1
  (current_rectifiable_field_tangent hXi).
apply:(measure_almost_everywhere_mono hm _ hTan)=>x hx /=.
case:(eqVneq (zeta x) 0)=>[hz|hz].
  rewrite hz (real_seminorm_zero (current_vector_mass_real_norm h2 N k).1).
  case:pselect=>hWx;last by rewrite mul0r mulr0.
  case:pselect=>hJ;last by rewrite !mulr0.
  have[hs hTx]:=hx hWx.
  have hL:slice_rectifiable_zeta_locus xi F x by [].
  by move:(slice_rectifiable_zeta_locus_nonzero h2 hL);rewrite hz eqxx.
have[hWx [_ [_ hJ]]]:=slice_rectifiable_zeta_nonzero_locus hz.
have->:(if pselect (W x) then J x else 0)=J x.
  by case:pselect=>// /(_ hWx).
have->:(if pselect (0<J x) then (J x)^-1 else 0)=(J x)^-1.
  by case:pselect=>// /(_ hJ).
rewrite mulfV ?gt_eqF // mulr1.
by rewrite slice_rectifiable_two_mass_zeta.
Qed.

(** Source for [slice_rectifiable_two_mass_summable]: ||zeta|| is H^m
    summable, since ||zeta|| <= ||xi|| and xi is H^m summable
    (hypothesis of Federer 4.3.8, p. 444).  Supporting lemma. *)
Lemma slice_rectifiable_two_mass_summable:
  is_measure_summable Hm (real_total_integrand (fun x=>VN k (zeta x))).
Proof.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have hR:=scalar_real_integrand_measurable hm
  (real_total_scalar_measurable hm slice_rectifiable_two_mass_measurable).
have[b hb]:=current_rectifiable_field_summable hXi.
apply:(measure_dominated_summable hm hR (ex_intro _ b hb) _).1.
apply:(measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm)).
move=>x _.
exists (`|VN k (zeta x)|)%:E,(VN (k+n) (xi x))%:E;split.
  exists (VN k (zeta x))%:E;split;first exact/real_total_integrand_graph.
  by rewrite abse_EFin.
split;first exact/real_total_integrand_graph.
rewrite lee_fin ger0_norm;last first.
  exact:(real_seminorm_nonnegative (current_vector_mass_real_norm h2 N k).1).
case:(eqVneq (zeta x) 0)=>[->|hz];last first.
  by rewrite slice_rectifiable_two_mass_zeta.
rewrite (real_seminorm_zero (current_vector_mass_real_norm h2 N k).1).
exact:(real_seminorm_nonnegative (current_vector_mass_real_norm h2 N _).1).
Qed.

End SliceRectifiableTwoMass.
