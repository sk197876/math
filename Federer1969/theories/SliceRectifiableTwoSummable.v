(** Federer (1969), 4.3.8 (2), p. 444: the weight
      x |-> Phi(f(x)) <zeta(x), psi(x)>
    to which the coarea formula 3.2.22 is applied in the last two lines
    of the computation is H^m summable, for every bounded Baire
    function Phi on R^n and psi in D^(m-n)(U).

    Proof detail supplied (Federer takes it for granted).  The weight
    is H^m measurable (SliceRectifiableTwoMeasurable.v; its product
    with ap J_n f is H^m integrable by lines 1-4 of the computation,
    SliceRectifiableTwoChain.v).  Where zeta(x) != 0, zeta(x) and
    xi(x) are simple (4.3.8 (3) and the hypothesis on xi), hence
    ||zeta(x)|| = |zeta(x)| = |xi(x)| = ||xi(x)|| (1.8.1 and 4.3.8 (3)),
    and x is in K; so
      |<zeta(x), psi(x)>| <= ||zeta(x)|| ||psi(x)|| <= ||xi(x)|| F_K(psi)
    (4.1.7, 4.1.12), and ||xi|| is H^m summable.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP ExteriorGrading AlternatingForms AlternatingPairing
  PairingLinear RealMetricBackground BaireFunctions SmoothCompactSet
  SmoothTestSpaces LipschitzUP NormDifferentialUP CurrentSpaces
  FlatCurrentsUP EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MapSliceDefinition SummableRealFunctionUP
  SummableRealArithmetic CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat SlicePropertiesIntegral
  CurrentCoefficientNorms CurrentDualNorm RealFunctionalNormUP
  CurrentFlatFormSeminormLaws CurrentFlatTestPointBounds
  CurrentSimpleVectorEuclideanNorm PartialFunctionUP PartialFunctionBasic
  PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureAbsoluteSummability TotalScalarMeasurability
  ScalarCountableEmbedding SliceRectifiableZeta SliceRectifiableZetaNorm
  SliceRectifiableZetaSimple SliceRectifiableTwoChain
  SliceRectifiableTwoMeasurable MetricClosedBalls EuclideanLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoSummable.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation chi y r:=(fun z:Y=>if pselect (ball y r z) then 1 else 0:R).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation slice y:=(@map_slice R h2 N n k U hU F hF T hTF y).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation VN d:=(@current_vector_mass R h2 N d).

(** Source for [slice_rectifiable_two_pairing_bound]: |<zeta(x),
    psi(x)>| <= ||xi(x)|| F_K(psi), Federer 4.3.8 (2) and (3), pp.
    444-445, with 1.8.1, p. 38, and 4.1.7, 4.1.12, pp. 357, 367.
    Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_pairing_bound (psi:DT k) x:
  `|pairing (zeta x) (tX k psi x)|<=VN (k+n) (xi x)*Flat psi.
Proof.
have hF0:=real_seminorm_nonnegative 
  (@current_flat_test_is_seminorm R h2 N k U hU K) psi.
have hV0:=real_seminorm_nonnegative
  (@current_vector_mass_real_norm R h2 N (k+n)).1 (xi x).
case:(eqVneq (zeta x) 0)=>[->|hz].
  by rewrite -pairing_leftE linear0 normr0 mulr_ge0.
have[hWx [hS _]]:=slice_rectifiable_zeta_nonzero_locus hz.
have hKx:=@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi x hWx.
have hB:=real_functional_norm_bound
  (@current_mass_pairing_norm R h2 N k (zeta x)) (tX k psi x).
rewrite pairing_rightE in hB.
have hE:VN k (zeta x)=VN (k+n) (xi x).
  rewrite !current_simple_vector_euclidean_norm.
  - have hN:=federer_4_3_8_3_norm hz.
    by rewrite (bool_irrelevance (euclidean_two_nonzero R) h2) in hN.
  - by move=>_.
  - by move=>hk;exact:federer_4_3_8_3_simple.
rewrite hE in hB;apply:(le_trans hB);apply:ler_wpM2l=>//.
exact:current_flat_test_point_bound.
Qed.

(** Source for [slice_rectifiable_two_weight_summable]: the weight
    Phi(f(x)) <zeta(x), psi(x)> of the coarea formula 3.2.22 in the
    proof of Federer 4.3.8 (2), p. 444, is H^m summable (the
    integrability hypothesis of 3.2.22, p. 258).  Supporting lemma
    (proof detail in the header). *)
Lemma slice_rectifiable_two_weight_summable (Phi:Y->R) (psi:DT k):
  is_slice_bounded_baire_function Phi->
  is_measure_summable Hm (real_total_integrand (fun x=>
    Phi (F x)*pairing (zeta x) (tX k psi x))).
Proof.
move=>hPhi.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n).
have[a [_ ha]]:=slice_rectifiable_two_jacobian_integral hXi hT hF psi hPhi.
have hM:=slice_rectifiable_two_weight_measurable hU hXi hF ha.1.
have hR:=scalar_real_integrand_measurable hm
  (real_total_scalar_measurable hm hM).
have[B [hB0 hBound]]:=hPhi.2.
have[b hb]:=current_rectifiable_field_summable hXi.
pose majorant:=real_total_integrand (fun x=>B*Flat psi*VN (k+n) (xi x)).
have hMaj:is_measure_summable Hm majorant.
  exists (B*Flat psi*b).
  exact:(@real_total_integral_scale R _ Hm hm (fun x=>VN (k+n) (xi x)) b
    (B*Flat psi) hb).
apply:(measure_dominated_summable hm hR hMaj _).1.
apply:(measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm)).
move=>x _.
exists (`|Phi (F x)*pairing (zeta x) (tX k psi x)|)%:E,
  (B*Flat psi*VN (k+n) (xi x))%:E;split.
  exists (Phi (F x)*pairing (zeta x) (tX k psi x))%:E;split.
    exact/real_total_integrand_graph.
  by rewrite abse_EFin.
split;first exact/real_total_integrand_graph.
rewrite lee_fin.
apply:(@le_trans _ _ (B*(VN (k+n) (xi x)*Flat psi))).
  rewrite normrM;apply:ler_pM;
    [exact:normr_ge0|exact:normr_ge0|exact:hBound|].
  exact:slice_rectifiable_two_pairing_bound.
by rewrite (mulrC (VN (k+n) (xi x))) mulrA lexx.
Qed.

End SliceRectifiableTwoSummable.
