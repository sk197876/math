(** Federer (1969), 4.3.8 (2), p. 444: H^m measurability of the
    integrand <zeta(x), psi(x)> (Phi o f)(x) used with the coarea
    formula 3.2.22 in the last two lines of the computation.

    Proof detail supplied (Federer takes it for granted).  The
    approximate Jacobian ap J_n f of f = F|W is H^m restricted W
    measurable (3.2.22, pp. 259-260; the library proves it for a
    globally Lipschitzian map, applied here to a Lipschitzian
    plateau G of F, which agrees with F near K, and to the target Z,
    the open 1-tube about a closed ball containing F(K)).  Hence the
    function equal to ap J_n f on W and to 0 off W is H^m measurable.
    Since zeta(x) != 0 only where ap J_n f(x) > 0, one has
      Phi(f(x)) <zeta(x), w(x)>
        = Phi(f(x)) (ap J_n f(x) <zeta(x), w(x)>) inv0(ap J_n f(x))
    with inv0(t) = t^-1 for t > 0 and 0 otherwise, a Borel function;
    the first factor is H^m measurable whenever its H^m integral
    exists (as in lines 1-4 of the computation).  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasurableFunctionUP MeasurableAlmostModification
  MeasurableTotalBasic ScalarRemainderMeasurability
  RealTotalMeasurabilityProjection RestrictedFunctionMeasurability
  RealMetricBackground TopologicalBorel BorelFunctionUP BorelContinuousRegion
  SummableRealFunctionUP SmoothCompactSet LipschitzUP LipschitzBasic
  NormDifferentialUP OpenLocalLipschitzCompact NormCompactFunctionBound
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialZeroExtension PartialSourceTotalAgreement MeasureRestriction
  PartialMetricLipschitz RectifiableSetUP RectifiableCoareaUP
  RectifiableCoareaJacobianMeasurable MeasureApproximateJacobianUP
  MeasureApproximateJacobian CurrentLipschitzGlobalPlateau
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  InnerNormedTopology EuclideanAdditiveGroup CompactSetDistanceProfile
  MetricSetDistanceBasic EuclideanBoundedRectifiability
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  SlicePropertiesDegreeDensity SliceRectifiableZeta
  SliceRectifiableTwoCoarea.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_inverse_borel]: the Borel function
    inv0(t) = t^-1 for t > 0, inv0(t) = 0 otherwise, used to divide by
    ap J_n f(x) in the definition of zeta, Federer 4.3.8, p. 444
    (Borel functions, 2.2.14, p. 70).  Supporting lemma. *)
Lemma slice_rectifiable_inverse_borel (R:realType):
  @is_borel_function (real_line_metric R) (real_line_metric R)
    (fun t=>if pselect (0<(t:R)) then (t:R)^-1 else 0).
Proof.
apply:(@borel_continuous_region_extension (real_line_metric R)
  (real_line_metric R) [set t:real_line_metric R|0<(t:R)]
  (fun t:real_line_metric R=>((t:R)^-1:real_line_metric R)) 0).
  apply:open_borel_set;exact:open_gt.
by move=>t ht;apply:inv_continuous;rewrite gt_eqF.
Qed.

Section SliceRectifiableTwoMeasurable.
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
Local Notation Hn:=(@hausdorff_measure R YI n).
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

(** Source for [slice_rectifiable_two_jacobian_measurable]: ap J_n f,
    f = F|W, extended by 0 off W, is H^m measurable; Federer 3.2.22,
    pp. 259-260, as used (without mention) in the proof of 4.3.8 (2),
    p. 444.  Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_jacobian_measurable:
  is_measure_measurable_function Hm (PT JW).
Proof.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have hW:=@current_rectifiable_locus_measurable R h2 N (k+n) U K xi hXi.
have[G [V [Lip [_ [hKV [_ [hAgree [hPos [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R N n U hU K F hF.
have hGB:@is_metric_lipschitz_bound R XI YI setT G Lip.
  split;first exact:ltW hPos.
  by move=>x y _ _;change (NY (G x-G y)<=Lip*NX (x-y));exact:hBound.
have hG:=metric_lipschitz_of_bound hGB.
have hWG x:W x->G x=F x.
  move=>hx;apply:hAgree;apply:hKV.
  exact:(@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi x hx).
have[M [hM hMB]]:=@norm_class_zero_compact_bounded R X Y NX NY hNX hNY U
  (smooth_compact_carrier K) F (smooth_compact_is_compact K)
  (smooth_compact_in_domain K)
  (@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U F hU hF).
pose A:=[set y:YI | `|y-0|<=M].
have hA:compact A /\ A!=set0.
  split;first exact:euclidean_closed_ball_compact.
  by exists 0;rewrite /A /= subr0 normr0 ltW.
pose B:compact_metric_set YI:=exist _ A (mem_set hA).
have[_ [hZB hZR]]:=@compact_distance_tube_rectifiable R n B 1 ltr01.
pose Z:=[set y|compact_set_distance_profile B y<1].
have hZM:measure_measurable Hn Z.
  by rewrite slice_degree_hausdorff_lebesgue;exact:euclidean_borel_measurable.
have hRange w:W w->Z (G w).
  move=>hw;rewrite hWG //.
  have hK:=@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi w hw.
  have hAy:A (F w) by rewrite /A /= subr0;exact:hMB.
  rewrite /Z /= (metric_set_distance_member
    (compact_set_distance_profile_specification B) hAy).
  exact:ltr01.
have hMeas:=@rectifiable_coarea_jacobian_measurable R (k+n) N n n W Z G
  (current_rectifiable_field_rectifiable hXi) hW hZR hZM hG hRange.
rewrite (@partial_source_total_agreement X Y W G F hWG) in hMeas.
have hZE:=@restricted_measurable_zero_extension R XI (real_line_metric R)
  Hm hm 0 W _ hW hMeas.
apply:(measurable_function_almost_equal hm hZE).
have[Z' [_ [_ hC]]]:=@slice_rectifiable_two_coarea R h2 N n k U hU K xi hXi
  F hF.
have hImg:=rectifiable_coarea_image_law hC.
move/measure_almost_everywhere_on_implication:hImg=>hImg.
apply:(measure_almost_everywhere_mono hm _ hImg)=>x hx.
case:(pselect (W x))=>hWx.
- have[z [d [j [_ [hD [hNorm _]]]]]]:=hx hWx.
  have hJac:has_measure_approximate_jacobian HW (k+n) n fW x j by exists d.
  have hJx:J x=j.
    have hJ':has_measure_approximate_jacobian HW (k+n) n fW x (J x).
      exact:(xgetPex 0 (ex_intro _ j hJac)).
    exact:(partial_function_single_valued
      ((measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJ')
      ((measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJac)).
  exists j;split.
    apply/partial_function_zero_extension_graph;left;split=>//.
    exact/measure_approximate_jacobian_graph.
  change ((if pselect (W x) then J x else 0)=j).
  by case:pselect=>// /(_ hWx).
- exists 0;split.
    by apply/partial_function_zero_extension_graph;right.
  change ((if pselect (W x) then J x else 0)=0).
  by case:pselect.
Qed.

(** Source for [slice_rectifiable_two_weight_measurable]: H^m
    measurability of x |-> Phi(f(x)) <zeta(x), w(x)>, the integrand to
    which the coarea formula 3.2.22 is applied in the last two lines
    of the computation in the proof of Federer 4.3.8 (2), p. 444,
    given the H^m measurability of Phi(f(x)) <zeta(x), w(x)> ap
    J_n f(x) (the integrand of the fourth line).  Supporting lemma
    (proof detail in the header). *)
Lemma slice_rectifiable_two_weight_measurable (Phi:Y->R)
    (w:X->A_m X R^o k):
  is_measure_measurable_function Hm (real_total_integrand (fun x=>
    Phi (F x)*(J x*pairing (zeta x) (w x))))->
  is_measure_measurable_function Hm (PT (fun x=>
    Phi (F x)*pairing (zeta x) (w x))).
Proof.
move=>hh.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have hH:=real_total_measurability_projection hm hh.
have hI:=measurable_total_borel_postcomposition hm
  slice_rectifiable_two_jacobian_measurable
  (@slice_rectifiable_inverse_borel R).
have hP:=measurable_total_real_multiply hm hH hI.
pose h:=fun x=>Phi (F x)*(J x*pairing (zeta x) (w x)).
have hE:(fun x=>(h x*(if pselect (0<(JW x:R)) then (JW x:R)^-1 else 0):
    real_line_metric R))=
  (fun x=>(Phi (F x)*pairing (zeta x) (w x):real_line_metric R)).
  apply:funext=>x;rewrite /h /=.
  case:(eqVneq (zeta x) 0)=>[->|hz].
    by rewrite -pairing_leftE linear0 !mulr0 mul0r.
  have[hWx [_ [_ hJ]]]:=slice_rectifiable_zeta_nonzero_locus hz.
  have->:(if pselect (W x) then J x else 0)=J x.
    by case:pselect=>// /(_ hWx).
  have->:(if pselect (0<J x) then (J x)^-1 else 0)=(J x)^-1.
    by case:pselect=>// /(_ hJ).
  have hJ0:J x!=0 by rewrite gt_eqF.
  by rewrite -mulrA (mulrC (J x*_)) mulKf.
by rewrite -hE;exact:hP.
Qed.

End SliceRectifiableTwoMeasurable.
