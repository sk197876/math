(** Federer (1969), 4.3.8 (1), p. 444, supplied proof detail for "every
    bounded Baire form phi": the generators.  Every continuous bounded
    n-form w on R^n satisfies (1) at psi in D^(m-n)(U): by 4.1.5,
    p. 349 (CurrentContinuousTestApproximation), test forms theta_j
    converge to w uniformly on a closed ball containing f(J) u f(K),
    (1) holds for theta_j (federer_4_3_8_1_test_form), and the closure
    lemma passes to the limit.  Also two auxiliary facts on sequences:
    pointwise limits in a normed space in epsilon form, and the
    null sequence d / (j + 2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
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
  SliceRectifiableTestBaire PartialFunctionPostcomposition
  PartialAbsolutePartsGraph MeasureIntegralAbsolute
  MeasureIntegralGraphEquivalence
  SummableRealArithmetic NormClassZeroWhole CurrentLipschitzCompactImage
  CurrentContinuousTestApproximation CurrentCoefficientNorms MapSliceBallForm
  SliceRectifiableContractionTest SliceRectifiableTopForm
  SliceRectifiableContractionScalar SliceRectifiableContractionClosure
  PointwiseLimit AdmissibleDeformationPushforward
  BoundaryRectifiabilityLocalReplacement BaireFunctions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_pointwise_eps]: a pointwise limit
    in a normed space (2.2.15, p. 70) in epsilon form, Federer 2.1.1,
    p. 51; supplied detail for 4.3.8 (1), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_pointwise_eps (R:realType) (V:lmodType R)
    (NV:V->R) (hNV:is_real_norm NV) (T:Type)
    (f:nat->T->real_norm_metric_space hNV)
    (g:T->real_norm_metric_space hNV):
  is_pointwise_limit f g->forall x (eps:R),0<eps->
    exists M:nat,forall j,(M<=j)%N->NV (f j x-g x)<eps.
Proof.
move=>hfg x eps heps.
have hNb:=@nbhsx_ballx R (real_norm_metric_space hNV) (g x) eps heps.
rewrite -(@metricType_numDomainType.ball_mdistE R
  (real_norm_metric_space hNV)) in hNb.
have[M _ hM]:=hfg x _ hNb.
exists M=>j hj.
have h:mdist (g x) (f j x)<eps:=hM j hj.
by move:h;rewrite real_norm_metric_distanceE (real_seminorm_subtract hNV.1).
Qed.

(** Source for [slice_rectifiable_vanishing_step]: 0 < d / (j + 2) < d
    and d / (j + 2) -> 0 (Archimedean property), supplied detail for
    Federer 4.3.8 (1), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_vanishing_step (R:realType) (d:R):0<d->
  (forall j:nat,0<d/(j.+2)%:R /\ d/(j.+2)%:R<d) /\
  forall delta:R,0<delta->exists M:nat,forall j,(M<=j)%N->
    d/(j.+2)%:R<delta.
Proof.
move=>hd;split.
  move=>j;have hj:(0:R)<(j.+2)%:R by rewrite ltr0n.
  split;first exact:divr_gt0.
  by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
move=>delta hdelta.
have hb:=@archi_boundP R (d/delta) (ltW (divr_gt0 hd hdelta)).
exists (Num.bound (d/delta))=>j hj.
have hj2:(0:R)<(j.+2)%:R by rewrite ltr0n.
have hjM:(Num.bound (d/delta)<=j.+2)%N.
  by rewrite (leq_trans hj) // -addn2 leq_addr.
rewrite ltr_pdivrMr //.
move:hb;rewrite ltr_pdivrMr // =>hlt.
apply:(lt_le_trans hlt);rewrite [_*delta]mulrC.
by rewrite ler_wpM2l ?ler_nat // ltW.
Qed.

Section SliceRectifiableContractionGenerator.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=(inner_norm_real_norm
  (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation A:=(A_m Y R^o n).
Local Notation DY:=(@current_test_space R h2 n FullY hFullY n).
Local Notation tY phi:=(@current_test_value R h2 n FullY hFullY n phi).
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
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation q:=(@euclidean_last_block R N n).
Local Notation hQL:=(@slice_graph_last_lipschitz R N n U hU).
Local Notation hq:=(@federer_4_3_7_last_class_infinity R N n U hU).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation SF phi:=(@map_slice_form_contraction R h2 N n k U hU F hF
  T hTF phi).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation E x:=(hom_as_linear (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x))).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation eta:=(@slice_rectifiable_contraction_field R h2 N n k xi F).
Local Notation I phi psi x:=(pairing (eta phi x) (tX k psi x)).
Local Notation P phi psi:=(is_measure_integral Hm
  (real_total_integrand (fun x=>I phi psi x))
  (@current_value R h2 N U hU k (SF phi) psi)%:E).

(** Source for [slice_rectifiable_contraction_generator]: (1) of
    Federer 4.3.8, p. 444, for a continuous bounded n-form w on R^n,
    by uniform approximation with test forms on compact sets, 4.1.5,
    p. 349, and the closure under bounded convergence (4.3.1, p. 436;
    2.4.9, p. 85).  Supporting lemma (generators of the Baire class,
    2.2.15, p. 70). *)
Lemma slice_rectifiable_contraction_generator (J:smooth_compact_set hNX U)
    (hJ:@is_flat_current_supported_in R h2 N (k+n) U hU J T) (psi:DT k)
    (w:Y->A) (Bw:R):
  continuous (fun y:YT=>(w y:real_norm_metric_space hAN))->0<=Bw->
  (forall y,AN (w y)<=Bw)->P w psi.
Proof.
move=>hw hBw hwB.
pose KJ:=@current_lipschitz_compact_image R N n U FullY hU F
  (fun _ _=>Logic.I) hF J.
pose KK:=@current_lipschitz_compact_image R N n U FullY hU F
  (fun _ _=>Logic.I) hF K.
have[cJ hcJ]:=@admissible_compact_norm_bound R n _
  (smooth_compact_is_compact KJ).
have[cK hcK]:=@admissible_compact_norm_bound R n _
  (smooth_compact_is_compact KK).
pose KB:=@closed_ball_index R n 0 (Num.max cJ cK).
have hFB x:smooth_compact_carrier J x\/smooth_compact_carrier K x->
    smooth_compact_carrier KB (F x).
  rewrite /KB /closed_ball_index /= subr0.
  case=>hx.
    apply:(le_trans (hcJ (F x) _));last by rewrite le_max lexx.
    by rewrite current_lipschitz_compact_image_carrier;exists x.
  apply:(le_trans (hcK (F x) _));last by rewrite le_max lexx orbT.
  by rewrite current_lipschitz_compact_image_carrier;exists x.
have hcw:=@norm_continuous_whole_class_zero R Y A NY AN hNY hAN w hw.
have[Pt hPt]:=@current_continuous_test_approximation R h2 n n FullY hFullY
  KB w hcw.
have[d1 [hd1 hD1]]:=hPt 1 ltr01.
have[he hM]:=slice_rectifiable_vanishing_step hd1.
apply:(@slice_rectifiable_contraction_closure R h2 N n k U hU K xi hXi T
  hT F hF J hJ psi (fun j=>tY (Pt (d1/(j.+2)%:R))) w (1+Bw)).
- by move=>j;exact:slice_rectifiable_test_form_baire.
- split;first exact:continuous_baire_function.
  by exists Bw.
- move=>j.
  exact:(@federer_4_3_8_1_test_form R h2 N n k U hU K xi hXi T hT F hF
    (Pt (d1/(j.+2)%:R)) psi).
- move=>j x hx.
  have h:=hD1 _ (he j).1 (he j).2 _ (hFB x hx).
  have:=real_seminorm_triangle hAN.1 (tY (Pt (d1/(j.+2)%:R)) (F x)-w (F x))
    (w (F x)).
  rewrite subrK;have:=hwB (F x);lra.
move=>x hx eps heps.
have[delta [hdelta hDelta]]:=hPt eps heps.
have[M hMd]:=hM delta hdelta.
exists M=>j hj.
exact:(hDelta _ (he j).1 (hMd j hj) _ (hFB x hx)).
Qed.
End SliceRectifiableContractionGenerator.
