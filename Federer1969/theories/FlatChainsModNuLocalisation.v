(** Federer (1969), 4.2.26, p. 424: the localisation bound
      "In particular, assuming that G, H, K are compact subsets of U, we
       obtain the inequality
         F^nu_H(T) <= [1 + 1/dist(U ~ H, G)] F^nu_K(T)
       whenever T in F_(m,K)(U) with spt T c G c Int H;
       to this end we observe that I_(m,K)(U) is F_K dense in F_(m,K)(U)
       and take u(x) = dist(x, G) for x in U, C(r) = H for
       a = 0 < r < dist(U ~ H, G) = b."
    The bound is stated for every b > 0 with b <= |x - y| whenever
    x in U ~ H and y in G, that is for every b in ]0, dist(U ~ H, G)];
    this contains the printed inequality, with 1/dist(U ~ H, G) = 0 when
    U ~ H or G is empty.
    Proof.  By the density, T = A + dS + nu Q with A in R_(m,K)(U),
    S in R_(m+1,K)(U), Q in I_(m,K)(U) and M(A) + M(S) close to
    F^nu_K(T) ([federer_4_2_26_integral_choice]).  The current T itself
    need not have finite mass, so the slicing inequality of p. 424 is
    applied in the following form.  As in the proofs of 4.2.22, p. 418,
    and 4.2.27, p. 432, a cutoff function vanishing near G makes the
    restriction S_1 of S to {u > s} normal for some small s
    ([nu_flat_localisation_cutoff]); with S' the restriction of S to
    {u <= s} one has T = T_1 + dS' with T_1 = A + dS_1 + nu Q of finite
    mass and spt T_1 c {u <= s}.  The pointwise slicing estimate behind
    the slicing inequality ([nu_flat_slice_point],
    FlatChainsModNuSlice.v), with C(r) = H, and the mass estimate of
    4.2.1 for the slices of S_1 over s < r < b give
      F^nu_H(T) <= M(A) + M(S) + M(S)/(b - s) + eta. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity TopologicalGroupUP FiniteCoordinates
  SmoothCompactSet SmoothCompactNeighbourhoods SmoothFunctionSupport
  FunctionalSupportUP VectorSetSum EuclideanClosedSupportTube
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  LebesgueScalarMeasure LebesgueIntervalCharacteristics MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentDegreeTransport
  SmoothCurrentExteriorDerivative CurrentContraction
  CurrentContractionSupport CurrentRepresentableSmoothProducts
  CurrentRepresentableDegreeTransport CurrentRepresentableLinear
  CurrentScalarBoundaryContraction CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentMassFiniteAlgebra
  CurrentFiniteMassRepresentation CurrentVariationSubadditive
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionSupport
  CurrentSlicesUP CurrentSliceNormal CurrentSliceCutoff
  CurrentSliceCutoffIntegral CurrentSliceMonotoneIntegral
  CurrentSliceFlatLength NormalCurrentsUP NormalCurrentBoundary
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableCurrentWitnesses IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  AdmissibleDeformationUP AdmissibleDeformationRectifiableIndex
  FlatChainApproximationDecomposition FlatChainApproximationTheorem
  FlatChainLocalisation FlatChainLocalisationTransfer
  FlatChainLocalisationOpen FlatChainsModNuSize FlatChainsModNuSlice
  FlatChainsModNuCongruence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatLocalisationReal.
Variable R:realType.
Local Notation L1:=(@lebesgue_scalar_measure R).

(** Source for [nu_flat_upper_point]: supporting lemma for "take ...
    C(r) = H for a = 0 < r < dist(U ~ H, G) = b", Federer 4.2.26,
    p. 424: if the upper integral of a nonnegative f over ]a,b[ is at
    most g < k (b - a), then f(r) <= k for some a < r < b. *)
Lemma nu_flat_upper_point (a b g k:R) (f:R->\bar R):
  a<b->0<=k->(forall r,(0<=f r)%E)->
  (measure_subset_upper_integral L1 `]a,b[ (partial_function_total f)<=
    g%:E)%E->
  g<k*(b-a)->exists r,a<r<b/\(f r<=k%:E)%E.
Proof.
move=> hab hk hf hg hgk; apply: contrapT=> hno.
have hPoint r:`]a,b[ r->(k%:E<=f r+0)%E.
  move=> hr; rewrite adde0; apply: contrapT=> hle; apply: hno; exists r.
  split; first by move: hr; rewrite /= in_itv.
  by move/negP: hle; rewrite -ltNge=> /ltW.
have hI:=lebesgue_open_interval_measurable a b.
have h0:=@current_slice_lebesgue_upper_constant R `]a,b[ 0 hI (lexx 0).
rewrite mul0e in h0.
have hH0:=lexx (measure_subset_upper_integral L1 `]a,b[
  (partial_function_total (fun=>0%E))).
rewrite {2}h0 in hH0.
have hk0:(0<=k%:E)%E by rewrite lee_fin.
have hB:=@nu_flat_upper_pair_bound R `]a,b[ (fun=>k%:E) f (fun=>0) g%:E 0
  hPoint hf (fun=>lexx 0) hg hH0 (ltry _) (ltry 0).
rewrite (current_slice_lebesgue_upper_constant hI hk0)
  (lebesgue_open_interval_length (ltW hab)) adde0 -EFinM lee_fin in hB.
by move: hgk; rewrite ltNge hB.
Qed.

(** Source for [nu_flat_localisation_limit]: supporting lemma for
    "F^nu_H(T) <= [1 + 1/dist(U ~ H, G)] F^nu_K(T)", Federer 4.2.26,
    p. 424: a bound y <= F + F/b' for all 0 < b' < b persists for
    b' = b. *)
Lemma nu_flat_localisation_limit (b F y:R):0<b->0<=F->
  (forall b',0<b'->b'<b->y<=F+F/b')->y<=F+F/b.
Proof.
move=> hb hF hall; rewrite leNgt; apply/negP=> hlt.
pose t:=y-(F+F/b).
have et:t=y-(F+F/b) by [].
have ht:0<t by rewrite et subr_gt0.
have htb:0<t*b/2 by rewrite divr_gt0 // mulr_gt0.
pose D:=F+1+t*b/2.
have hD:0<D by rewrite /D; lra.
have hF1:0<F+1 by lra.
pose b':=b*(F+1)/D.
have hb'0:0<b' by rewrite /b' divr_gt0 // mulr_gt0.
have hb'b:b'<b.
  by rewrite /b' ltr_pdivrMr // /D; nra.
have:=hall b' hb'0 hb'b.
have e:F/b'=F/b+F*t/(2*(F+1)).
  rewrite /b' /D; field.
  by rewrite !gt_eqF //; nra.
have hlt2:F*t/(2*(F+1))<t.
  by rewrite ltr_pdivrMr ?mulr_gt0 //; nra.
by rewrite e; lra.
Qed.
End NuFlatLocalisationReal.

Section NuFlatLocalisation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation IntIn E x:=
  (norm_domain_interior NX (smooth_compact_carrier E) x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation bd p T:=(@current_boundary R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation repr p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation normal p T:=(@is_normal_current R h2 n U hU p T).
Local Notation rectifiable p T:=(@is_rectifiable_current R h2 n U hU p T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation d0:=(@smooth_current_exterior_derivative R h2 n 0%N U hU).
Local Notation P k p:=(@current_contraction R h2 n k p U hU).
Local Notation restrict p T hT A hA:=
  (@current_measurable_restriction R h2 n p U hU T hT A hA).

(** Source for [nu_flat_restriction_mass_split]: supporting lemma for
    "take u(x) = dist(x, G)", Federer 4.2.26, p. 424: the restrictions
    of a current S representable by integration to complementary
    ||S|| measurable sets have masses adding up to M(S), by 4.1.7,
    p. 358 (M(S restricted A) = ||S||(A)). *)
Lemma nu_flat_restriction_mass_split p (S:C p) (hS:repr p S) (A B:set UT)
    (hA:measure_measurable (@NormalisedCurrent.measure R h2 n p U hU S hS)
      A)
    (hB:measure_measurable (@NormalisedCurrent.measure R h2 n p U hU S hS)
      B):
  (forall z,A z<->~B z)->
  (M p (restrict p S hS A hA)+M p (restrict p S hS B hB)=M p S)%E.
Proof.
move=> hAB.
rewrite (@current_measurable_restriction_mass R h2 n p U hU S hS A hA)
  (@current_measurable_restriction_mass R h2 n p U hU S hS B hB)
  (@current_represented_mass_total R h2 n p U hU S hS) (hA setT) setTI.
suff ->:[set: UT] `\` A=B by [].
apply/seteqP; split.
- by move=> z [_ hz]; apply: contrapT=> hBz; apply: hz; apply/hAB.
- by move=> z hz; split=> // hAz; exact: (hAB z).1 hAz hz.
Qed.

(** Source for [nu_flat_localisation_interior]: supporting lemma for
    "C(r) = H for a = 0 < r < dist(U ~ H, G) = b", Federer 4.2.26,
    p. 424: with u = dist( , G), every x in U with u(x) <= r < b is an
    interior point of H, if b <= |x - y| for x in U ~ H and y in G. *)
Lemma nu_flat_localisation_interior (G H:Index) (w:X->R) (b r:R) x:
  (forall x y,w x<=w y+NX (x-y))->
  (forall s,euclidean_closed_support_tube (smooth_compact_carrier G) s=
    [set y|w y<=s])->
  (forall x y,U x->~smooth_compact_carrier H x->smooth_compact_carrier G y->
    b<=NX (x-y))->
  U x->r<b->w x<=r->IntIn H x.
Proof.
move=> hw1 hTube hDist hx hrb hwx.
have [rho [hrho hBall]]:=hU hx.
exists (Num.min rho (b-r)); split; first by rewrite lt_min hrho subr_gt0.
move=> h; rewrite lt_min=> /andP [h1 h2'].
have hUxh:=hBall h h1.
have hz:euclidean_closed_support_tube (smooth_compact_carrier G)
    (w (x+h)) (x+h) by rewrite hTube /=.
rewrite /euclidean_closed_support_tube in hz.
move/vector_set_sum_membership: hz=> [a [v [hGa [hv ehv]]]].
apply: contrapT=> hH.
have:=hDist (x+h) a hUxh hH hGa.
rewrite ehv [a+v]addrC addrK=> hbv.
have:=hw1 (x+h) x; rewrite addrAC subrr add0r=> hwxh.
move: hv; rewrite /=; lra.
Qed.

(** Source for [nu_flat_localisation_cutoff]: supporting lemma for
    "take u(x) = dist(x, G)", Federer 4.2.26, p. 424, by the argument of
    4.2.22, p. 418, and 4.2.27, p. 432: if T = Z + dS with Z
    representable by integration, S in R_(m+1,K')(U) and u = 0 on
    spt T, then for alpha in E^0(U) vanishing near spt T and equal to 1
    on {u >= delta} the current S restricted alpha is normal, since
    d(S restricted alpha) = - Z restricted alpha - S restricted
    d alpha; hence, by 4.2.1, S restricted {u > s} is normal for some
    delta < s < 2 delta. *)
Lemma nu_flat_localisation_cutoff (w:X->R) (hw:is_admissible_weight w)
    (K':Index) m (T Z:C m) (S:C m.+1) (hS:repr m.+1 S) (delta:R):
  repr m Z->RectIn K' m.+1 S->T=Z+bd m S->
  (forall x,spt m T x->w x=0)->0<delta->
  exists s,[/\ delta<s,s<2*delta&
    forall hA,normal m.+1 (restrict m.+1 S hS
      (@current_slice_strict_superlevel R n U w s) hA)].
Proof.
move=> hZ hSK eT hT0 hd.
pose hc:=@admissible_weight_continuous R n w hw.
have hp:forall x,spt m T x->w x<delta/2.
  by move=> x hx; rewrite (hT0 x hx); lra.
have hpa:delta/2<delta by lra.
have [alpha [c [d [hpc [hcd [hda [hSupp [hOne hDer]]]]]]]]:=
  @current_slice_cutoff_alpha_exists R h2 n U hU w hc (spt m T)
    (delta/2) delta hpa hp.
have hDisj:forall x,spt m T x->
    ~smooth_function_support hNX U ev0 alpha x.
  move=> x hx hSx; have:=hSupp x hSx; rewrite /= (hT0 x hx)=> hc0.
  by clear -hd hpc hc0; lra.
have hTa:P 0%N m alpha T=0:=
  @current_slice_contraction_disjoint_coefficient_support R h2 n U hU
    0%N m alpha T hDisj.
pose Y0:=@current_degree_transport R h2 n U hU (0+m).+1 (1+m)
  (esym (addSn 0 m)) S.
pose N:=P 0%N m.+1 alpha S.
have hBdS:bd m S=T-Z by rewrite eT [Z+_]addrC addrK.
have hBdN:bd m N=-P 0%N m alpha Z-P 1%N m (d0 alpha) Y0.
  rewrite /N (@current_scalar_boundary_contraction R h2 n m U hU S alpha).
  by rewrite hBdS linearB /= hTa sub0r.
have hZa:=@current_contraction_represented R h2 n 0%N m U hU alpha Z hZ.
have hDerR:=@current_contraction_represented R h2 n 1%N m U hU
  (d0 alpha) Y0 (@represented_current_degree_transport R h2 n U hU
    (0+m).+1 (1+m) (esym (addSn 0 m)) S hS).
have hN:normal m.+1 N.
  split.
  - split; first exact: (@current_contraction_represented R h2 n 0%N m.+1
      U hU alpha S hS).
    change (repr m (bd m N)); rewrite hBdN.
    have h:=represented_current_difference (represented_current_difference
      (@represented_current_zero R h2 n m U hU) hZa) hDerR.
    by rewrite sub0r in h.
  - apply: (@current_support_compact_bound R h2 n m.+1 U hU K').
    apply: subset_trans (@current_contraction_support_subset R h2 n 0%N m.+1
      U hU alpha S) _.
    exact: rectifiable_current_support hSK.
have hAE:=@flat_chain_localisation_open_superlevel_normal_ae R h2 n U hU w
  hw m N hN.
have h2d:delta<2*delta by lra.
have [s [hs1 hs2 hNs]]:=flat_chain_approximation_ae_point hAE h2d.
exists s; split=> // hA.
have hAgree:=@current_slice_cutoff_restriction_agreement R h2 n m U hU
  w hc S hS alpha hN.1.1 delta s (ltW hs1) hOne
  (@current_slice_strict_superlevel_measurable R h2 n U hU w hc m.+1 N
    hN.1.1 s) hA.
by rewrite -hAgree; exact: hNs.
Qed.

(** Source for [nu_flat_localisation_step]: supporting lemma for
    "F^nu_H(T) <= [1 + 1/dist(U ~ H, G)] F^nu_K(T) whenever T in
    F_(m,K)(U) with spt T c G c Int H; to this end we observe that
    I_(m,K)(U) is F_K dense in F_(m,K)(U) and take u(x) = dist(x, G)
    ..., C(r) = H for a = 0 < r < dist(U ~ H, G) = b", Federer 4.2.26,
    p. 424.  For T = A + dS + nu Q with A in R_(m,K)(U), S in
    R_(m+1,K)(U), Q in I_(m,K)(U), a weight u with Lip(u) <= 1 vanishing
    on spt T, and {x in U: u(x) < b} c Int H: for 0 < b' < b and
    eta > 0, F^nu_H(T) <= M(A) + M(S) + M(S)/b' + eta.  With s from
    [nu_flat_localisation_cutoff], S_1 = S restricted {u > s} and
    S' = S restricted {u <= s}, one has T = T_1 + dS' with
    T_1 = A + dS_1 + nu Q; the slicing estimate [nu_flat_slice_point]
    with C(r) = H and the bound of 4.2.1, p. 396, for the upper integral
    of M<S_1,u,r+> over s < r < b give an r with
    F^nu_H(T_1) <= M(A) + M(S_1) + M(S_1)/b' + eta. *)
Lemma nu_flat_localisation_step (w:X->R) (hw:is_admissible_weight w)
    (H K:Index) m (T A Q:C m) (S:C m.+1) (b b' eta:R):
  (forall x y,w x<=w y+NX (x-y))->
  (forall x,spt m T x->w x=0)->
  (forall x r,U x->r<b->w x<=r->IntIn H x)->
  RectIn K m A->RectIn K m.+1 S->IntgIn K m Q->T=A+bd m S+Q*+nu->
  0<b'->b'<b->0<eta->
  (Fnu H m T<=M m A+M m.+1 S+(fine (M m.+1 S)/b'+eta)%:E)%E.
Proof.
move=> hw1 hT0 hIntH hA hS hQ eT hb' hb'b heta.
pose delta:=(b-b')/2.
have hd:0<delta by rewrite /delta; lra.
pose hc:=@admissible_weight_continuous R n w hw.
have hQR:RectIn K m Q:=@nu_flat_integral_rect R h2 n U hU K m Q hQ.
have hQn:=@nu_flat_rect_natmul R h2 n U hU K m Q nu hQR.
pose Z:=A+Q*+nu.
have hZK:RectIn K m Z:=rectifiable_current_add hA hQn.
have hZ:repr m Z:=current_finite_mass_representation
  (rectifiable_current_finite_mass hZK).
have hSX:repr m.+1 S:=current_finite_mass_representation
  (rectifiable_current_finite_mass hS).
have eTZ:T=Z+bd m S by rewrite eT /Z addrAC.
have [s [hs1 hs2 hNs]]:=@nu_flat_localisation_cutoff w hw K m T Z S hSX
  delta hZ hS eTZ hT0 hd.
have hsb:s<b by rewrite /delta in hs2; lra.
(* S_1 = S restricted {u > s} and S' = S restricted {u <= s} *)
have hAX:=@current_slice_strict_superlevel_measurable R h2 n U hU w hc m.+1
  S hSX s.
pose S1:=restrict m.+1 S hSX (@current_slice_strict_superlevel R n U w s)
  hAX.
have hS1N:normal m.+1 S1:=hNs hAX.
have hO:@open XT [set y|s<w y]:=
  (@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R s).
have hSR:rectifiable m.+1 S by exists K.
have hS1R:rectifiable m.+1 S1:=@rectifiable_current_open_restriction R h2
  n U hU m.+1 S hSX [set y|s<w y] hO hAX hSR.
have hBdR:rectifiable m (bd m S1):=
  @flat_chain_localisation_open_boundary_rectifiable R h2 n U hU m S1 hS1N
    hS1R.
pose hVX:=@current_slice_closed_sublevel_measurable R h2 n U hU w hc m.+1 S
  hSX s.
pose S':=restrict m.+1 S hSX (@current_slice_closed_sublevel R n U w s) hVX.
have hPart:forall z,@current_slice_strict_superlevel R n U w s z<->
    ~@current_slice_closed_sublevel R n U w s z.
  move=> z; rewrite /current_slice_strict_superlevel
    /current_slice_closed_sublevel /=.
  split; first by move=> hz hle; move: hz; rewrite ltNge hle.
  by move=> hz; rewrite ltNge; apply/negP.
have eS:S=S1+S':=@current_measurable_restriction_complement_pair R h2 n m.+1
  U hU S hSX _ _ hAX hVX hPart.
have hsplit:(M m.+1 S1+M m.+1 S'=M m.+1 S)%E:=
  @nu_flat_restriction_mass_split m.+1 S hSX _ _ hAX hVX hPart.
have hS'spt:spt m.+1 S' `<=` [set x|w x<=s]:=
  @flat_chain_localisation_open_sublevel_support R h2 n U hU w hw m.+1 S hSX
    s.
have hRSub:=@rectifiable_current_union_subgroup R h2 n m.+1 U hU.
have hS'R:rectifiable m.+1 S'.
  have eS':S'=S-S1 by rewrite eS [S1+S']addrC addrK.
  rewrite eS'; apply: (subgroup_mul hRSub) hSR _.
  exact: (subgroup_inv hRSub) hS1R.
(* a compact neighbourhood K2 of K in U *)
have [K2 hK2]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have hIn2 p (Y:C p):rectifiable p Y->
    spt p Y `<=` smooth_compact_carrier K->RectIn K2 p Y.
  move=> hY hYK.
  apply: (@rectifiable_current_interior_index R h2 n U hU p K2 Y hY).
  by move=> x hx; apply: hK2; exact: hYK x hx.
have hSK:=rectifiable_current_support hS.
have hA2:RectIn K2 m A.
  by apply: hIn2; [exists K|exact: rectifiable_current_support hA].
have hQ2:RectIn K2 m Q.
  by apply: hIn2; [exists K|exact: rectifiable_current_support hQR].
have hS1spt:spt m.+1 S1 `<=` smooth_compact_carrier K.
  move=> x hx; apply: hSK.
  exact: current_measurable_restriction_support_subset hx.
have hS12:RectIn K2 m.+1 S1:=hIn2 _ _ hS1R hS1spt.
have hbS12:RectIn K2 m (bd m S1).
  apply: hIn2=> // x hx; apply: hS1spt.
  exact: current_boundary_support_subset hx.
(* T = T_1 + dS' with T_1 = A + dS_1 + nu Q *)
pose T1:=A+bd m S1+Q*+nu.
have hQn2:=@nu_flat_rect_natmul R h2 n U hU K2 m Q nu hQ2.
have hT1K2:RectIn K2 m T1:=
  rectifiable_current_add (rectifiable_current_add hA2 hbS12) hQn2.
have hT1R:repr m T1:=current_finite_mass_representation
  (rectifiable_current_finite_mass hT1K2).
have eB:bd m S=bd m S1+bd m S' by rewrite {1}eS linearD.
have eT1:T=T1+bd m S'.
  by rewrite eT eB /T1 addrA (addrAC (A+bd m S1)).
have hT1spt:spt m T1 `<=` [set x|w x<=s].
  have eT1':T1=T-bd m S' by rewrite eT1 addrK.
  rewrite eT1'=> x hx.
  have e:T-bd m S'=(-1)*:bd m S'+T by rewrite scaleN1r addrC.
  rewrite e in hx.
  case: (@current_support_linear_union R h2 n m U hU (-1) (bd m S') T x hx).
    by move=> hy; exact: hS'spt x (current_boundary_support_subset hy).
  by move=> hy; rewrite /= (hT0 x hy); clear -hs1 hd; lra.
(* the slices of S_1 over s < r < b *)
have hL1:metric_lipschitz_constant hw.2<=1.
  apply: metric_lipschitz_constant_minimal; split; first exact: ler01.
  move=> x y _ _.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  have e:NX (y-x)=NX (x-y) by rewrite -opprB (real_seminorm_negate hNX.1).
  have:=hw1 x y; have:=hw1 y x; rewrite e=> h1 h3.
  by rewrite ler_norml; apply/andP; split; lra.
have hL0:=metric_lipschitz_constant_nonnegative hw.2.
have hUI:=@current_slice_plus_open_interval_upper_integral R h2 n m U hU w
  hw.2 S1 hS1N s b.
pose muS:=@NormalisedCurrent.measure R h2 n m.+1 U hU S1 hS1N.1.1.
pose band:=current_slice_monotone_between (fun x:UT=>w (set_val x)) s b.
pose hmS:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU S1 hS1N.1.1)).
have hMuLe:(muS band<=M m.+1 S1)%E.
  rewrite (@current_represented_mass_total R h2 n m.+1 U hU S1 hS1N.1.1).
  exact: (measure_mono hmS (subsetT _)).
have hS1fin:(M m.+1 S1< +oo)%E:=rectifiable_current_finite_mass hS12.
have hS1F:M m.+1 S1\is a fin_num.
  by rewrite ge0_fin_numE ?current_mass_nonnegative.
have hMuN:muS band\is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative hmS) //.
  exact: le_lt_trans hMuLe hS1fin.
pose g:=fine (M m.+1 S1).
have hg0:0<=g by rewrite /g fine_ge0 // current_mass_nonnegative.
have hLg:((metric_lipschitz_constant hw.2)%:E*muS band<=g%:E)%E.
  have hmu0:0<=fine (muS band) by rewrite fine_ge0 // measure_nonnegative.
  move: hMuLe; rewrite -(fineK hMuN) -(fineK hS1F) -EFinM !lee_fin -/g.
  by move=> hle; nra.
pose k:=g/b'+eta.
have hk0:0<=k by rewrite /k; apply: addr_ge0; [exact: divr_ge0 hg0 (ltW hb')|
  exact: ltW].
have hgk:g<k*(b-s).
  have hbs:b'<=b-s by rewrite /delta in hs2; lra.
  have:=ler_wpM2l (divr_ge0 hg0 (ltW hb')) hbs.
  rewrite divfK ?gt_eqF // => h1.
  have h3:0<eta*(b-s) by rewrite mulr_gt0 // subr_gt0.
  by rewrite /k mulrDl; lra.
have [r [hr hfr]]:=nu_flat_upper_point hsb hk0
  (fun _=>current_mass_nonnegative _) (le_trans hUI hLg) hgk.
have /andP [hsr hrb]:=hr.
have hIntr:forall x,smooth_compact_carrier K2 x->w x<=r->IntIn H x.
  move=> x hx hwx; apply: hIntH hrb hwx.
  exact: smooth_compact_in_domain K2 x hx.
have hP:=@nu_flat_slice_point R h2 n U hU K2 nu w hw.2 m T1 A Q S1 hT1R hS1N
  H r hA2 hS12 hbS12 hQ2 erefl hIntr.
have hFull:forall z:UT,spt m T1 (set_val z)->
    @current_slice_closed_sublevel R n U w r z.
  move=> z hz; have:=hT1spt _ hz.
  rewrite /current_slice_closed_sublevel /==> hz'.
  by clear -hz' hsr; lra.
rewrite (@current_measurable_restriction_support_full R h2 n m U hU T1 hT1R
  _ _ hFull) in hP.
have hP':(Fnu H m T1<=M m A+M m.+1 S1+k%:E)%E:=le_trans hP (leeD (lexx _) hfr).
have hAfin:(M m A< +oo)%E:=rectifiable_current_finite_mass hA.
have hT1F:(Fnu H m T1< +oo)%E.
  by apply: le_lt_trans hP' _; rewrite !lte_add_pinfty // ltry.
have hT1IF:IFIn H m T1:=@nu_flat_size_finite_integral_flat R h2 n U hU nu H
  m T1 hT1F.
(* dS' in F_(m,H)(U) and F^nu_H(dS') <= M(S') *)
have hS'H:RectIn H m.+1 S'.
  apply: (@rectifiable_current_interior_index R h2 n U hU m.+1 H S' hS'R).
  move=> x hx; exact: hIntH x s hx.1 hsb (hS'spt x hx).
have hbS'IF:IFIn H m (bd m S').
  by exists 0, S'; split; [exact: rectifiable_current_zero|split=> //;
    rewrite add0r].
have hbS'F:(Fnu H m (bd m S')<=M m.+1 S')%E.
  have hD:@nu_flat_decomposition R h2 n U hU H nu m (bd m S') 0 S'.
    split; first exact: rectifiable_current_zero.
    split=> //; exists 0.
    split; first exact: integral_flat_current_zero_supported.
    by rewrite add0r mul0rn addr0.
  apply: le_trans (@nu_flat_size_lower R h2 n U hU H nu m _ _ _ hD) _.
  by rewrite current_mass_zero add0e.
(* conclusion *)
rewrite eT1; apply: le_trans (@federer_4_2_26_flat_size_subadditive R h2 n U
  hU H nu m T1 (bd m S') hT1IF hbS'IF) _.
apply: le_trans (leeD hP' hbS'F) _.
have e:(M m A+M m.+1 S1+k%:E+M m.+1 S'=M m A+(M m.+1 S1+M m.+1 S')+k%:E)%E.
  by rewrite addeAC addeA.
rewrite e hsplit; apply: leeD (lexx _) _.
rewrite lee_fin /k lerD2r ler_pM2r ?invr_gt0 //.
have hSfin:(M m.+1 S< +oo)%E:=rectifiable_current_finite_mass hS.
have hSF:M m.+1 S\is a fin_num.
  by rewrite ge0_fin_numE ?current_mass_nonnegative.
apply: fine_le=> //; rewrite -hsplit; apply: leeDl.
exact: current_mass_nonnegative.
Qed.

(** Source for [federer_4_2_26_localisation_bound]: Federer 4.2.26,
    p. 424, "assuming that G, H, K are compact subsets of U, we obtain
    the inequality F^nu_H(T) <= [1 + 1/dist(U ~ H, G)] F^nu_K(T)
    whenever T in F_(m,K)(U) with spt T c G c Int H".  Direct
    formalisation, for every b > 0 with b <= |x - y| whenever x in
    U ~ H and y in G, i.e. for every 0 < b <= dist(U ~ H, G); b =
    dist(U ~ H, G) gives the printed inequality when U ~ H and G are
    nonempty, and the bound for all b gives F^nu_H(T) <= F^nu_K(T),
    the printed inequality with 1/oo = 0, otherwise.  The hypothesis
    G c Int H, which makes dist(U ~ H, G) > 0, is kept as printed.  If
    G is empty, then T = 0; otherwise u = dist( , G) and
    [nu_flat_localisation_step] with Q from the density of I_(m,K)(U)
    ([federer_4_2_26_integral_choice]) give the bound for b' < b, and
    [nu_flat_localisation_limit] passes to b' = b. *)
Theorem federer_4_2_26_localisation_bound (G H K:Index) m (T:C m) (b:R):
  IFIn K m T->spt m T `<=` smooth_compact_carrier G->
  (forall x,smooth_compact_carrier G x->IntIn H x)->0<b->
  (forall x y,U x->~smooth_compact_carrier H x->smooth_compact_carrier G y->
    b<=NX (x-y))->
  (Fnu H m T<=(1+b^-1)%:E*Fnu K m T)%E.
Proof.
move=> hT hTG _ hb hDist.
have hF0:=@nu_flat_size_nonnegative R h2 n U hU K nu m T.
have hFN:=@nu_flat_size_fin_num R h2 n U hU K nu m T hT.
have [hNE|hE]:=pselect (smooth_compact_carrier G!=set0); last first.
  have eT0:T=0.
    apply: (@current_empty_support_iff_zero R h2 n m U hU T).1=> x hx.
    by apply: hE; exists x; exact: hTG x hx.
  rewrite {1}eT0 (@nu_flat_size_zero R h2 n U hU H nu m).
  apply: mule_ge0=> //; rewrite lee_fin; apply: addr_ge0=> //.
  by rewrite invr_ge0 ltW.
have hGc:@closed XT (smooth_compact_carrier G):=
  compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact G).
have [w [hw hw1 hw0 hTube]]:=flat_chain_approximation_distance hGc hNE.
have hT0:forall x,spt m T x->w x=0 by move=> x hx; exact: hw0 x (hTG x hx).
have hIntH:forall x r,U x->r<b->w x<=r->IntIn H x.
  move=> x r hx hr hwx.
  exact: nu_flat_localisation_interior hw1 hTube hDist hx hr hwx.
pose F:=fine (Fnu K m T).
have hF0':0<=F by rewrite /F fine_ge0.
have eF:Fnu K m T=F%:E by rewrite /F fineK.
have hBound b':0<b'->b'<b->(Fnu H m T<=(F+F/b')%:E)%E.
  move=> hb' hb'b; apply/lee_addgt0Pr=> e he.
  pose c:=1+b'^-1.
  have hc:0<c by rewrite /c addr_gt0 // invr_gt0.
  pose eps:=e/2/c.
  have heps:0<eps by rewrite /eps !divr_gt0.
  have heta:0<e/2 by rewrite divr_gt0.
  have [A [S [Q [hA [hS [hQ [eT hcost]]]]]]]:=
    @federer_4_2_26_integral_choice R h2 n U hU K nu m T hT eps heps.
  apply: le_trans (nu_flat_localisation_step hw hw1 hT0 hIntH hA hS hQ eT
    hb' hb'b heta) _.
  have hAf:M m A\is a fin_num.
    rewrite ge0_fin_numE ?current_mass_nonnegative //.
    exact: rectifiable_current_finite_mass hA.
  have hSf:M m.+1 S\is a fin_num.
    rewrite ge0_fin_numE ?current_mass_nonnegative //.
    exact: rectifiable_current_finite_mass hS.
  have eA:M m A=(fine (M m A))%:E by rewrite fineK.
  have eS:M m.+1 S=(fine (M m.+1 S))%:E by rewrite fineK.
  rewrite {1}eA {1}eS -!EFinD lee_fin.
  move: hcost; rewrite eA eS eF -!EFinD lte_fin=> hcost.
  have ha0:0<=fine (M m A) by rewrite fine_ge0 // current_mass_nonnegative.
  have h1:fine (M m.+1 S)/b'<=(F+eps)/b'.
    by rewrite ler_pM2r ?invr_gt0 //; lra.
  have h2':(F+eps)/b'=F/b'+eps/b' by rewrite mulrDl.
  have h3:eps*c=e/2 by rewrite /eps divfK // gt_eqF.
  have h4:eps*c=eps+eps/b' by rewrite /c mulrDr mulr1.
  by lra.
have hHfin:Fnu H m T\is a fin_num.
  have hb2:0<b/2 by rewrite divr_gt0.
  have hb2b:b/2<b by lra.
  rewrite ge0_fin_numE ?(@nu_flat_size_nonnegative R h2 n U hU H nu m T) //.
  exact: le_lt_trans (hBound _ hb2 hb2b) (ltry _).
rewrite -(fineK hHfin) eF -EFinM lee_fin mulrDl mul1r [b^-1*F]mulrC.
apply: nu_flat_localisation_limit=> // b' hb' hb'b.
by rewrite -lee_fin (fineK hHfin); exact: hBound.
Qed.

End NuFlatLocalisation.
