(** Federer (1969), 4.2.26, pp. 426-427: approximation of M^nu(T).
    "we note that if delta > 0 and H = {x: dist(x, spt T) <= 2 delta} c
    U, then
      delta^-1 int*_delta^(2 delta) F^nu_H[T - R restricted {x:
        dist(x, spt T) <= r}] dL^1 r <= (1 + delta^-1) epsilon;
    moreover I_(m,H)(U) is M dense in R_(m,H)(U).  It follows that for
    every compact subset K of U with spt T c Int K there exists a
    sequence of currents R_i in I_(m,K)(U) with
      sum_i F^nu_K(R_(i+1) - R_i) < oo, lim F^nu_K(R_i - T) = 0,
      lim M(R_i) = M^nu(T)" (p. 426), and "F^nu_K(T) <= M^nu(T) if
    spt T c Int K" (p. 427).  The slicing observation is proved from the
    slicing inequality of p. 424 (federer_4_2_26_slice_upper_integral),
    applied to integral currents T', R' near T and R: T' in I_(m,H)(U)
    with spt T' near spt T (4.2.22 in U, FlatChainsModNuInterior.v) and
    R' in I_(m,K)(U) with M(R - R') small (the M density, library
    integral_current_mass_dense_in_rectifiable).  The function
    dist(., spt T) is any u with {u <= r} = {x: dist(x, spt T) <= r}
    and Lip(u) <= 1. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  ereal lra ring finmap.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  LipschitzConstant MetricLocalLipschitzContinuity GeometricUniformTail
  SmoothCompactSet VectorSetSum EuclideanClosedSupportTube
  EuclideanClosedSupportTubeNorm CompactFiniteCover CompleteMetricUP
  AdditiveSubgroupRepresentationUP
  CurrentDomain CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentSupportLinearUnion CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentMeasurableRestriction
  CurrentMeasurableRestrictionSupport CurrentSlicesUP
  CurrentCompactTubeIndex CurrentCompactClosedTubeInside
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone IntegralCurrentGroupSpaces
  AdmissibleDeformationUP FlatChainApproximationTheorem
  FlatChainsModNuFactor FlatChainsModNuSize FlatChainsModNuGroup
  FlatChainsModNuSlice FlatChainsModNuCongruence FlatChainsModNuLocalisation
  FlatChainsModNuInterior.
From Federer Require Import CurrentSliceFlatLength CurrentMassFiniteAlgebra
  CurrentVariationSubadditive CurrentSupportExtensionality
  RectifiableCurrentAlgebra RectifiableCurrentFiniteSums
  RectifiableCurrentWitnesses RectifiableImageIntegral IntegralFlatSizeUP
  IntegralFlatSizeSealed IntegralCurrentFlatDensity LebesgueScalarMeasure
  LebesgueIntervalCharacteristics MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic FlatChainsModNuMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_mass_geometric_small]: supporting lemma for "lim
    F^nu_K(R_i - T) = 0, lim M(R_i) = M^nu(T)", Federer 4.2.26, p. 426:
    the errors 2^-i of the approximating sequence tend to 0. *)
Lemma nu_mass_geometric_small (R:realType) (e:R):0<e->
  exists N:nat,forall i,(N<=i)%N->(2^-1:R)^+i<e.
Proof.
move=> he; exists (Num.truncn (e^-1)).+1=> i hi.
have h2:(0:R)<2 by lra.
have hp:(0:R)<2^+i by rewrite exprn_gt0.
have hq:(0:R)<(2^+i)^-1 by rewrite invr_gt0.
have hpq:((2:R)^+i)^-1*2^+i = 1 by rewrite mulVf // gt_eqF.
have hae:e^-1*e = 1 by rewrite mulVf // gt_eqF.
have hai:e^-1<(Num.truncn (e^-1)).+1%:R:=Num.Theory.truncnS_gt _.
have hiN:((Num.truncn (e^-1)).+1%:R:R)<=i%:R by rewrite ler_nat.
have hip:(i%:R:R)<=2^+i.
  rewrite -natrX ler_nat; apply: ltnW; exact: ltn_expl.
have hlt:e^-1<2^+i by apply: lt_le_trans hai (le_trans hiN hip).
rewrite exprVn.
have hpos:0<e*(2^+i)^-1*(2^+i-e^-1).
  by rewrite mulr_gt0 ?mulr_gt0 // subr_gt0.
have e1:e*(2^+i)^-1*2^+i=e by rewrite -mulrA hpq mulr1.
have e2:e*(2^+i)^-1*e^-1=(2^+i)^-1.
  by rewrite mulrC mulrA mulVf ?mul1r // gt_eqF.
rewrite mulrBr e1 e2 subr_gt0 in hpos.
exact: hpos.
Qed.

Section NuMassApprox.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation tube A r:=(@euclidean_closed_support_tube R n A r).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

(** Source for [nu_flat_size_le_rect_mass]: Federer 4.2.26, p. 423,
    F^nu_K(R) <= M(R) for R in R_(m,K)(U) (take S = 0, Q = 0 in the
    definition of F^nu_K).  Supporting lemma. *)
Lemma nu_flat_size_le_rect_mass (E:Index) m (Y:C m):
  RectIn E m Y->(Fnu E m Y<=M m Y)%E.
Proof.
move=> hY.
apply: le_trans (@nu_flat_size_lower R h2 n U hU E nu m Y Y 0 _) _.
  apply: nu_flat_decomposition_rect=> //.
    exact: rectifiable_current_zero.
  by rewrite raddf0 addr0.
by rewrite current_mass_zero adde0.
Qed.

(** Source for [nu_mass_le_rect_mass]: Federer 4.2.26, p. 426, M^nu(R)
    <= M(R) for R in R_(m,K)(U) (take R itself in the definition of
    M^nu).  Supporting lemma. *)
Lemma nu_mass_le_rect_mass (E:Index) m (Y:C m):
  RectIn E m Y->(Mnu m Y<=M m Y)%E.
Proof.
move=> hY; apply: nu_mass_le=> e he; exists E, Y; split=> //; split.
  by rewrite subrr nu_flat_size_zero lee_fin ltW.
by rewrite leeDl // lee_fin ltW.
Qed.

(** Source for [nu_mass_interior_sub]: Federer 4.2.26, p. 426, the
    interior of a subset of H lies in Int H.  Supporting lemma. *)
Lemma nu_mass_interior_sub (A B:set X) x:A `<=` B->Int A x->Int B x.
Proof.
move=> hAB [r [hr hA]]; exists r; split=> // h hh; exact: hAB _ (hA h hh).
Qed.

(** Source for [nu_mass_slice_upper]: Federer 4.2.26, p. 426, "if delta
    > 0 and H = {x: dist(x, spt T) <= 2 delta} c U, then delta^-1
    int*_delta^(2 delta) F^nu_H[T - R restricted {x: dist(x, spt T) <=
    r}] dL^1 r <= (1 + delta^-1) epsilon", in the form int* <= (delta
    + 1) epsilon.  Supporting lemma for [federer_4_2_26_mass_slicing].
    Here R0 is Federer's R, in R_(m,K)(U) with F^nu_K(T - R0) <= e,
    H is any compact set containing the closed tube of radius 2 delta
    about spt T, and u satisfies {u <= r} = {x: dist(x, spt T) <= r}
    and Lip(u) <= 1.  Proof: for eta > 0 take T' in I_(m,H)(U) with
    spt T' c {u <= delta}, F^nu_H(T' - T) < eta' and R' in I_(m,K)(U)
    with M(R - R') < eta'; then for delta < r < 2 delta
      T - R restricted {u <= r} = (T - T') + D restricted {u <= r}
        + (R' - R) restricted {u <= r},  D = T' - R',
    and the slicing inequality of p. 424 applies to D. *)
Lemma nu_mass_slice_upper (K H:Index) m (T R0:C m) (hR0:reprC m R0)
    (u:X->R) (hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u)
    (d e:R):
  GIF m T->RectIn K m R0->(Fnu K m (T-R0)<=e%:E)%E->
  (forall x y,u x<=u y+NX (x-y))->
  (forall r,tube (spt m T) r=[set x|u x<=r])->
  0<d->tube (spt m T) (2*d) `<=` smooth_compact_carrier H->
  (measure_subset_upper_integral L1 `]d,(2*d)%R[
    (partial_function_total (fun r=>Fnu H m (T-res u hLip m R0 hR0 r)))<=
   ((d+1)*e)%:E)%E.
Proof.
move=> hT hR0K hTR hu1 hTube hd hH.
have he0:0<=e.
  rewrite -lee_fin; apply: le_trans hTR.
  exact: (@nu_flat_size_nonnegative R h2 n U hU K nu m).
apply/lee_addgt0Pr=> eta heta.
pose e1:=eta/(4*d+2).
have hd42:0<4*d+2 by lra.
have he1:0<e1 by rewrite divr_gt0.
have he1e:e1*(4*d+2)=eta by rewrite /e1 divfK // gt_eqF.
have hTd:tube (spt m T) d `<=` smooth_compact_carrier H.
  move=> x hx; apply: hH.
  have hle:d<=2*d by lra.
  exact: (euclidean_closed_support_tube_mono (subset_refl _) hle hx).
have [T' [hT' [hT'spt hT'F]]]:=@nu_flat_tube_approximation R h2 n U hU H nu
  m T d e1 hT hd hTd he1.
have [R' [hR' hR'M]]:=@integral_current_mass_dense_in_rectifiable R h2 n U
  hU K m R0 hR0K e1 he1.
pose J:=Un K H.
have hHJ:smooth_compact_carrier H `<=` smooth_compact_carrier J.
  by move=> x hx; right.
have hKJ:smooth_compact_carrier K `<=` smooth_compact_carrier J.
  by move=> x hx; left.
have hT'J:IntgIn J m T'.
  exact: (@integral_current_compact_monotone R h2 n U hU H J hHJ m T' hT').
have hR'J:IntgIn J m R'.
  exact: (@integral_current_compact_monotone R h2 n U hU K J hKJ m R' hR').
pose D:=T'-R'.
have hDJ:IntgIn J m D.
  exact: integral_current_add_supported hT'J
    (integral_current_negate_supported hR'J).
have hR'r:RectIn K m R':=integral_current_is_rectifiable_supported hR'.
have hRR':RectIn K m (R0-R'):=rectifiable_current_subtract hR0K hR'r.
(* F^nu_J(D) <= e + 2 e1 *)
have hFD:(Fnu J m D<=(e+2*e1)%:E)%E.
  have ->:D=(T'-T)+((T-R0)+(R0-R')) by rewrite /D !addrA !subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu J m _ _) _.
  apply: le_trans (leeD (lexx _)
    (@nu_flat_size_add_any R h2 n U hU nu J m _ _)) _.
  have h1:(Fnu J m (T'-T)<=e1%:E)%E.
    apply: le_trans (@nu_flat_size_mono R h2 n U hU nu H J m _ hHJ) _.
    exact: ltW hT'F.
  have h3:(Fnu J m (T-R0)<=e%:E)%E.
    apply: le_trans (@nu_flat_size_union_left R h2 n U hU nu K H m _) _.
    exact: hTR.
  have h4:(Fnu J m (R0-R')<=e1%:E)%E.
    apply: le_trans (@nu_flat_size_union_left R h2 n U hU nu K H m _) _.
    apply: le_trans (nu_flat_size_le_rect_mass hRR') _.
    exact: ltW hR'M.
  apply: le_trans (leeD h1 (leeD h3 h4)) _.
  by rewrite -!EFinD lee_fin; lra.
(* the Lipschitz constant of u is at most 1 *)
pose L:=metric_lipschitz_constant hLip.
have hL1:L<=1.
  apply: metric_lipschitz_constant_minimal; split; first exact: ler01.
  move=> x y _ _.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  have ex:NX (y-x)=NX (x-y) by rewrite -opprB (real_seminorm_negate hNX.1).
  have:=hu1 x y; have:=hu1 y x; rewrite ex=> h1 h3.
  by rewrite ler_norml; apply/andP; split; lra.
have hL0:0<=L:=metric_lipschitz_constant_nonnegative hLip.
(* the slicing inequality of p. 424 for D *)
have hDr:RectIn J m D:=integral_current_is_rectifiable_supported hDJ.
have hDM:(M m D< +oo)%E:=rectifiable_current_finite_mass hDr.
have hDR:reprC m D:=current_finite_mass_representation hDM.
have hCx:forall r x,r<2*d->u x<=r->Int (smooth_compact_carrier H) x.
  move=> r x hr hux.
  have hx:tube (spt m T) r x by rewrite hTube.
  apply: (nu_mass_interior_sub hH).
  exact: (@nu_flat_tube_interior R n (spt m T) r (2*d) x hr hx).
have hC:forall r x,d<r<2*d->smooth_compact_carrier J x->u x<=r->
    Int (smooth_compact_carrier H) x.
  by move=> r x /andP [_ hr] _ hux; exact: hCx r x hr hux.
have h2d:d<2*d by lra.
have hUI:=@federer_4_2_26_slice_upper_integral R h2 n U hU J nu u hLip m D
  hDJ hDR (fun=>H) d (2*d) h2d hC.
have hDI:IFIn J m D:=rectifiable_current_is_integral_flat_supported hDr.
have hFfin:=@nu_flat_size_fin_num R h2 n U hU J nu m D hDI.
pose F:=fine (Fnu J m D).
have eF:Fnu J m D=F%:E by rewrite /F fineK.
have hF0:0<=F.
  by rewrite /F fine_ge0 // (@nu_flat_size_nonnegative R h2 n U hU J nu m).
have hFe:F<=e+2*e1 by rewrite -lee_fin -eF.
rewrite eF -EFinM in hUI.
(* the pointwise bound for d < r < 2 d *)
have hT'r:RectIn H m T':=integral_current_is_rectifiable_supported hT'.
have hT'M:(M m T'< +oo)%E:=rectifiable_current_finite_mass hT'r.
have hT'R:reprC m T':=current_finite_mass_representation hT'M.
have hR'M':(M m R'< +oo)%E:=rectifiable_current_finite_mass hR'r.
have hR'R:reprC m R':=current_finite_mass_representation hR'M'.
have hR0M:(M m R0< +oo)%E:=rectifiable_current_finite_mass hR0K.
pose R2:=R'-R0.
have hR2r:RectIn K m R2:=rectifiable_current_subtract hR'r hR0K.
have hR2M:(M m R2< +oo)%E:=rectifiable_current_finite_mass hR2r.
have hR2R:reprC m R2:=current_finite_mass_representation hR2M.
have hR2e:(M m R2<e1%:E)%E.
  by rewrite /R2 -opprB current_mass_negate.
have hPoint r:`]d,(2*d)%R[ r->
    (Fnu H m (T-res u hLip m R0 hR0 r)<=
      Fnu H m (res u hLip m D hDR r)+(2*e1)%:E)%E.
  move=> hr; have /andP [hr1 hr2]:d<r<2*d by move: hr; rewrite /= in_itv.
  (* res D r = T' - res R' r *)
  have eDR:D+R'=T' by rewrite /D subrK.
  have hDRM:(M m (D+R')< +oo)%E by rewrite eDR.
  have hDRR:reprC m (D+R'):=current_finite_mass_representation hDRM.
  have hsum1:=@nu_flat_sublevel_add R h2 n U hU u hLip m D R' hDR hR'R hDRR
    r hDM hR'M' hDRM.
  have hcon1:=@nu_flat_sublevel_congr R h2 n U hU u hLip m (D+R') T' hDRR
    hT'R r eDR.
  have hfull:res u hLip m T' hT'R r=T'.
    apply: current_measurable_restriction_support_full=> x hx.
    have:=hT'spt _ hx; rewrite hTube /current_slice_closed_sublevel /=.
    by move=> h; lra.
  have eD:res u hLip m D hDR r=T'-res u hLip m R' hR'R r.
    by apply/eqP; rewrite eq_sym subr_eq -hsum1 hcon1 hfull.
  (* res R2 r = res R' r - res R0 r *)
  have eR2:R2+R0=R' by rewrite /R2 subrK.
  have hR2RM:(M m (R2+R0)< +oo)%E by rewrite eR2.
  have hR2RR:reprC m (R2+R0):=current_finite_mass_representation hR2RM.
  have hsum2:=@nu_flat_sublevel_add R h2 n U hU u hLip m R2 R0 hR2R hR0
    hR2RR r hR2M hR0M hR2RM.
  have hcon2:=@nu_flat_sublevel_congr R h2 n U hU u hLip m (R2+R0) R'
    hR2RR hR'R r eR2.
  have eR2r:res u hLip m R2 hR2R r=
      res u hLip m R' hR'R r-res u hLip m R0 hR0 r.
    by apply/eqP; rewrite eq_sym subr_eq -hsum2 hcon2.
  have eT:T-res u hLip m R0 hR0 r=
      -(T'-T)+(res u hLip m D hDR r+res u hLip m R2 hR2R r).
    by rewrite eD eR2r opprB !addrA !subrK.
  rewrite eT.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu H m _ _) _.
  apply: le_trans (leeD (lexx _)
    (@nu_flat_size_add_any R h2 n U hU nu H m _ _)) _.
  rewrite (@nu_flat_size_opp R h2 n U hU H nu m).
  have hCr:forall x,smooth_compact_carrier K x->u x<=r->
      Int (smooth_compact_carrier H) x.
    by move=> x _ hux; exact: hCx r x hr2 hux.
  have hR2H:=@nu_flat_sublevel_rect_in R h2 n U hU K u hLip H m R2 hR2R r
    hR2r hCr.
  have h5:(Fnu H m (res u hLip m R2 hR2R r)<=e1%:E)%E.
    apply: le_trans (nu_flat_size_le_rect_mass hR2H) _.
    apply: le_trans (@current_sublevel_restriction_mass_le R h2 n m U hU u
      (hcont hLip) R2 hR2R r) _.
    exact: ltW hR2e.
  apply: le_trans (leeD (ltW hT'F) (leeD (lexx _) h5)) _.
  rewrite addeCA -EFinD.
  apply: leeD; first exact: lexx.
  by rewrite lee_fin; lra.
(* the pair bound *)
have hc0:(0<=(2*e1)%:E)%E by rewrite lee_fin; lra.
have hInterval:=lebesgue_open_interval_measurable d (2*d).
have hConstant:=@current_slice_lebesgue_upper_constant R `]d,(2*d)%R[
  (2*e1)%:E hInterval hc0.
have hLength:=lebesgue_open_interval_length (ltW h2d).
have hConstantLe:(measure_subset_upper_integral L1 `]d,(2*d)%R[
    (partial_function_total (fun _ : R=>(2*e1)%:E))<=
    (2*e1)%:E*(2*d-d)%:E)%E.
  by rewrite hConstant hLength.
have hBound:=@nu_flat_upper_pair_bound R `]d,(2*d)%R[ _ _ (fun _ : R=>(2*e1)%:E)
  _ _ hPoint (fun r=>@nu_flat_size_nonnegative R h2 n U hU H nu m _)
  (fun _ : R=>hc0) hUI hConstantLe (ltry _) (ltry _).
apply: le_trans hBound _.
rewrite -!EFinM -!EFinD lee_fin.
have hdL:0<=2*d-d+L by lra.
have k1:(2*d-d+L)*F<=(d+1)*(e+2*e1).
  apply: le_trans (ler_wpM2l hdL hFe) _.
  by apply: ler_wpM2r; lra.
have k2:2*e1*(2*d-d) = 2*e1*d by congr (_*_); lra.
rewrite k2.
have k3:(d+1)*(e+2*e1)+2*e1*d = (d+1)*e+eta by rewrite -he1e; ring.
rewrite -k3.
by rewrite lerD2r.
Qed.

(** Source for [federer_4_2_26_mass_slicing]: Federer 4.2.26, p. 426,
    "we note that if delta > 0 and H = {x: dist(x, spt T) <= 2 delta} c
    U, then delta^-1 int*_delta^(2 delta) F^nu_H[T - R restricted {x:
    dist(x, spt T) <= r}] dL^1 r <= (1 + delta^-1) epsilon", for R in
    R_(m,K)(U) with F^nu_K(T - R) <= epsilon as in the definition of
    M^nu(T).  Direct formalisation, with R0 for R, H any compact subset
    of U containing {x: dist(x, spt T) <= 2 delta}, and u any function
    with {u <= r} = {x: dist(x, spt T) <= r} and Lip(u) <= 1 (for spt T
    nonempty, u = dist(., spt T) by flat_chain_approximation_distance);
    [hR0] is a witness that R0 is representable by integration, needed
    for the restriction. *)
Theorem federer_4_2_26_mass_slicing (K H:Index) m (T R0:C m)
    (hR0:reprC m R0) (u:X->R)
    (hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u) (d e:R):
  GIF m T->RectIn K m R0->(Fnu K m (T-R0)<=e%:E)%E->
  (forall x y,u x<=u y+NX (x-y))->
  (forall r,tube (spt m T) r=[set x|u x<=r])->
  0<d->tube (spt m T) (2*d) `<=` smooth_compact_carrier H->
  ((d^-1)%:E*measure_subset_upper_integral L1 `]d,(2*d)%R[
    (partial_function_total (fun r=>Fnu H m (T-res u hLip m R0 hR0 r)))<=
   ((1+d^-1)*e)%:E)%E.
Proof.
move=> hT hR0K hTR hu1 hTube hd hH.
have h:=nu_mass_slice_upper hR0 hLip hT hR0K hTR hu1 hTube hd hH.
apply: le_trans (lee_wpmul2l _ h) _.
  by rewrite lee_fin invr_ge0 ltW.
rewrite -EFinM lee_fin mulrA mulrDr mulVf ?gt_eqF // mulr1.
by rewrite (addrC 1).
Qed.

(** Source for [nu_mass_approx_step]: Federer 4.2.26, p. 426, "It
    follows that for every compact subset K of U with spt T c Int K
    there exists a sequence of currents R_i in I_(m,K)(U) with ... lim
    F^nu_K(R_i - T) = 0, lim M(R_i) = M^nu(T)": one member of the
    sequence, P in I_(m,K)(U) with F^nu_K(T - P) <= eta and M(P) <=
    M^nu(T) + eta.  Supporting lemma.  Proof: choose delta with
    {x: dist(x, spt T) <= 2 delta} c Int K and H this set; take R as in
    the definition of M^nu(T) for a small epsilon; the slicing
    observation gives r with F^nu_H(T - R restricted {u <= r}) <= 2 (1
    + delta^-1) epsilon; the M density of I_(m,H)(U) in R_(m,H)(U)
    gives P.  For M^nu(T) = oo the F_K density of I_(m,K)(U) in
    F_(m,K)(U) suffices; for spt T empty, T = 0 = P. *)
Lemma nu_mass_approx_step (K:Index) m (T:C m) (eta:R):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->0<eta->
  exists P:C m,IntgIn K m P/\(Fnu K m (T-P)<=eta%:E)%E/\
    (M m P<=Mnu m T+eta%:E)%E.
Proof.
move=> hT hTK heta.
have [hinf|hfin]:=eqVneq (Mnu m T) +oo%E.
  have hTKf:IFIn K m T:=federer_4_2_26_interior_integral_flat hT hTK.
  have [P [hP [hD hS]]]:=@integral_current_dense_integral_flat_size R h2 n m
    U hU K T hTKf eta heta.
  exists P; split=> //; split; last by rewrite hinf addye ?leey.
  apply: le_trans (@nu_flat_size_le_integral_flat R h2 n U hU K nu m (T-P)
    hD) _.
  by rewrite lee_fin ltW.
have hN:Mnu m T\is a fin_num.
  by rewrite ge0_fin_numE ?nu_mass_ge0 // ltey.
have [hNE|hE0]:=pselect (spt m T !=set0); last first.
  have eT0:T=0.
    apply: (@current_empty_support_iff_zero R h2 n m U hU T).1=> x hx.
    by apply: hE0; exists x.
  exists 0; split; first exact: integral_current_zero_supported.
  have h0:=nu_mass_ge0 nu T.
  split; first by rewrite eT0 subrr nu_flat_size_zero lee_fin ltW.
  rewrite current_mass_zero -(fineK hN) -EFinD lee_fin.
  by rewrite -(fineK hN) lee_fin in h0; lra.
have [K0 hK0]:=hT.
have hcpt:=nu_flat_support_compact hK0.
pose IJ:=[set x|Int (smooth_compact_carrier K) x].
have hIJ:forall x,IJ x->Int IJ x.
  by move=> x; exact: nu_flat_interior_open.
pose KI:=@Build_smooth_compact_set R X NX hNX IJ (spt m T) hTK hcpt.
have [b [hb hTubeb]]:=@current_compact_closed_tube_inside_exists R n IJ hIJ
  KI.
pose d:=b/2.
have hd:0<d by rewrite /d; lra.
have hTubeK:tube (spt m T) (2*d) `<=` smooth_compact_carrier K.
  move=> x hx; apply: (norm_domain_interior_member hNX); apply: hTubeb.
  by have ->:b = 2*d by rewrite /d; lra.
have hHU:tube (spt m T) (2*d) `<=` U.
  by move=> x hx; exact: smooth_compact_in_domain K x (hTubeK x hx).
pose H:=@Build_smooth_compact_set R X NX hNX U (tube (spt m T) (2*d)) hHU
  (@euclidean_closed_support_tube_norm_compact R n (spt m T) (2*d) hcpt).
have hTc:@closed XT (spt m T).
  exact: compact_closed (@metric_hausdorff R XT) hcpt.
have [u [[_ hLip] hu1 _ hTubeu]]:=flat_chain_approximation_distance hTc hNE.
(* epsilon *)
pose k0:=2*(d+1)/d.
have hk0:0<k0 by rewrite /k0 divr_gt0 //; lra.
have hk0d:k0*d = 2*(d+1) by rewrite /k0 divfK // gt_eqF.
pose e:=eta/(k0+2).
have he:0<e by rewrite /e divr_gt0 //; lra.
have hee:e*(k0+2)=eta by rewrite /e divfK // gt_eqF //; lra.
have [K1 [R0 [hR0 [hF0 hM0]]]]:=(federer_4_2_26_mass_least nu hT).1 e he.
have hR0M:=rectifiable_current_finite_mass hR0.
have hR0R:reprC m R0:=current_finite_mass_representation hR0M.
have hUp:=nu_mass_slice_upper hR0R hLip hT hR0 hF0 hu1 hTubeu hd
  (fun x hx=>hx : smooth_compact_carrier H x).
have h2d:d<2*d by lra.
have hk:0<=k0*e by rewrite mulr_ge0 // ltW.
have hgk:(d+1)*e<k0*e*(2*d-d).
  have ->:2*d-d=d by lra.
  rewrite mulrAC hk0d; nra.
have [r [/andP [hr1 hr2] hFr]]:=@nu_flat_upper_point R d (2*d) ((d+1)*e)
  (k0*e) (fun r=>Fnu H m (T-res u hLip m R0 hR0R r)) h2d hk
  (fun r=>@nu_flat_size_nonnegative R h2 n U hU H nu m _) hUp hgk.
pose Q:=res u hLip m R0 hR0R r.
have hCr:forall x,smooth_compact_carrier K1 x->u x<=r->
    Int (smooth_compact_carrier H) x.
  move=> x _ hux.
  have hx:tube (spt m T) r x by rewrite hTubeu.
  exact: (@nu_flat_tube_interior R n (spt m T) r (2*d) x hr2 hx).
have hQ:RectIn H m Q:=@nu_flat_sublevel_rect_in R h2 n U hU K1 u hLip H m R0
  hR0R r hR0 hCr.
have hQM:(M m Q<=M m R0)%E:=@current_sublevel_restriction_mass_le R h2 n m U
  hU u (hcont hLip) R0 hR0R r.
have [P [hP hPM]]:=@integral_current_mass_dense_in_rectifiable R h2 n U hU H
  m Q hQ e he.
have hPK:IntgIn K m P.
  exact: (@integral_current_compact_monotone R h2 n U hU H K hTubeK m P hP).
exists P; split=> //.
have hPr:RectIn H m P:=integral_current_is_rectifiable_supported hP.
have hQP:RectIn H m (Q-P):=rectifiable_current_subtract hQ hPr.
split.
  apply: le_trans (@nu_flat_size_mono R h2 n U hU nu H K m _ hTubeK) _.
  have ->:T-P=(T-Q)+(Q-P) by rewrite addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu H m _ _) _.
  apply: le_trans (leeD hFr (nu_flat_size_le_rect_mass hQP)) _.
  apply: le_trans (leeD (lexx _) (ltW hPM)) _.
  rewrite -EFinD lee_fin.
  have:k0*e+e<=e*(k0+2) by nra.
  by rewrite hee.
have ->:P=Q+(P-Q) by rewrite addrC subrK.
apply: le_trans (current_mass_subadditive _ _) _.
rewrite -opprB current_mass_negate.
apply: le_trans (leeD (le_trans hQM hM0) (ltW hPM)) _.
rewrite -(fineK hN) -!EFinD lee_fin.
have:e+e<=e*(k0+2) by nra.
by rewrite hee; lra.
Qed.

(** Source for [federer_4_2_26_mass_flat_le]: Federer 4.2.26, p. 427,
    "F^nu_K(T) <= M^nu(T) if spt T c Int K", for T in F_m(U).  Direct
    formalisation: F^nu_K(T) <= F^nu_K(T - P) + M(P) for the members P
    of the approximating sequence ([nu_mass_approx_step]). *)
Theorem federer_4_2_26_mass_flat_le (K:Index) m (T:C m):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  (Fnu K m T<=Mnu m T)%E.
Proof.
move=> hT hTK; apply/lee_addgt0Pr=> eta heta.
have he2:0<eta/2 by rewrite divr_gt0.
have [P [hP [hF hM]]]:=nu_mass_approx_step hT hTK he2.
have ->:T=(T-P)+P by rewrite subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
have hPr:RectIn K m P:=integral_current_is_rectifiable_supported hP.
apply: le_trans (leeD hF (le_trans (nu_flat_size_le_rect_mass hPr) hM)) _.
rewrite subrK addeCA -EFinD.
by apply: leeD; [exact: lexx|rewrite lee_fin; lra].
Qed.

(** Source for [federer_4_2_26_mass_approximating_sequence]: Federer
    4.2.26, p. 426, "for every compact subset K of U with spt T c Int K
    there exists a sequence of currents R_i in I_(m,K)(U) with
    sum_(i=0)^oo F^nu_K(R_(i+1) - R_i) < oo, lim_(i -> oo) F^nu_K(R_i -
    T) = 0, lim_(i -> oo) M(R_i) = M^nu(T)", for T in F_m(U).  Direct
    formalisation; the partial sums of the series are bounded by 3, and
    the limits are stated by epsilon and N (for the limit in R-bar: the
    upper bound M^nu(T) + epsilon eventually, and every t < M^nu(T)
    eventually below M(R_i)).  The lower bound comes from the lower
    semicontinuity of M^nu and M^nu(R_i) <= M(R_i). *)
Theorem federer_4_2_26_mass_approximating_sequence (K:Index) m (T:C m):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  exists Rs:nat->C m,(forall i,IntgIn K m (Rs i))/\
    (forall N,(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=3%:E)%E)/\
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (Fnu K m (Rs i-T)<=e%:E)%E)/\
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (M m (Rs i)<=Mnu m T+e%:E)%E)/\
    (forall t,(t<Mnu m T)%E->exists N:nat,forall i,(N<=i)%N->
      (t<M m (Rs i))%E).
Proof.
move=> hT hTK.
pose q:=fun i:nat=>(2^-1:R)^+i.
have hq0 i:0<q i by rewrite /q exprn_gt0 // invr_gt0; lra.
have hqS i:q i.+1=q i/2 by rewrite /q exprS mulrC.
have hstep:forall i:nat,exists P:C m,IntgIn K m P/\
    (Fnu K m (T-P)<=(q i)%:E)%E/\(M m P<=Mnu m T+(q i)%:E)%E.
  by move=> i; exact: nu_mass_approx_step hT hTK (hq0 i).
have [Rs hRs]:=choice hstep.
have hRI i:=(hRs i).1.
have hRF i:=(hRs i).2.1.
have hRM i:=(hRs i).2.2.
have hopp (A B:C m):Fnu K m (A-B)=Fnu K m (B-A).
  by rewrite -opprB (@nu_flat_size_opp R h2 n U hU K nu m).
have hTKf:IFIn K m T:=federer_4_2_26_interior_integral_flat hT hTK.
exists Rs; split=> //; split.
  have hsum N:(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=(3-3*q N)%:E)%E.
    elim: N=> [|N ih].
      by rewrite big_ord0 /q expr0 lee_fin; lra.
    rewrite big_ord_recr /=.
    have ->:Rs N.+1-Rs N=(Rs N.+1-T)+(T-Rs N) by rewrite addrA subrK.
    apply: le_trans (leeD ih (@nu_flat_size_add_any R h2 n U hU nu K m _ _))
      _.
    rewrite hopp.
    apply: le_trans (leeD (lexx _) (leeD (hRF N.+1) (hRF N))) _.
    rewrite -!EFinD lee_fin hqS; lra.
  move=> N; apply: le_trans (hsum N) _.
  by rewrite lee_fin; have:=hq0 N; lra.
split.
  move=> e he; have [N hN]:=nu_mass_geometric_small he.
  exists N=> i hi; rewrite hopp.
  by apply: le_trans (hRF i) _; rewrite lee_fin ltW // hN.
split.
  move=> e he; have [N hN]:=nu_mass_geometric_small he.
  exists N=> i hi; apply: le_trans (hRM i) _.
  by apply: leeD; [exact: lexx|rewrite lee_fin ltW // hN].
move=> t ht.
have [eta [heta hlsc]]:=federer_4_2_26_mass_lower_semicontinuous hTKf ht.
have [N hN]:=nu_mass_geometric_small heta.
exists N=> i hi.
have hRr:RectIn K m (Rs i):=integral_current_is_rectifiable_supported (hRI i).
apply: lt_le_trans (nu_mass_le_rect_mass hRr).
apply: hlsc; first exact: rectifiable_current_is_integral_flat_supported hRr.
rewrite hopp; apply: le_lt_trans (hRF i) _.
by rewrite lte_fin hN.
Qed.

End NuMassApprox.
