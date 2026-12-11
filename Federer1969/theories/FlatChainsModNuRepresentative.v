(** Federer (1969), 4.2.26, p. 425: the neighbourhood representative of
    spt^nu(T).  "Whenever T in F_m(U) we define spt^nu(T) = cap {spt R:
    R in F_m(U), R = T mod nu} and assert that, for every neighborhood
    V of spt^nu(T) in U, T is congruent modulo nu to some integral flat
    chain with support in V.  To make this obvious we will show that if
    T = R mod nu and V is any neighborhood of spt T cap spt R in U, then
    T = S mod nu for some S with spt S c V."  The file proves the
    second statement by Federer's delta^3/delta^2 argument
    ([federer_4_2_26_intersection_representative]) and derives the
    first by compactness of spt T and a finite iteration
    ([federer_4_2_26_neighbourhood_representative]). *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatRepresentative.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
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
Local Notation Fnu E nu p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Cong nu p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

(** Source for [nu_congruent_sym]: Federer 4.2.26, p. 424, congruence
    modulo nu is the relation of a subgroup, hence symmetric.
    Supporting lemma. *)
Lemma nu_congruent_sym nu m (T S:C m):Cong nu m T S->Cong nu m S T.
Proof.
case=> E hE; exists E.
by rewrite -opprB (@nu_flat_size_opp R h2 n U hU E nu m (T-S)).
Qed.

(** Source for [nu_congruent_trans]: Federer 4.2.26, p. 424, congruence
    modulo nu is the relation of a subgroup, hence transitive; the
    compact set is the union K_1 u K_2.  Supporting lemma. *)
Lemma nu_congruent_trans nu m (T S Y:C m):
  Cong nu m T S->Cong nu m S Y->Cong nu m T Y.
Proof.
case=> E1 h1 [E2 h2']; pose E:=smooth_compact_union E1 E2.
have hE1:smooth_compact_carrier E1 `<=` smooth_compact_carrier E.
  by move=> x hx; left.
have hE2:smooth_compact_carrier E2 `<=` smooth_compact_carrier E.
  by move=> x hx; right.
have hIF (E':Index) (Z:C m):Fnu E' nu m Z=0->
    smooth_compact_carrier E' `<=` smooth_compact_carrier E->IFIn E m Z.
  move=> hZ hE'; apply: (@integral_flat_current_compact_monotone R h2 n U hU
    E' E hE' m Z).
  by apply: (@nu_flat_size_finite_integral_flat R h2 n U hU nu E' m Z);
    rewrite hZ ltry.
exists E; apply/eqP.
rewrite eq_le (@nu_flat_size_nonnegative R h2 n U hU E nu m) andbT.
have e:T-Y=(T-S)+(S-Y) by rewrite addrA subrK.
rewrite e; apply: le_trans (@federer_4_2_26_flat_size_subadditive R h2 n U hU
  E nu m _ _ (hIF _ _ h1 hE1) (hIF _ _ h2' hE2)) _.
rewrite -(adde0 0%E); apply: leeD.
  by rewrite -h1; exact: (@nu_flat_size_mono R h2 n U hU nu E1 E m _ hE1).
by rewrite -h2'; exact: (@nu_flat_size_mono R h2 n U hU nu E2 E m _ hE2).
Qed.

(** Source for [nu_flat_representative_step]: Federer 4.2.26, p. 425,
    "Whenever xi > delta > 0 we apply 4.2.22 to obtain R_delta, T_delta
    in I_(m,K)(U) with spt R_delta c A_delta, spt T_delta c B_delta,
    delta^3 > F_K(R_delta - R) + F_K(T_delta - T) >= F^nu_K(R_delta -
    T_delta) >= 2^-1 int*_delta^(2 delta) F^nu_K[(R_delta - T_delta)
    restricted A_r] dL^1 r, where the last inequality results from the
    preceding paragraph with u(x) = dist(x, spt R) for x in U; then we
    choose r so that delta < r < 2 delta, F^nu_K(R_delta - S_delta) <
    2 delta^2 with S_delta = T_delta restricted A_r, hence
    F^nu_K(T - S_delta) < 3 delta^2 and spt S_delta c G = A_(2 xi) cap
    B_(2 xi)."  Supporting lemma: one step of the construction, with
    Rc for Federer's R, u with tube(spt Rc, r) = {u <= r} and Lip(u) <=
    1 (A_r = {u <= r}), and G any compact set containing A_(2 xi) cap
    B_(2 xi).  The value F^nu_K(R_delta - S_delta) <= 2 delta^2 comes
    from the average over ]delta, 2 delta[; the F_K errors are bounded
    through F^nu_K <= F_K. *)
Lemma nu_flat_representative_step (K G:Index) nu m (T Rc:C m) (u:X->R)
    (hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u) (xi d:R):
  IFIn K m T->IFIn K m Rc->Fnu K nu m (T-Rc)=0->
  (forall x y,u x<=u y+NX (x-y))->
  (forall r,tube (spt m Rc) r=[set x|u x<=r])->xi<=1->
  tube (spt m Rc) (2*xi) `<=` [set x|Int (smooth_compact_carrier K) x]->
  tube (spt m T) (2*xi) `<=` [set x|Int (smooth_compact_carrier K) x]->
  (forall x,tube (spt m Rc) (2*xi) x->tube (spt m T) (2*xi) x->
    smooth_compact_carrier G x)->
  0<d->d<xi->
  exists S:C m,IFIn K m S/\spt m S `<=` smooth_compact_carrier G/\
    (Fnu K nu m (T-S)<(3*d^+2)%:E)%E.
Proof.
move=> hTK hRK hTR hu1 hTube hxi1 hAK hBK hG hd hdxi.
have hd1:d<1 by exact: lt_le_trans hdxi hxi1.
have hsub (Y:C m):
    tube (spt m Y) (2*xi) `<=` [set x|Int (smooth_compact_carrier K) x]->
    tube (spt m Y) d `<=` smooth_compact_carrier K.
  move=> hY x hx; apply: (norm_domain_interior_member hNX); apply: hY.
  have hle:d<=2*xi by lra.
  exact: (euclidean_closed_support_tube_mono (subset_refl _) hle hx).
have he:0<d^+3/2 by rewrite divr_gt0 // exprn_gt0.
have [Rd [hRd [hRdspt hRdF]]]:=@nu_flat_tube_approximation R h2 n U hU K nu
  m Rc d (d^+3/2) (ex_intro _ K hRK) hd (hsub Rc hAK) he.
have [Td [hTd [hTdspt hTdF]]]:=@nu_flat_tube_approximation R h2 n U hU K nu
  m T d (d^+3/2) (ex_intro _ K hTK) hd (hsub T hBK) he.
have hRdr:RectIn K m Rd:=integral_current_is_rectifiable_supported hRd.
have hTdr:RectIn K m Td:=integral_current_is_rectifiable_supported hTd.
have hRdI:IFIn K m Rd:=rectifiable_current_is_integral_flat_supported hRdr.
have hTdI:IFIn K m Td:=rectifiable_current_is_integral_flat_supported hTdr.
have hsubI (A B:C m):IFIn K m A->IFIn K m B->IFIn K m (A-B).
  by move=> hA hB; exact: integral_flat_current_subtract_supported hA hB.
have hFopp (A:C m):Fnu K nu m (-A)=Fnu K nu m A.
  exact: (@nu_flat_size_opp R h2 n U hU K nu m A).
have hadd (A B:C m):IFIn K m A->IFIn K m B->
    (Fnu K nu m (A+B)<=Fnu K nu m A+Fnu K nu m B)%E.
  move=> hA hB.
  exact: (@federer_4_2_26_flat_size_subadditive R h2 n U hU K nu m A B hA hB).
pose D:=Rd-Td.
have hD:IntgIn K m D.
  exact: integral_current_add_supported hRd
    (integral_current_negate_supported hTd).
have hDr:RectIn K m D:=integral_current_is_rectifiable_supported hD.
have hDI:IFIn K m D:=rectifiable_current_is_integral_flat_supported hDr.
(* F^nu_K(R_delta - T_delta) < delta^3 *)
have hFD:(Fnu K nu m D<(d^+3)%:E)%E.
  have eD:D=(Rd-Rc)+((Rc-T)+(T-Td)) by rewrite /D !addrA !subrK.
  rewrite eD; apply: le_lt_trans (hadd _ _ (hsubI _ _ hRdI hRK)
    (integral_flat_current_add_supported (hsubI _ _ hRK hTK)
      (hsubI _ _ hTK hTdI))) _.
  apply: le_lt_trans (leeD (lexx _) (hadd _ _ (hsubI _ _ hRK hTK)
    (hsubI _ _ hTK hTdI))) _.
  rewrite -[Rc-T]opprB hFopp hTR add0e -[T-Td]opprB hFopp.
  rewrite (splitr (d^+3)) EFinD.
  exact: lteD hRdF hTdF.
(* the Lipschitz constant of u is at most 1 *)
pose L:=metric_lipschitz_constant hLip.
have hL1:L<=1.
  apply: metric_lipschitz_constant_minimal; split; first exact: ler01.
  move=> x y _ _.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  have e:NX (y-x)=NX (x-y) by rewrite -opprB (real_seminorm_negate hNX.1).
  have:=hu1 x y; have:=hu1 y x; rewrite e=> h1 h3.
  by rewrite ler_norml; apply/andP; split; lra.
have hL0:0<=L:=metric_lipschitz_constant_nonnegative hLip.
(* the slices: int* <= (delta + Lip u) F^nu_K(D) *)
have hDM:(M m D< +oo)%E:=rectifiable_current_finite_mass hDr.
have hDR:reprC m D:=current_finite_mass_representation hDM.
have hC:forall r x,d<r<2*d->smooth_compact_carrier K x->u x<=r->
    Int (smooth_compact_carrier K) x.
  move=> r x /andP [_ hr] _ hux; apply: hAK.
  have hx:tube (spt m Rc) r x by rewrite hTube.
  have hle:r<=2*xi by lra.
  exact: (euclidean_closed_support_tube_mono (subset_refl _) hle hx).
have h2d:d<2*d by lra.
have hUI:=@federer_4_2_26_slice_upper_integral R h2 n U hU K nu u hLip m D
  hD hDR (fun=>K) d (2*d) h2d hC.
have hFfin:=@nu_flat_size_fin_num R h2 n U hU K nu m D hDI.
pose F:=fine (Fnu K nu m D).
have eF:Fnu K nu m D=F%:E by rewrite /F fineK.
have hF0:0<=F.
  by rewrite /F fine_ge0 // (@nu_flat_size_nonnegative R h2 n U hU K nu m).
have hF3:F<d^+3 by rewrite -lte_fin -eF.
rewrite eF -EFinM in hUI.
have hk:0<=2*d^+2 by rewrite mulr_ge0 // exprn_ge0 // ltW.
have hgk:(2*d-d+L)*F<2*d^+2*(2*d-d).
  have h1:(2*d-d+L)*F<=2*F.
    by apply: ler_wpM2r=> //; lra.
  by nra.
have [r [hr hFr]]:=@nu_flat_upper_point R d (2*d) ((2*d-d+L)*F) (2*d^+2)
  (fun r=>Fnu K nu m (res u hLip m D hDR r)) h2d hk
  (fun r=>@nu_flat_size_nonnegative R h2 n U hU K nu m _) hUI hgk.
have [hr1 hr2]:=andP hr.
(* S_delta = T_delta restricted A_r and R_delta - S_delta = D restricted
   A_r *)
have hTdM:(M m Td< +oo)%E:=rectifiable_current_finite_mass hTdr.
have hTdR:reprC m Td:=current_finite_mass_representation hTdM.
have hRdM:(M m Rd< +oo)%E:=rectifiable_current_finite_mass hRdr.
have hRdR:reprC m Rd:=current_finite_mass_representation hRdM.
pose S:=res u hLip m Td hTdR r.
have eDT:D+Td=Rd by rewrite /D subrK.
have hDTM:(M m (D+Td)< +oo)%E by rewrite eDT.
have hDTR:reprC m (D+Td):=current_finite_mass_representation hDTM.
have hsum:=@nu_flat_sublevel_add R h2 n U hU u hLip m D Td hDR hTdR hDTR r
  hDM hTdM hDTM.
have hcongr:=@nu_flat_sublevel_congr R h2 n U hU u hLip m (D+Td) Rd hDTR
  hRdR r eDT.
have hfull:res u hLip m Rd hRdR r=Rd.
  apply: current_measurable_restriction_support_full=> x hx.
  have:=hRdspt _ hx; rewrite hTube /current_slice_closed_sublevel /=.
  by move=> h; lra.
have eRes:res u hLip m D hDR r=Rd-S.
  by apply/eqP; rewrite eq_sym subr_eq -hsum hcongr hfull.
rewrite eRes in hFr.
(* S_delta in F_(m,K)(U) and spt S_delta c G *)
have hCr:forall x,smooth_compact_carrier K x->u x<=r->
    Int (smooth_compact_carrier K) x.
  by move=> x hx hux; exact: hC r x hr hx hux.
have hSr:RectIn K m S:=@nu_flat_sublevel_rect_in R h2 n U hU K u hLip K m Td
  hTdR r hTdr hCr.
have hSI:IFIn K m S:=rectifiable_current_is_integral_flat_supported hSr.
exists S; split=> //; split.
  move=> x hx; apply: hG.
    have h:tube (spt m Rc) r x.
      by rewrite hTube; exact: (@nu_flat_sublevel_support R h2 n U hU u hLip
        m Td hTdR r) x hx.
    have hle:r<=2*xi by lra.
    exact: (euclidean_closed_support_tube_mono (subset_refl _) hle h).
  have hx':=current_measurable_restriction_support_subset hx.
  have hle:d<=2*xi by lra.
  exact: (euclidean_closed_support_tube_mono (subset_refl _) hle
    (hTdspt x hx')).
(* F^nu_K(T - S_delta) < 3 delta^2 *)
have eTS:T-S=(T-Rc)+((Rc-Rd)+(Rd-S)) by rewrite !addrA !subrK.
rewrite eTS; apply: le_lt_trans (hadd _ _ (hsubI _ _ hTK hRK)
  (integral_flat_current_add_supported (hsubI _ _ hRK hRdI)
    (hsubI _ _ hRdI hSI))) _.
apply: le_lt_trans (leeD (lexx _) (hadd _ _ (hsubI _ _ hRK hRdI)
  (hsubI _ _ hRdI hSI))) _.
rewrite hTR add0e -opprB hFopp.
have hsum3:d^+3/2+2*d^+2<=3*d^+2 by nra.
have hfin:=@nu_flat_size_fin_num R h2 n U hU K nu m _ (hsubI _ _ hRdI hSI).
apply: lt_le_trans (lte_leD hfin hRdF hFr) _.
by rewrite -EFinD lee_fin.
Qed.

(** Source for [federer_4_2_26_intersection_representative]: Federer
    4.2.26, p. 425, "if T = R mod nu and V is any neighborhood of spt T
    cap spt R in U, then T = S mod nu for some S with spt S c V", with
    the proof of that page: K with spt R u spt T c Int K and
    F^nu_K(R - T) = 0, xi with 0 < xi <= 1, A_(2 xi) c Int K, H =
    A_(3 xi) cap B_(3 xi) c V, the steps S_delta of
    [nu_flat_representative_step], "F^nu_H(S_delta - S_epsilon) <= (1
    + xi^-1) F^nu_K(S_delta - S_epsilon) ... because dist(G, U ~ H) >=
    xi", the limit S in F_(m,H)(U) by completeness of F^nu_(m,H)(U),
    "hence F^nu_(K u H)(T - S) = 0, T = S mod nu".  Direct
    formalisation, with Rc for Federer's R, V any set whose interior
    contains spt T cap spt R, and S in F_(m,H)(U) c F_m(U).  The limit
    is taken along delta_k = xi 2^-(k+1); the Cauchy estimate uses
    F^nu_K(T - S_delta) < 3 delta^2 directly instead of the cruder 12
    delta.  The choice of K (a closed tube about the union of the
    compact sets of the hypotheses) also gives B_(2 xi) c Int K; if
    spt R is empty then S = R. *)
Theorem federer_4_2_26_intersection_representative nu m (T Rc:C m)
    (V:set X):
  GIF m T->GIF m Rc->Cong nu m T Rc->
  (forall x,spt m T x->spt m Rc x->Int V x)->
  exists S:C m,GIF m S/\Cong nu m T S/\spt m S `<=` V.
Proof.
move=> [K1 hK1] [K2 hK2] hcong hV.
have [hNE|hE0]:=pselect (spt m Rc !=set0); last first.
  exists Rc; split; first by exists K2.
  by split=> // x hx; exfalso; apply: hE0; exists x.
have [E hE]:=hcong.
pose K0:=smooth_compact_union (smooth_compact_union E K1) K2.
have hEK0:smooth_compact_carrier E `<=` smooth_compact_carrier K0.
  by move=> x hx; left; left.
have hK1K0:smooth_compact_carrier K1 `<=` smooth_compact_carrier K0.
  by move=> x hx; left; right.
have hK2K0:smooth_compact_carrier K2 `<=` smooth_compact_carrier K0.
  by move=> x hx; right.
have [d0 [hd0 hTube0]]:=@current_compact_closed_tube_inside_exists R n U
  hU K0.
pose K:=@current_compact_closed_tube_index R n U K0 d0 hTube0.
have hK0K:smooth_compact_carrier K0 `<=` smooth_compact_carrier K:=
  @current_compact_closed_tube_index_includes R n U K0 d0 hTube0 (ltW hd0).
have hTK:IFIn K m T.
  apply: (@integral_flat_current_compact_monotone R h2 n U hU K1 K _ m T
    hK1).
  by move=> x hx; exact: hK0K _ (hK1K0 _ hx).
have hRK:IFIn K m Rc.
  apply: (@integral_flat_current_compact_monotone R h2 n U hU K2 K _ m Rc
    hK2).
  by move=> x hx; exact: hK0K _ (hK2K0 _ hx).
have hTRK:Fnu K nu m (T-Rc)=0.
  apply/eqP; rewrite eq_le (@nu_flat_size_nonnegative R h2 n U hU K nu m).
  rewrite andbT -hE; apply: (@nu_flat_size_mono R h2 n U hU nu E K m).
  by move=> x hx; exact: hK0K _ (hEK0 _ hx).
have hsptT:=nu_flat_support_in hK1.
have hsptR:=nu_flat_support_in hK2.
(* xi with A_(3 xi) cap B_(3 xi) c W = Int V cap U *)
pose W:=[set x|Int V x] `&` U.
have hW:forall x,W x->Int W x.
  move=> x [hx1 hx2]; rewrite /W; apply: nu_flat_interior_meet.
    exact: nu_flat_interior_open.
  exact: hU.
have hPQW:forall x,spt m Rc x->spt m T x->W x.
  move=> x hxR hxT; split; first exact: hV.
  exact: smooth_compact_in_domain K1 x (hsptT x hxT).
have [x2 [hx2 hW2]]:=@nu_flat_tube_meet_inside R n (spt m Rc) (spt m T) W
  (nu_flat_support_compact hK2) (nu_flat_support_compact hK1) hW hPQW.
pose mm:=Num.min 1 (Num.min d0 x2).
have hm0:0<mm by rewrite /mm !lt_min ltr01 hd0 hx2.
have hm1:mm<=1 by rewrite /mm ge_min lexx.
have hm2:mm<=d0 by rewrite /mm !ge_min lexx /= orbT.
have hm3:mm<=x2 by rewrite /mm !ge_min lexx !orbT.
pose xi:=mm/3.
have hxi:0<xi by rewrite /xi divr_gt0.
have hxi1:xi<=1 by rewrite /xi; lra.
have h2d0:2*xi<d0 by rewrite /xi; lra.
have h3x2:2*xi+xi<=x2 by rewrite /xi; lra.
have h23:2*xi<2*xi+xi by lra.
(* u = dist( , spt R) *)
have hRc:@closed XT (spt m Rc).
  exact: compact_closed (@metric_hausdorff R XT) (nu_flat_support_compact hK2).
have [u [[_ hLip] hu1 _ hTubeu]]:=flat_chain_approximation_distance hRc hNE.
(* A_(2 xi) c Int K and B_(2 xi) c Int K *)
have hTubeK (Y:C m):spt m Y `<=` smooth_compact_carrier K0->
    tube (spt m Y) (2*xi) `<=` [set x|Int (smooth_compact_carrier K) x].
  move=> hY x hx.
  apply: (@nu_flat_tube_interior R n (smooth_compact_carrier K0) (2*xi) d0 x
    h2d0).
  exact: (euclidean_closed_support_tube_mono hY (lexx _) hx).
have hsptT0:spt m T `<=` smooth_compact_carrier K0.
  by move=> x hx; exact: hK1K0 _ (hsptT x hx).
have hsptR0:spt m Rc `<=` smooth_compact_carrier K0.
  by move=> x hx; exact: hK2K0 _ (hsptR x hx).
(* G = A_(2 xi) cap B_(2 xi) and H = A_(3 xi) cap B_(3 xi) *)
pose PG:=tube (spt m Rc) (2*xi) `&` tube (spt m T) (2*xi).
pose PH:=tube (spt m Rc) (2*xi+xi) `&` tube (spt m T) (2*xi+xi).
have hPHW:PH `<=` W.
  move=> x [ha hb]; apply: hW2.
    exact: (euclidean_closed_support_tube_mono (subset_refl _) h3x2 ha).
  exact: (euclidean_closed_support_tube_mono (subset_refl _) h3x2 hb).
have hPGPH:PG `<=` PH.
  move=> x [ha hb]; split.
    exact: (euclidean_closed_support_tube_mono (subset_refl _) (ltW h23) ha).
  exact: (euclidean_closed_support_tube_mono (subset_refl _) (ltW h23) hb).
have hcT (E':Index) (Y:C m) (r:R):IFIn E' m Y->
    compact [set x:XT|tube (spt m Y) r x].
  move=> hY.
  exact: (@euclidean_closed_support_tube_norm_compact R n (spt m Y) r
    (nu_flat_support_compact hY)).
have hcI (A B:set X):compact [set x:XT|A x]->compact [set x:XT|B x]->
    compact [set x:XT|(A `&` B) x].
  move=> hA hB; apply: (@compact_closedI XT A B hA).
  exact: compact_closed (@metric_hausdorff R XT) hB.
pose H:=@Build_smooth_compact_set R X NX hNX U PH
  (fun x hx=>(hPHW x hx).2) (hcI _ _ (hcT _ _ (2*xi+xi) hK2)
    (hcT _ _ (2*xi+xi) hK1)).
pose G:=@Build_smooth_compact_set R X NX hNX U PG
  (fun x hx=>(hPHW x (hPGPH x hx)).2) (hcI _ _ (hcT _ _ (2*xi) hK2)
    (hcT _ _ (2*xi) hK1)).
have hGH:forall x,smooth_compact_carrier G x->
    Int (smooth_compact_carrier H) x.
  move=> x [ha hb]; apply: nu_flat_interior_meet.
    exact: (@nu_flat_tube_interior R n _ (2*xi) (2*xi+xi) x h23 ha).
  exact: (@nu_flat_tube_interior R n _ (2*xi) (2*xi+xi) x h23 hb).
have hDist:forall x y,U x->~smooth_compact_carrier H x->
    smooth_compact_carrier G y->xi<=NX (x-y).
  move=> x y _ hx [hya hyb]; rewrite leNgt; apply/negP=> hlt; apply: hx.
  have hb (A:set X):tube A (2*xi) y->tube A (2*xi+xi) x.
    move=> hA.
    have hm:tube (tube A (2*xi)) xi x.
      apply/vector_set_sum_membership; exists y, (x-y); split=> //.
      by split; [rewrite /= ltW|rewrite addrC subrK].
    exact: (euclidean_closed_support_tube_nested hm).
  by split; apply: hb.
have hHV:smooth_compact_carrier H `<=` V.
  move=> x hx; have [hx1 _]:=hPHW x hx.
  exact: (norm_domain_interior_member hNX hx1).
have hLoc (Y:C m):IFIn K m Y->spt m Y `<=` smooth_compact_carrier G->
    (Fnu H nu m Y<=(1+xi^-1)%:E*Fnu K nu m Y)%E.
  move=> hY hYG.
  exact: (@federer_4_2_26_localisation_bound R h2 n U hU nu G H K m Y xi hY
    hYG hGH hxi hDist).
(* delta_k = xi 2^-(k+1) and the steps S_k *)
pose q:=(1/2:R).
have hq0:0<q by rewrite /q; lra.
have hq1:q<1 by rewrite /q; lra.
have hq:0<q<1 by rewrite hq0 hq1.
pose dk k:=xi*q^+k.+1.
have hqk k:0<q^+k/\q^+k<=1.
  split; first exact: exprn_gt0.
  by apply: exprn_ile1; exact: ltW.
have hdk k:0<dk k/\dk k<xi.
  have [g0 g1]:=hqk k.
  rewrite /dk exprS; split; first by rewrite mulr_gt0 // mulr_gt0.
  have hq':q*q^+k<1 by apply: le_lt_trans (ler_piMr (ltW hq0) g1) hq1.
  by rewrite -[X in _<X]mulr1 ltr_pM2l.
have hck k:3*(dk k)^+2<=3*q^+k.
  have [h0 h1]:=hdk k; have [g0 g1]:=hqk k.
  have e1:dk k<=q^+k.
    rewrite /dk exprS mulrA -[X in _<=X]mul1r.
    by apply: ler_wpM2r; [exact: ltW|nra].
  have e2:(dk k)^+2<=dk k.
    by rewrite expr2; apply: ler_piMr; [exact: ltW|lra].
  lra.
have hstep k:exists S:C m,IFIn K m S/\
    spt m S `<=` smooth_compact_carrier G/\
    (Fnu K nu m (T-S)<(3*(dk k)^+2)%:E)%E.
  have [h0 h1]:=hdk k.
  exact: (@nu_flat_representative_step K G nu m T Rc u hLip xi (dk k) hTK
    hRK hTRK hu1 hTubeu hxi1 (hTubeK Rc hsptR0) (hTubeK T hsptT0)
    (fun x a b=>conj a b) h0 h1).
have [Sk hSk]:=choice hstep.
have hSkH k:IFIn H m (Sk k).
  have [hI [hspt _]]:=hSk k.
  apply: (@nu_flat_size_finite_integral_flat R h2 n U hU nu H m).
  apply: le_lt_trans (hLoc _ hI hspt) _.
  have hfin:=@nu_flat_size_fin_num R h2 n U hU K nu m _ hI.
  by rewrite -(fineK hfin) -EFinM ltry.
(* the cosets of S_k in F^nu_(m,H)(U) form a Cauchy sequence *)
have hGrp:=@integral_flat_current_group_laws R h2 n m U hU H.
pose inc:=@integral_flat_current_inclusion R h2 n m U hU H.
have hz k:exists w,inc w=Sk k.
  exact: (additive_subgroup_representation_full hGrp (hSkH k)).
have [z ez]:=choice hz.
pose v k:=@nu_flat_coset R h2 n U hU H nu m (z k).
have hsptD (A B:C m):spt m A `<=` smooth_compact_carrier G->
    spt m B `<=` smooth_compact_carrier G->
    spt m (A-B) `<=` smooth_compact_carrier G.
  move=> hA hB x hx.
  have e:A-B=(-1)*:B+A by rewrite scaleN1r addrC.
  rewrite e in hx.
  case: (@current_support_linear_union R h2 n m U hU (-1) B A x hx)=> hy.
    exact: hB.
  exact: hA.
have hFopp (E':Index) (A:C m):Fnu E' nu m (-A)=Fnu E' nu m A.
  exact: (@nu_flat_size_opp R h2 n U hU E' nu m A).
have h1x:0<=1+xi^-1 by rewrite addr_ge0 // invr_ge0 ltW.
have hpair i j:(Fnu H nu m (Sk i-Sk j)<=
    ((1+xi^-1)*(3*(dk i)^+2+3*(dk j)^+2))%:E)%E.
  have [hIi [hsi hFi]]:=hSk i; have [hIj [hsj hFj]]:=hSk j.
  have hIij:IFIn K m (Sk i-Sk j).
    exact: integral_flat_current_subtract_supported hIi hIj.
  apply: le_trans (hLoc _ hIij (hsptD _ _ hsi hsj)) _.
  rewrite EFinM; apply: lee_wpmul2l; first by rewrite lee_fin.
  have e:Sk i-Sk j=(Sk i-T)+(T-Sk j) by rewrite addrA subrK.
  rewrite e; apply: le_trans (@federer_4_2_26_flat_size_subadditive R h2 n U
    hU K nu m _ _ (integral_flat_current_subtract_supported hIi hTK)
    (integral_flat_current_subtract_supported hTK hIj)) _.
  rewrite -[Sk i-T]opprB hFopp EFinD.
  by apply: leeD; apply: ltW.
pose M0:=6*(1+xi^-1).
have hM0:0<=M0 by rewrite /M0 mulr_ge0.
have hCauchy:forall e:R,0<e->exists N,forall i j,(N<=i)%N->(N<=j)%N->
    mdist (v i) (v j)<e.
  move=> e he.
  have [N hN]:=@geometric_uniform_tail R q M0 e hq hM0 he.
  exists N=> i j hi hj.
  have eD:=@federer_4_2_26_factor_distance R h2 n U hU H nu m (z i) (z j).
  rewrite -/(v i) -/(v j) -/inc !ez in eD.
  have:=hpair i j; rewrite -eD lee_fin=> hle.
  apply: le_lt_trans hle _.
  have eM:q^+N*M0=(1+xi^-1)*(6*q^+N) by rewrite /M0; ring.
  apply: le_lt_trans _ (hN N (leqnn N)); rewrite eM.
  apply: ler_wpM2l=> //.
  have hci:=hck i; have hcj:=hck j.
  have hqi:=ler_wiXn2l (ltW hq0) (ltW hq1) hi.
  have hqj:=ler_wiXn2l (ltW hq0) (ltW hq1) hj.
  lra.
(* the limit S *)
have hcomp:=@federer_4_2_26_factor_complete R h2 n U hU H nu m.
have [q0 hq0lim]:=nu_flat_complete_sequence hcomp hCauchy.
have [z0 ez0]:exists w,@nu_flat_coset R h2 n U hU H nu m w=q0.
  by exists (repr q0); exact: pseudo_size_class_repr.
have hSH:IFIn H m (inc z0):=additive_subgroup_representation_member hGrp z0.
have hlim e:0<e->exists N,forall i,(N<=i)%N->
    (Fnu H nu m (inc z0-Sk i)<e%:E)%E.
  move=> he; have [N hN]:=hq0lim e he; exists N=> i hi.
  have eD:=@federer_4_2_26_factor_distance R h2 n U hU H nu m z0 (z i).
  rewrite -/inc ez ez0 in eD.
  by rewrite -eD lte_fin; exact: hN.
(* F^nu_(K u H)(T - S) = 0 *)
pose KH:=smooth_compact_union K H.
have hKKH:smooth_compact_carrier K `<=` smooth_compact_carrier KH.
  by move=> x hx; left.
have hHKH:smooth_compact_carrier H `<=` smooth_compact_carrier KH.
  by move=> x hx; right.
have hfinal:Fnu KH nu m (T-inc z0)=0.
  apply/eqP; rewrite eq_le (@nu_flat_size_nonnegative R h2 n U hU KH nu m).
  rewrite andbT; apply/lee_addgt0Pr=> e he; rewrite add0e.
  have he2:0<e/2 by rewrite divr_gt0.
  have [N hN]:=hlim _ he2.
  have h30:(0:R)<=3 by [].
  have [N' hN']:=@geometric_uniform_tail R q 3 (e/2) hq h30 he2.
  pose k:=maxn N N'.
  have [hIk [_ hFk]]:=hSk k.
  have hIF1:IFIn KH m (T-Sk k).
    exact: (@integral_flat_current_compact_monotone R h2 n U hU K KH hKKH m
      _ (integral_flat_current_subtract_supported hTK hIk)).
  have hIF2:IFIn KH m (Sk k-inc z0).
    exact: (@integral_flat_current_compact_monotone R h2 n U hU H KH hHKH m
      _ (integral_flat_current_subtract_supported (hSkH k) hSH)).
  have e1:T-inc z0=(T-Sk k)+(Sk k-inc z0) by rewrite addrA subrK.
  rewrite e1; apply: le_trans (@federer_4_2_26_flat_size_subadditive R h2 n
    U hU KH nu m _ _ hIF1 hIF2) _.
  rewrite (splitr e) EFinD; apply: leeD.
    apply: le_trans (@nu_flat_size_mono R h2 n U hU nu K KH m _ hKKH) _.
    apply: ltW; apply: lt_le_trans hFk _; rewrite lee_fin.
    have hck':=hck k; have hN'k:=hN' k (leq_maxr N N').
    lra.
  apply: le_trans (@nu_flat_size_mono R h2 n U hU nu H KH m _ hHKH) _.
  rewrite -opprB hFopp; apply: ltW; exact: hN k (leq_maxl N N').
exists (inc z0); split; first by exists H.
split; first by exists KH.
by move=> x hx; apply: hHV; exact: nu_flat_support_in hSH x hx.
Qed.

(** Source for [nu_flat_representative_iterate]: supporting lemma for
    "and assert that, for every neighborhood V of spt^nu(T) in U, T is
    congruent modulo nu to some integral flat chain with support in V.
    To make this obvious we will show ...", Federer 4.2.26, p. 425: a
    finite iteration of [federer_4_2_26_intersection_representative].
    If S = T mod nu and spt S lies in the open set W together with the
    complements of the supports of finitely many Y = T mod nu, then some
    S' = T mod nu has spt S' c W. *)
Lemma nu_flat_representative_iterate nu m (T:C m) (W:set X) (s:seq (C m)):
  (forall x,W x->Int W x)->
  (forall Y,Y \in s->GIF m Y/\Cong nu m Y T)->
  forall S:C m,GIF m S->Cong nu m T S->
  (forall x,spt m S x->W x\/exists2 Y,Y \in s & ~spt m Y x)->
  exists S':C m,GIF m S'/\Cong nu m T S'/\spt m S' `<=` W.
Proof.
move=> hW; elim: s=> [|Y s IH] hs S hS hTS hspt.
  exists S; split=> //; split=> // x hx.
  case: (hspt x hx)=> [hWx|[Y hY _]]; first exact: hWx.
  by rewrite in_nil in hY.
have hs':forall Z,Z \in s->GIF m Z/\Cong nu m Z T.
  by move=> Z hZ; apply: hs; rewrite in_cons hZ orbT.
have [hY hYT]:=hs Y (mem_head Y s).
pose W1:=W `|` [set x|exists2 Z,Z \in s & ~spt m Z x].
have hW1:forall x,W1 x->Int W1 x.
  move=> x [hx|[Z hZ hx]].
    have [r [hr hWr]]:=hW x hx.
    by exists r; split=> // h hh; left; exact: hWr h hh.
  have [[E hE] _]:=hs' Z hZ.
  have hc:@closed XT (spt m Z).
    exact: compact_closed (@metric_hausdorff R XT) (nu_flat_support_compact hE).
  have hO:@open XT (~` spt m Z) by exact: closed_openC.
  have [r [hr hOr]]:=(@norm_domain_interior_neighbourhood R X NX hNX
    (~` spt m Z) x).2 (open_nbhs_nbhs (conj hO hx)).
  by exists r; split=> // h hh; right; exists Z=> //; exact: hOr h hh.
have hSY:Cong nu m S Y.
  exact: nu_congruent_trans (nu_congruent_sym hTS) (nu_congruent_sym hYT).
have hSYW:forall x,spt m S x->spt m Y x->Int W1 x.
  move=> x hxS hxY; apply: hW1.
  case: (hspt x hxS)=> [hx|[Z hZ hx]]; first by left.
  move: hZ; rewrite in_cons=> /orP [/eqP eZ|hZ].
    by exfalso; apply: hx; rewrite eZ.
  by right; exists Z.
have [S1 [hS1 [hSS1 hS1W]]]:=
  federer_4_2_26_intersection_representative hS hY hSY hSYW.
apply: (IH hs' S1 hS1 (nu_congruent_trans hTS hSS1))=> x hx.
by case: (hS1W x hx)=> [h|[Z hZ h]]; [left|right; exists Z].
Qed.

(** Source for [federer_4_2_26_neighbourhood_representative]: Federer
    4.2.26, p. 425, "Whenever T in F_m(U) we define spt^nu(T) = cap
    {spt R: R in F_m(U), R = T mod nu} and assert that, for every
    neighborhood V of spt^nu(T) in U, T is congruent modulo nu to some
    integral flat chain with support in V."  Direct formalisation, with
    spt^nu = [nu_support] and V any set whose interior contains
    spt^nu(T).  Proof as indicated by Federer ("to make this obvious"):
    the compact set spt T ~ Int V is covered by the open sets U ~ spt R,
    R = T mod nu; a finite subcover and
    [nu_flat_representative_iterate] give S. *)
Theorem federer_4_2_26_neighbourhood_representative nu m (T:C m)
    (V:set X):
  GIF m T->(forall x,@nu_support R h2 n U hU nu m T x->Int V x)->
  exists S:C m,GIF m S/\Cong nu m T S/\spt m S `<=` V.
Proof.
move=> hT hV.
have [K hK]:=hT.
pose IV:=[set x|Int V x].
have hIV:forall x,IV x->Int IV x by move=> x; exact: nu_flat_interior_open.
have hIVo:@open XT IV.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX IV x).1 (hIV x hx).
pose D:=[set Y:C m|GIF m Y/\Cong nu m Y T].
pose F:=fun Y:C m=>[set x:XT|~spt m Y x].
have hFo:forall Y,D Y->@open XT (F Y).
  move=> Y [[E hE] _]; apply: closed_openC.
  exact: compact_closed (@metric_hausdorff R XT) (nu_flat_support_compact hE).
pose A:=[set x:XT|spt m T x] `&` ~` IV.
have hA:@compact XT A.
  rewrite /A; apply: compact_closedI; first exact: nu_flat_support_compact hK.
  exact: open_closedC.
have hcov:A `<=` \bigcup_(Y in D) F Y.
  move=> x [hx hnx].
  have [Y [hY [hYT hnY]]]:exists Y:C m,GIF m Y/\Cong nu m Y T/\~spt m Y x.
    apply: contrapT=> hno; apply: hnx; apply: hV=> Y hY hYT.
    by apply: contrapT=> hnY; apply: hno; exists Y.
  by exists Y.
have [D' hD' hcovD']:=@compact_open_finite_cover XT (C m) D F A hA hFo hcov.
have hrefl:Cong nu m T T.
  by exists K; rewrite subrr (@nu_flat_size_zero R h2 n U hU K nu m).
have hs:forall Y,Y \in enum_fset D'->GIF m Y/\Cong nu m Y T.
  by move=> Y hY; have:=hD' Y hY; rewrite in_setE.
have hsptT:forall x,spt m T x->
    IV x\/exists2 Y,Y \in enum_fset D' & ~spt m Y x.
  move=> x hx; have [hIVx|hnIVx]:=pselect (IV x); first by left.
  have [Y hY hFY]:=hcovD' x (conj hx hnIVx).
  by right; exists Y.
have [S [hS [hTS hSV]]]:=@nu_flat_representative_iterate nu m T IV
  (enum_fset D') hIV hs T hT hrefl hsptT.
exists S; split=> //; split=> // x hx.
exact: (norm_domain_interior_member hNX (hSV x hx)).
Qed.

End NuFlatRepresentative.
