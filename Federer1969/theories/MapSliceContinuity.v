(** Federer (1969), 4.3.1, p. 436: continuity of T restricted f^# phi in
    T, normality and flatness.

    "If T_j in F_(m,K)(U) and F_K(T_j - T) -> 0 as j -> infinity, then
    F_K(T_j restricted f^# phi - T restricted f^# phi) -> 0 as
    j -> infinity.  If T in N_(m,K)(U), then T restricted f^# phi in
    N_(m-n,K)(U).  If T in F_(m,K)(U), then T restricted f^# phi in
    F_(m-n,K)(U)."  These follow from the linearity of T restricted
    f^# phi in T, the flat estimate of MapSliceCurrent.v, the boundary
    formula and the mass estimate of MapSliceCurrentLaws.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP SmoothCompactSet
  SmoothTestSpaces CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentCoefficientNorms CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentFiniteMassRepresentation
  CurrentSupportGeometry CompactRepresentedCurrentMass CurrentBoundary
  NormalCurrentsUP FlatCurrentsUP FlatCurrentClosure FlatCurrentFinite
  FlatCurrentBoundary CurrentFlatNorm CurrentFlatDualSeminormBasic
  CurrentCompactSmoothApproximation ExtendedRealOrderTopology
  CurrentIntegrationCriterion
  AlternatingForms MapSliceTopAction MapSliceImage MapSliceMassBound
  MapSliceFlatBound MapSliceCurrent MapSliceCurrentLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceContinuity.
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
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d K:=(@current_flat_norm R h2 N d U hU K).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).

(** Source for [map_slice_form_contraction_linear_current]: T |->
    T restricted f^# phi is linear on F_m(U), Federer 4.3.1, p. 436,
    used in "T restricted f^# phi = (T - dS) restricted f^# phi + ...".
    Supporting lemma. *)
Lemma map_slice_form_contraction_linear_current (c:R) (T S:C (k+n))
    (hT:flat (k+n) T) (hS:flat (k+n) S) (hTS:flat (k+n) (c*:T+S))
    (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  contraction (c*:T+S) hTS phi=c*:contraction T hT phi+contraction S hS phi.
Proof.
move=>hPhi.
apply:(@current_values_extensional R h2 N k U hU)=>psi.
rewrite (linD (hom_linear (@current_value R h2 N U hU k))) hom_addE.
rewrite current_value_scale !(@map_slice_form_contraction_value R h2 N n k U
  hU f hLocal _ _ phi hPhi).
exact:(@map_slice_functional_linear_current R h2 N n k U hU f hLocal c T S
  hT hS hTS phi psi hPhi).
Qed.

(** Source for [map_slice_form_contraction_flat_difference]:
    F_K(T restricted f^# phi - S restricted f^# phi) <= Lip(f|K)^n
    F_K(T - S) M(phi) for T, S in F_(m,K)(U), Federer 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_form_contraction_flat_difference
    (K:smooth_compact_set hNX U) (L:R)
    (hLeast:@is_least_metric_lipschitz_constant R XT YT
      (smooth_compact_carrier K) f L)
    (T S:C (k+n)) (hTK:FlatK (k+n) K T) (hSK:FlatK (k+n) K S)
    (hT:flat (k+n) T) (hS:flat (k+n) S) (phi:Y->A) (B c:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  FK (k+n) K (T-S)=c%:E->
  (FK k K (contraction T hT phi-contraction S hS phi)<=(L^+n*c*B)%:E)%E.
Proof.
move=>hPhi hB hc.
have hDK:FlatK (k+n) K (T-S).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) T S hTK hSK).
have hD:flat (k+n) (T-S):=ex_intro _ K hDK.
have hSum:flat (k+n) ((-1)*:S+T).
  by rewrite scaleN1r addrC.
have hEq:contraction T hT phi-contraction S hS phi=contraction (T-S) hD phi.
  have h:=map_slice_form_contraction_linear_current hS hT hSum hPhi.
  have ->:contraction T hT phi-contraction S hS phi=
    (-1)*:contraction S hS phi+contraction T hT phi.
    by rewrite scaleN1r addrC.
  rewrite -h.
  apply:(@current_values_extensional R h2 N k U hU)=>psi.
  rewrite !(@map_slice_form_contraction_value R h2 N n k U hU f hLocal _ _
    phi hPhi).
  apply:(@map_slice_functional_current_independent R h2 N n k U hU f hLocal).
  by rewrite scaleN1r addrC.
rewrite hEq.
exact:(@federer_4_3_1_flat_estimate R h2 N n k U hU f hLocal K L hLeast
  (T-S) hDK hD phi B c hPhi hB hc).2.
Qed.

(** Source for [map_slice_flat_norm_value]: F_K(T) < infinity for T
    in F_(m,K)(U), Federer 4.1.12, p. 367, used in 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_flat_norm_value d (K:smooth_compact_set hNX U) (T:C d):
  FlatK d K T->exists c:R,0<=c /\ FK d K T=c%:E.
Proof.
move=>hT.
have hFin:(FK d K T< +oo)%E:=
  @flat_current_supported_finite R h2 N d U hU K T hT.
have hF0:(0<=FK d K T)%E:=
  @current_flat_dual_nonnegative R h2 N d U hU K (value d T).
have hNum:FK d K T \is a fin_num by rewrite ge0_fin_numE.
exists (fine (FK d K T));split;last by rewrite fineK.
by rewrite -lee_fin fineK.
Qed.

(** Source for [federer_4_3_1_flat_continuity]: "If T_j in F_(m,K)(U)
    and F_K(T_j - T) -> 0 as j -> infinity, then F_K(T_j restricted
    f^# phi - T restricted f^# phi) -> 0 as j -> infinity", Federer
    4.3.1, p. 436.  Direct formalisation for a bounded Baire phi. *)
Theorem federer_4_3_1_flat_continuity (K:smooth_compact_set hNX U)
    (u:nat->C (k+n)) (T:C (k+n)) (huK:forall j,FlatK (k+n) K (u j))
    (hTK:FlatK (k+n) K T) (hu:forall j,flat (k+n) (u j)) (hT:flat (k+n) T)
    (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  (forall eps:R,0<eps->exists J:nat,forall j,(J<=j)%N->
    (FK (k+n) K (u j-T)<eps%:E)%E)->
  forall eps:R,0<eps->exists J:nat,forall j,(J<=j)%N->
    (FK k K (contraction (u j) (hu j) phi-contraction T hT phi)<eps%:E)%E.
Proof.
move=>hPhi hConv eps hEps.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have[B [hB0 hB]]:=hPhi.2.
pose a:=L^+n*B+1.
have ha:0<a by rewrite /a ltr_wpDl//;apply:mulr_ge0;[exact:exprn_ge0|].
have[J hJ]:=hConv (eps/a) (divr_gt0 hEps ha).
exists J=>j hj.
have hDK:FlatK (k+n) K (u j-T).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) _ _ (huK j) hTK).
have[c [hc0 hc]]:=map_slice_flat_norm_value hDK.
have hBound:=map_slice_form_contraction_flat_difference hLeast (huK j) hTK
  (hu j) hT hPhi hB hc.
apply:(le_lt_trans hBound);rewrite lte_fin.
have hcE:c<eps/a by rewrite -lte_fin -hc;exact:hJ j hj.
have hLB:0<=L^+n*B by apply:mulr_ge0;[exact:exprn_ge0|].
rewrite -mulrA [c*B]mulrC mulrA.
apply:(le_lt_trans (_:_<=a*c)).
  by apply:ler_wpM2r=>//;rewrite /a lerDl.
by rewrite mulrC -ltr_pdivlMr.
Qed.

(** Source for [map_slice_normal_flat]: a normal current supported in
    K belongs to F_(m,K)(U), Federer 4.1.12, p. 367.  Supporting
    lemma. *)
Lemma map_slice_normal_flat d (K:smooth_compact_set hNX U) (T:C d):
  @normal_currents_supported_in R h2 N U hU d K T->FlatK d K T.
Proof.
move=>hT eps hEps;exists T;split=>//.
by rewrite subrr current_flat_norm_zero lte_fin.
Qed.
End MapSliceContinuity.

Section MapSliceNormal.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation NormalK d K:=(@normal_currents_supported_in R h2 N U hU d K).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).

(** Source for [map_slice_contraction_finite_mass]: M(T restricted f^#
    phi) < infinity for T in F_(m,K)(U) with M(T) < infinity, Federer
    4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_contraction_finite_mass k (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hTK:FlatK (k+n) K T) (hT:flat (k+n) T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->(M (k+n) T< +oo)%E->
  (M k (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi)<
    +oo)%E.
Proof.
move=>hPhi hFin.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have[B [hB0 hB]]:=hPhi.2.
have[a [ha hA]]:=@current_finite_mass_value R h2 N (k+n) U hU T hFin.
exact:(le_lt_trans (@federer_4_3_1_mass_estimate R h2 N n k U hU f hLocal K
  L hLeast T hTK hT a hA phi B hPhi hB) (ltry _)).
Qed.

(** Source for [federer_4_3_1_normal]: "If T in N_(m,K)(U), then
    T restricted f^# phi in N_(m-n,K)(U)", Federer 4.3.1, p. 436.
    Direct formalisation for a bounded Baire phi. *)
Theorem federer_4_3_1_normal k (K:smooth_compact_set hNX U) (T:C (k+n))
    (hT:flat (k+n) T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->NormalK (k+n) K T->
  NormalK k K (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Proof.
move=>hPhi hN.
have hTK:=map_slice_normal_flat hN.
have hMT:=@compact_represented_current_finite_mass R h2 N (k+n) U hU T
  hN.1.1.1 hN.1.2.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have[B [hB0 hB]]:=hPhi.2.
have[c [hc0 hc]]:=map_slice_flat_norm_value hTK.
have[hSupp _]:=@federer_4_3_1_flat_estimate R h2 N n k U hU f hLocal K L
  hLeast T hTK hT phi B c hPhi hB hc.
have hMS:=map_slice_contraction_finite_mass hTK hT hPhi hMT.
split;last exact:hSupp.
split;last exact:(@current_support_compact_bound R h2 N k U hU K _ hSupp).
split;first exact:(@current_finite_mass_representation R h2 N k U hU _ hMS).
move:T hT hN hTK hMT hc hSupp hMS;case:k=>[|j] T hT hN hTK hMT hc hSupp hMS.
  exact:I.
have hBN:=hN.1.1.2.
change (@is_integration_representable_current R h2 N j U hU
  (@current_boundary R h2 N j U hU
    (@map_slice_form_contraction R h2 N n j.+1 U hU f hLocal T hT phi))).
rewrite (@federer_4_3_1_boundary R h2 N n j U hU f hLocal T hT phi hPhi).
apply:current_finite_mass_representation.
rewrite -[X in M j X]addr0.
apply:current_finite_mass_linear_combination;last first.
  by rewrite current_mass_zero;exact:ltry.
have hBK:=@flat_current_boundary_supported R h2 N (j+n) U hU K T hTK.
apply:(map_slice_contraction_finite_mass hBK).
- exact:hPhi.
- exact:(@compact_represented_current_finite_mass R h2 N (j+n) U hU _ hBN
    (@current_support_compact_bound R h2 N (j+n) U hU K _
      (@flat_current_supported_support R h2 N (j+n) U hU K _ hBK))).
Qed.

(** Source for [federer_4_3_1_flat]: "If T in F_(m,K)(U), then
    T restricted f^# phi in F_(m-n,K)(U)", Federer 4.3.1, p. 436.
    Direct formalisation for a bounded Baire phi: approximate T by
    normal currents and apply [federer_4_3_1_normal] and the flat
    estimate. *)
Theorem federer_4_3_1_flat k (K:smooth_compact_set hNX U) (T:C (k+n))
    (hT:flat (k+n) T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->FlatK (k+n) K T->
  FlatK k K (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Proof.
move=>hPhi hTK eps hEps.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have[B [hB0 hB]]:=hPhi.2.
pose a:=L^+n*B+1.
have ha:0<a by rewrite /a ltr_wpDl//;apply:mulr_ge0;[exact:exprn_ge0|].
have[S [hSN hTS]]:=hTK (eps/a) (divr_gt0 hEps ha).
have hSK:=map_slice_normal_flat hSN.
have hS:flat (k+n) S:=ex_intro _ K hSK.
exists (@map_slice_form_contraction R h2 N n k U hU f hLocal S hS phi).
split;first exact:federer_4_3_1_normal.
have hDK:FlatK (k+n) K (T-S).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) _ _ hTK hSK).
have[c [hc0 hc]]:=map_slice_flat_norm_value hDK.
have hBound:=@map_slice_form_contraction_flat_difference R h2 N n k U hU f
  hLocal K L hLeast T S hTK hSK hT hS phi B c hPhi hB hc.
apply:(le_lt_trans hBound);rewrite lte_fin.
have hcE:c<eps/a by rewrite -lte_fin -hc.
have hLB:0<=L^+n*B by apply:mulr_ge0;[exact:exprn_ge0|].
rewrite -mulrA [c*B]mulrC mulrA.
apply:(le_lt_trans (_:_<=a*c)).
  by apply:ler_wpM2r=>//;rewrite /a lerDl.
by rewrite mulrC -ltr_pdivlMr.
Qed.
End MapSliceNormal.
