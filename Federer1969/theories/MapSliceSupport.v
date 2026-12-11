(** Federer (1969), 4.3.1, p. 435: the support of T restricted f^# phi.
    "We will prove that T restricted f^# phi is a flat chain; clearly
    spt(T restricted f^# phi) c f^(-1)(spt phi) cap spt T."

    The inclusion in spt T holds because T restricted psi = 0 whenever
    spt psi does not meet spt T.  The inclusion in f^(-1)(spt phi)
    holds because [T restricted f^# phi](psi) = 0 whenever phi o f
    vanishes on spt psi.  For T of finite mass this is the estimate
    |[T restricted f^# phi](psi)| <= integral ||phi o f|| Lip(f|K)^n
    ||psi|| d||T|| of p. 436 ([map_slice_functional_variation]); for a
    general flat T it follows from the decomposition T = (T - dS) + dS
    of 4.1.24 used on p. 436, since spt d psi c spt psi.  Here spt phi
    is the closure of {y : phi(y) <> 0}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormOpenTopology NormClosureBalls NormClassOneUP
  DirectedSeminormTopology OpenLocalLipschitzCompact InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP SmoothCompactSet SmoothFunctionSupport SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP SmoothTestSpaces
  FunctionalSupportUP CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentSupportGeometry CurrentSupportAgreement CurrentTestOutside
  CurrentTestFormProduct CurrentContraction CurrentBoundarySupport
  CurrentCoefficientNorms CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentRadonSupport
  CurrentBoundary CurrentTestExteriorDerivative FlatCurrentsUP
  FlatCurrentBoundary FlatCurrentFinite CurrentFlatNorm
  FlatCurrentAttainedFlatFilling CurrentFlatLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentCompactSmoothApproximation
  ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureConullZeroIntegral SummableRealFunctionUP AlternatingForms
  TensorUP Bilinear AlternatingProduct ScalarCoefficients
  MapSliceTopAction MapSliceImage MapSliceMassBound MapSliceFlatBound
  MapSliceCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceSupport.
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
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation tvalue d:=(@current_test_value R h2 N U hU d).
Local Notation tsupport d:=(@current_test_support R h2 N d U hU).
Local Notation support d:=(@current_support R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).

(** Source for [map_slice_product_test_support]: the test form
    psi wedge omega used in T restricted psi vanishes where psi
    vanishes, so spt(psi wedge omega) c spt psi, Federer 4.1.7,
    p. 356, as used for "spt(T restricted f^# phi) c ... spt T" in
    4.3.1, p. 435.  Supporting lemma. *)
Lemma map_slice_product_test_support (chi:DT k) (omega:DT n):
  tsupport (k+n) (@current_test_form_product R h2 N k n U hU (inc k chi)
    omega) `<=` tsupport k chi.
Proof.
move=>x [hx hCl];split=>//.
apply:(@closureS XT _ _ _ x hCl)=>y hy hChi;apply:hy.
case:(pselect (U y))=>hUy;last exact:current_test_value_outside.
rewrite (current_test_form_product_values _ _ hUy).
change (form_wedge h2 (@scalar_bilinear R) (tvalue k chi y)
  (tvalue n omega y)=0).
by rewrite hChi (bil0l (@form_wedge_bilinear R h2 X R^o _
  (scalar_bilinear R) k n)).
Qed.

(** Source for [map_slice_contraction_disjoint_zero]: T restricted
    psi = 0 whenever spt psi does not meet spt T, Federer 4.1.7,
    p. 356, as used for "spt(T restricted f^# phi) c ... spt T" in
    4.3.1, p. 435.  Supporting lemma. *)
Lemma map_slice_contraction_disjoint_zero (T:C (k+n)) (chi:DT k):
  (forall x,support (k+n) T x->~tsupport k chi x)->contract chi T=0.
Proof.
move=>hDisjoint.
apply:(@current_values_extensional R h2 N n U hU)=>omega.
rewrite current_contraction_evaluation linear0.
apply:current_test_disjoint_support_zero=>x hx hProduct.
exact:(hDisjoint x hx (map_slice_product_test_support hProduct)).
Qed.

(** Source for [map_slice_functional_disjoint_zero]:
    [T restricted f^# phi](psi) = 0 whenever spt psi does not meet
    spt T, since then T restricted psi = 0 and f#(T restricted psi) =
    0; this gives "spt(T restricted f^# phi) c ... spt T", Federer
    4.3.1, p. 435.  Supporting lemma. *)
Lemma map_slice_functional_disjoint_zero (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (chi:DT k):
  is_map_slice_bounded_baire_form h2 phi->
  (forall x,support (k+n) T x->~tsupport k chi x)->Fn k T hT phi chi=0.
Proof.
move=>[hBaire [B [hB0 hB]]] hDisjoint.
have hZero:=map_slice_contraction_disjoint_zero hDisjoint.
have hP:=@map_slice_contraction_flat R h2 N n k U hU T chi hT.
have hDiff:@is_flat_current R h2 N n U hU (contract chi T-contract chi T).
  by rewrite subrr -hZero.
have hQ:@map_slice_image R h2 N n k U hU f hLocal T hT chi=0.
  rewrite /map_slice_image.
  rewrite (@current_flat_lipschitz_pushforward_proof_independent R h2 N n n
    U Full hU hFull f hImage hLocal _ _ hP).
  rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N n n U Full
    hU hFull f hImage hLocal _ _ hP hDiff);last by rewrite hZero subrr.
  rewrite (@current_flat_lipschitz_pushforward_subtract R h2 N n n U Full
    hU hFull f hImage hLocal _ _ hP hP hDiff).
  exact:subrr.
have hQF:=@map_slice_image_flat R h2 N n k U hU f hLocal T hT chi.
rewrite hQ in hQF.
have[g [hg [_ hBound]]]:=@map_slice_top_action_bound R h2 n 0 phi B hQF
  hBaire hB0 hB.
rewrite (map_slice_density_zero hg) mulr0 normr_le0 in hBound.
by rewrite /map_slice_functional hQ (eqP hBound) mulr0.
Qed.

(** Source for [map_slice_functional_finite_vanish]: for T in
    F_(m,K)(U) with M(T) < infinity, [T restricted f^# phi](psi) = 0
    whenever phi o f vanishes on spt psi, by the estimate
    |[T restricted f^# phi](psi)| <= Lip(f|K)^n integral ||phi o f||
    ||psi|| d||T|| underlying "||T restricted f^# phi|| <= Lip(f|K)^n
    ||T|| restricted (||phi|| o f)", Federer 4.3.1, p. 436.
    Supporting lemma for "spt(T restricted f^# phi) c f^(-1)(spt
    phi)", p. 435. *)
Lemma map_slice_functional_finite_vanish (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hFlat:FlatK (k+n) K T)
    (hFinite:(@CurrentMass.value R h2 N (k+n) U hU T< +oo)%E)
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (chi:DT k):
  is_map_slice_bounded_baire_form h2 phi->
  (forall x,tsupport k chi x->phi (f x)=0)->Fn k T hT phi chi=0.
Proof.
move=>hPhi hVanish.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have hRep:=@current_finite_mass_representation R h2 N (k+n) U hU T hFinite.
have[a [hI hA]]:=@map_slice_functional_variation R h2 N n k U hU f hLocal K
  T hRep hFlat hFinite chi L hLeast phi hPhi.
rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
  T T hT (ex_intro _ K hFlat) phi chi (erefl T)).
apply/eqP;rewrite -normr_le0 -lee_fin;apply:(le_trans hA).
have hLaws:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hRep.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws hLaws).
have hAlmost:=@current_radon_outside_support_null R h2 N (k+n) U hU T hRep.
suff->:a=0 by [].
apply:(measure_integral_unique hI).
apply:(measure_almost_zero_integral hm).
apply:(measure_almost_everywhere_mono hm _ hAlmost)=>x _.
apply/real_total_integrand_graph;congr (_%:E).
case:(pselect (tvalue k chi (set_val x)=0))=>hChi.
  by rewrite hChi (real_seminorm_zero
    (@current_form_comass_real_norm R h2 N k).1) mulr0 mulr0.
have hSupport:tsupport k chi (set_val x).
  split;first exact:(set_valP x).
  exact:(@subset_closure XT _ _ hChi).
by rewrite (hVanish _ hSupport) (real_seminorm_zero
  (@current_form_comass_real_norm R h2 n n).1) mul0r.
Qed.
End MapSliceSupport.

Section MapSliceSupportClaim.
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
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tsupport d:=(@current_test_support R h2 N d U hU).
Local Notation support d:=(@current_support R h2 N U hU d).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation dT:=(@current_test_exterior_derivative R h2 N k U hU).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).

(** Source for [map_slice_functional_preimage_vanish]: for T in
    F_m(U), [T restricted f^# phi](psi) = 0 whenever phi o f vanishes
    on spt psi.  Federer 4.3.1, p. 436: "choose S in F_(m+1,K)(U) with
    M(T - dS) + M(S) = F_K(T) < infinity, and infer T restricted f^#
    phi = (T - dS) restricted f^# phi + (-1)^n d(S restricted f^#
    phi)"; spt d psi c spt psi.  Supporting lemma for "spt(T
    restricted f^# phi) c f^(-1)(spt phi)", p. 435. *)
Lemma map_slice_functional_preimage_vanish (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (psi:DT k):
  is_map_slice_bounded_baire_form h2 phi->
  (forall x,tsupport k psi x->phi (f x)=0)->Fn k T hT phi psi=0.
Proof.
move=>hPhi hVanish.
have[K hFlat]:=hT.
have[S [hSF [_ [hRF [hSfin hRfin]]]]]:=
  @flat_current_attained_flat_filling R h2 N (k+n) U hU K T hFlat.
have hBdF:=@flat_current_boundary_supported R h2 N (k+n) U hU K S hSF.
have hR:@is_flat_current R h2 N (k+n) U hU (T-bd (k+n) S):=ex_intro _ K hRF.
have hBd:@is_flat_current R h2 N (k+n) U hU (bd (k+n) S):=ex_intro _ K hBdF.
have hS:@is_flat_current R h2 N (k.+1+n) U hU S:=ex_intro _ K hSF.
have hSum:@is_flat_current R h2 N (k+n) U hU (1*:(T-bd (k+n) S)+bd (k+n) S).
  by rewrite scale1r subrK.
rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
  T (1*:(T-bd (k+n) S)+bd (k+n) S) hT hSum phi psi);last first.
  by rewrite scale1r subrK.
rewrite (@map_slice_functional_linear_current R h2 N n k U hU f hLocal
  1 _ _ hR hBd hSum phi psi hPhi) mul1r.
rewrite (@map_slice_functional_finite_vanish R h2 N n k U hU f hLocal K _
  hRF hRfin hR phi psi hPhi hVanish) add0r.
have hBoundary:=@map_slice_functional_boundary R h2 N n k U hU f hLocal S hS
  phi psi.
have hEq:Fn k (bd (k+n) S) hBd phi psi=
    (-1)^+n*Fn k.+1 S hS phi (dT psi).
  rewrite hBoundary mulrA -exprMn mulrNN mulr1 expr1n mul1r.
  exact:(@map_slice_functional_current_independent R h2 N n k U hU f hLocal
    _ _ hBd _ phi psi (erefl _)).
rewrite hEq (@map_slice_functional_finite_vanish R h2 N n k.+1 U hU f hLocal
  K _ hSF hSfin hS phi (dT psi) hPhi) ?mulr0// =>x hx.
exact:(hVanish x (@current_test_exterior_support_subset R h2 N k U hU psi x
  hx)).
Qed.

(** Source for [federer_4_3_1_support]: "clearly spt(T restricted f^#
    phi) c f^(-1)(spt phi) cap spt T", Federer 4.3.1, p. 435.  Direct
    formalisation for T in F_m(U) and a bounded Baire n-form phi on
    R^n, with spt phi the closure of {y : phi(y) <> 0}. *)
Theorem federer_4_3_1_support (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  support k (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi)
    `<=` f @^-1` (@closure YT [set y:YT|phi y<>0]) `&` support (k+n) T.
Proof.
move=>hPhi x hx.
have hxU:U x:=hx.1.
have hAnnihilate:forall W:set X,norm_open_family hNX W->
    (forall psi:DT k,tsupport k psi `<=` W->Fn k T hT phi psi=0)->~W x.
  move=>W hW hZero hWx;apply:hx.2;exists W;split=>//;split=>// psi hPsi.
  rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hLocal T hT
    phi hPhi psi).
  exact:hZero.
split.
- apply:contrapT=>hNot.
  have[e [he hBall]]:exists e:R,0<e /\ forall y,NY (y-f x)<e->phi y=0.
    apply:contrapT=>hNo;apply:hNot.
    apply/(@norm_closure_balls R Y NY hNY)=>e he.
    apply:contrapT=>hNone;apply:hNo;exists e;split=>// y hy.
    by apply:contrapT=>hy0;apply:hNone;exists y.
  have[_ hCont]:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
    U f hU hLocal x hxU.
  have[d [hd hD]]:=hCont e he.
  apply:(hAnnihilate [set y|NX (y-x)<d]).
  + exact:(@seminorm_family_ball_open R X unit (fun _=>NX)
      (norm_open_family hNX) (norm_single_seminorm_directed hNX)
      (norm_open_family_seminorm_laws hNX) tt x d).
  + move=>psi hPsi.
    apply:map_slice_functional_preimage_vanish=>// z hz.
    apply:hBall.
    have h:=hD (z-x);rewrite addrC subrK in h.
    exact:(h hz.1 (hPsi z hz)).
  + by rewrite /= subrr (real_seminorm_zero hNX.1).
- apply:contrapT=>hNo.
  have[W [[hW hWT] hWx]]:exists W,
      @smooth_functional_annihilation_open R X (A_m X R^o (k+n)) NX hNX U
        (DT (k+n)) (@current_test_value R h2 N U hU (k+n))
        (@current_value R h2 N U hU (k+n) T) W /\ W x.
    by apply:contrapT=>hNone;apply:hNo;split.
  apply:(hAnnihilate W hW _ hWx)=>psi hPsi.
  apply:map_slice_functional_disjoint_zero=>// z hz hzPsi.
  by apply:hz.2;exists W;split=>//;exact:hPsi.
Qed.
End MapSliceSupportClaim.
