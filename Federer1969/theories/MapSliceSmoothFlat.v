(** Federer (1969), 4.3.1, pp. 436-437: the flat estimate
      F_K(T restricted g^# phi) <= 2^(m+1) L^n M(phi) F_K(T)
    for T in F_(m,K)(U), m = k + n, and g : U -> R^n of class infinity
    with ||Dg(x)|| <= L for x in K.  The proof is that of p. 436
    ("we recall the last paragraph of 4.1.24 to choose S in
    F_(m+1,K)(U) with M(T - dS) + M(S) = F_K(T)"), with the smooth
    estimates of MapSliceSmoothMass.v in place of the estimates with
    Lip(g|K).  The constant 2^(m+1) bounds the binomial coefficients
    C(m,k) and C(m+1,k+1) of 1.8.1, p. 39.  The file also proves the
    resulting bound for differences, used at the top of p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomOperator LipschitzUP SmoothCompactSet SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP SmoothTestSpaces
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentCoefficientNorms
  CurrentMassUP
  CurrentMassSealed CurrentMassBasic CurrentMapDifferential CurrentBoundary
  CurrentTestExteriorDerivative FlatCurrentsUP FlatCurrentClosure
  FlatCurrentBoundary FlatCurrentFinite CurrentFlatNorm
  CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic FlatCurrentAttainedFlatFilling
  ExtendedRealOrderTopology AlternatingForms MapSliceTopAction
  MapSliceImage MapSliceFlatBound MapSliceCurrent MapSliceContinuity
  MapSliceBoundaryVariation MapSliceSmoothMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceSmoothFlat.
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
Variable g:X->Y.
Hypothesis hGLocal:@is_locally_metric_lipschitz R XT YT U g.
Hypothesis hg:norm_class_all_orders hNX hNY U g.
Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hL:0<=L.
Hypothesis hDer:forall x,smooth_compact_carrier K x->
  @euclidean_operator_norm R N n (@current_map_differential R N n U g x)<=L.
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d:=(@current_flat_norm R h2 N d U hU K).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU g hGLocal T hT).
Local Notation Sg T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU g hGLocal T hT phi).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation dT:=(@current_test_exterior_derivative R h2 N k U hU).

(** Source for [map_slice_smooth_functional_flat_bound]: "F_K(T
    restricted f^# phi) <= M[(T - dS) restricted f^# phi] + M(S
    restricted f^# phi)", Federer 4.3.1, p. 436, for g of class
    infinity with ||Dg|| <= L on K: |[T restricted g^# phi](psi)| <=
    2^(m+1) L^n M(phi) F_K(T) F_K(psi).  Supporting lemma for the
    limit at the top of p. 437. *)
Theorem map_slice_smooth_functional_flat_bound (T:C (k+n))
    (hFlat:FlatK (k+n) T) (hTF:flat (k+n) T) (phi:Y->A) (B c:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  FK (k+n) T=c%:E->
  forall psi:DT k,`|Fn k T hTF phi psi|<=2^+(k+n).+1*L^+n*B*c*Flat psi.
Proof.
move=>hPhi hB hc psi.
have[S [hSF [hMin [hRF [hSfin hRfin]]]]]:=
  @flat_current_attained_flat_filling R h2 N (k+n) U hU K T hFlat.
have[a [ha hA]]:=@current_finite_mass_value R h2 N (k+n) U hU _ hRfin.
have[b [hb hBm]]:=@current_finite_mass_value R h2 N (k+n).+1 U hU _ hSfin.
have hcab:c=a+b.
  have h:=hMin.2.1;rewrite hc hA hBm in h.
  by rewrite -EFinD in h;case:h.
have hBdF:=@flat_current_boundary_supported R h2 N (k+n) U hU K S hSF.
have hR:flat (k+n) (T-bd (k+n) S):=ex_intro _ K hRF.
have hBd:flat (k+n) (bd (k+n) S):=ex_intro _ K hBdF.
have hS:flat (k.+1+n) S:=ex_intro _ K hSF.
have hSum:flat (k+n) (1*:(T-bd (k+n) S)+bd (k+n) S).
  by rewrite scale1r subrK.
have hDecomp:Fn k T hTF phi psi=
    Fn k (T-bd (k+n) S) hR phi psi+Fn k (bd (k+n) S) hBd phi psi.
  rewrite (@map_slice_functional_current_independent R h2 N n k U hU g
    hGLocal T (1*:(T-bd (k+n) S)+bd (k+n) S) hTF hSum phi psi);last first.
    by rewrite scale1r subrK.
  by rewrite (@map_slice_functional_linear_current R h2 N n k U hU g hGLocal
    1 _ _ hR hBd hSum phi psi hPhi) mul1r.
have hBoundary:=@map_slice_functional_boundary R h2 N n k U hU g hGLocal S
  hS phi psi.
have hBdEq:Fn k (bd (k+n) S) hBd phi psi=
    (-1)^+n*Fn k.+1 S hS phi (dT psi).
  rewrite hBoundary mulrA -exprMn mulrNN mulr1 expr1n mul1r.
  exact:(@map_slice_functional_current_independent R h2 N n k U hU g
    hGLocal _ _ hBd _ phi psi (erefl _)).
have hFirst:nu k K 0%N (inc k psi)<=Flat psi.
  by rewrite /current_flat_test_seminorm current_flat_form_seminorm_formula
    le_max lexx.
have hSecond:nu k.+1 K 0%N (inc k.+1 (dT psi))<=Flat psi.
  by rewrite current_test_exterior_derivative_inclusion
    /current_flat_test_seminorm current_flat_form_seminorm_formula le_max
    lexx orbT.
have hTR:=@map_slice_smooth_functional_value_bound R h2 N n k U hU g hGLocal
  hg K (T-bd (k+n) S) hRF hR a hA phi B L psi hPhi hB hL hDer.
have hTS:=@map_slice_smooth_functional_value_bound R h2 N n k.+1 U hU g
  hGLocal hg K S hSF hS b hBm phi B L (dT psi) hPhi hB hL hDer.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hTerm i l (v w:R):(i<=(k+n).+1)%N->0<=v->v<=Flat psi->0<=w->
    B*(L^+n*('C(i,l)%:R*v*w))<=2^+(k+n).+1*L^+n*B*Flat psi*w.
  move=>hi hv hvF hw.
  have hW:0<=L^+n*B*w by apply:mulr_ge0;[apply:mulr_ge0;[exact:exprn_ge0|]|].
  have->:B*(L^+n*('C(i,l)%:R*v*w))=('C(i,l)%:R*v)*(L^+n*B*w) by ring.
  have->:2^+(k+n).+1*L^+n*B*Flat psi*w=(2^+(k+n).+1*Flat psi)*(L^+n*B*w).
    by ring.
  apply:ler_wpM2r=>//;apply:ler_pM.
  - exact:ler0n.
  - exact:hv.
  - rewrite -natrX ler_nat;apply:leq_trans (map_slice_binomial_exp2 i l) _.
    by rewrite leq_pexp2l.
  - exact:hvF.
have hNu d (gamma:@current_smooth_space R h2 N U hU d):
    0<=nu d K 0%N gamma.
  exact:(smooth_derivative_seminorm_nonnegative
    (smooth_function_derivative_seminorm_laws (hD d) K 0%N) gamma).
rewrite hDecomp hBdEq hcab.
apply:(le_trans (ler_normD _ _)).
have->:2^+(k+n).+1*L^+n*B*(a+b)*Flat psi=
  2^+(k+n).+1*L^+n*B*Flat psi*a+2^+(k+n).+1*L^+n*B*Flat psi*b by ring.
apply:lerD.
- apply:(le_trans hTR);apply:hTerm.
  + exact:leqnSn.
  + exact:hNu.
  + exact:hFirst.
  + exact:ha.
- rewrite normrM normrX normrN1 expr1n mul1r.
  apply:(le_trans hTS);apply:hTerm.
  + exact:leqnn.
  + exact:hNu.
  + exact:hSecond.
  + exact:hb.
Qed.

(** Source for [map_slice_smooth_flat_estimate]: "F_K(T restricted
    f^# phi) <= ... <= Lip(f|K)^n F_K(T) M(phi)", Federer 4.3.1,
    p. 436, for g of class infinity, with 2^(m+1) sup_K ||Dg||^n in
    place of Lip(g|K)^n.  Supporting lemma for p. 437. *)
Theorem map_slice_smooth_flat_estimate (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hTF:flat (k+n) T) (phi:Y->A) (B c:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  FK (k+n) T=c%:E->
  (FK k (Sg T hTF phi)<=(2^+(k+n).+1*L^+n*B*c)%:E)%E.
Proof.
move=>hPhi hB hc.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hc0:0<=c.
  rewrite -lee_fin -hc.
  exact:(@current_flat_dual_nonnegative R h2 N (k+n) U hU K _).
rewrite /current_flat_norm (map_slice_form_contraction_hom hGLocal hTF hPhi).
apply:(@current_flat_dual_upper_from_bound R h2 N k U hU K _
  (2^+(k+n).+1*L^+n*B*c)).
  by apply:mulr_ge0=>//;apply:mulr_ge0=>//;apply:mulr_ge0;exact:exprn_ge0.
exact:(map_slice_smooth_functional_flat_bound hFlat hTF hPhi hB hc).
Qed.

(** Source for [map_slice_smooth_flat_difference]: F_K(T restricted
    g^# phi - S restricted g^# phi) <= 2^(m+1) L^n M(phi) F_K(T - S)
    for T, S in F_(m,K)(U), the smooth form of the estimate of Federer
    4.3.1, p. 436, used for T - P at the top of p. 437.  Supporting
    lemma. *)
Lemma map_slice_smooth_flat_difference (T S:C (k+n)) (hTK:FlatK (k+n) T)
    (hSK:FlatK (k+n) S) (hT:flat (k+n) T) (hS:flat (k+n) S) (phi:Y->A)
    (B c:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  FK (k+n) (T-S)=c%:E->
  (FK k (Sg T hT phi-Sg S hS phi)<=(2^+(k+n).+1*L^+n*B*c)%:E)%E.
Proof.
move=>hPhi hB hc.
have hDK:FlatK (k+n) (T-S).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) T S hTK hSK).
have hDF:flat (k+n) (T-S):=ex_intro _ K hDK.
have hSum:flat (k+n) ((-1)*:S+T) by rewrite scaleN1r addrC.
have hEq:Sg T hT phi-Sg S hS phi=Sg (T-S) hDF phi.
  have h:=@map_slice_form_contraction_linear_current R h2 N n k U hU g
    hGLocal (-1) S T hS hT hSum phi hPhi.
  have->:Sg T hT phi-Sg S hS phi=(-1)*:Sg S hS phi+Sg T hT phi.
    by rewrite scaleN1r addrC.
  rewrite -h.
  apply:(@current_values_extensional R h2 N k U hU)=>psi.
  rewrite !(@map_slice_form_contraction_value R h2 N n k U hU g hGLocal _ _
    phi hPhi).
  apply:(@map_slice_functional_current_independent R h2 N n k U hU g
    hGLocal).
  by rewrite scaleN1r addrC.
rewrite hEq.
exact:(map_slice_smooth_flat_estimate hDK hDF hPhi hB hc).
Qed.
End MapSliceSmoothFlat.
