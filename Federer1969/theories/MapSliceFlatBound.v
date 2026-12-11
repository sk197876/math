(** Federer (1969), 4.3.1, p. 436: the flat estimate

      F_K(T restricted f^# phi) <= Lip(f|K)^n F_K(T) M(phi)

    for T in F_(m,K)(U).  Federer chooses S in F_(m+1,K)(U) with
    M(T - dS) + M(S) = F_K(T) (4.1.24) and writes
    T restricted f^# phi = (T - dS) restricted f^# phi
      + (-1)^n d(S restricted f^# phi).
    In functional form: [T restricted f^# phi](psi) =
    [(T - dS) restricted f^# phi](psi) + (-1)^n [S restricted f^# phi](d psi),
    and the estimate of MapSliceMassBound.v bounds both terms.  Here
    M(phi) is any real bound B of ||phi(y)|| for y in R^n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP SmoothTestSpaces
  CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentRadonSupport
  CurrentBoundary CurrentTestExteriorDerivative FlatCurrentsUP
  FlatCurrentBoundary
  FlatCurrentFinite CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  CurrentFlatMinimum FlatCurrentAttainedFlatFilling
  ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureSplit MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic MeasureIntegralComparison
  MeasureCharacteristicIntegral CharacteristicFunctionUP
  PartialExtendedOrderLoci AlternatingForms MapSliceTopAction MapSliceImage
  MapSliceMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceFunctionalTransport.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation A:=(A_m Y R^o n).
Local Notation Fn T hT:=
  (@map_slice_functional R h2 N n k U hU f hLocal T hT).

(** Source for [map_slice_functional_current_independent]: the value
    [T restricted f^# phi](psi) depends only on T, Federer 4.3.1,
    p. 435.  Supporting lemma: the flatness proof is irrelevant. *)
Lemma map_slice_functional_current_independent (T S:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T)
    (hS:@is_flat_current R h2 N (k+n) U hU S) (phi:Y->A) (psi:DT k):
  T=S->Fn T hT phi psi=Fn S hS phi psi.
Proof.
move=>hTS;subst S.
by rewrite /map_slice_functional (@map_slice_image_proof_independent R h2 N n
  k U hU f hLocal T hT hS psi).
Qed.
End MapSliceFunctionalTransport.

Section MapSliceMassValueBound.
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
Local Notation UT:=(current_domain R N U).
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation ZK:=(A_m X R^o k).
Local Notation ZN:=(@current_form_comass R h2 N k).
Local Notation hZN:=(@current_form_comass_real_norm R h2 N k).
Local Notation E:=(@current_smooth_space R h2 N U hU k).
Local Notation ev:=(@current_smooth_value R h2 N U hU k).
Local Notation hE:=(@current_smooth_space_laws R h2 N U hU k).
Local Notation Dk:=(@current_smooth_derivatives R h2 N U hU k).
Local Notation hD:=(@current_smooth_derivative_laws R h2 N U hU k).
Local Notation nu:=(smooth_function_derivative_seminorm hD).
Local Notation inc:=(smooth_test_inclusion hE).

(** Source for [map_slice_test_value_bound]: ||psi(x)|| <= sup
    {||psi(z)|| : z in K} for x in K, the bound used with
    "||T restricted f^# phi|| <= Lip(f|K)^n ||T|| restricted
    (||phi|| o f)" in Federer 4.3.1, p. 436, and in 4.1.12, p. 367.
    Supporting lemma. *)
Lemma map_slice_test_value_bound (chi:@current_test_space R h2 N U hU k)
    (x:UT):
  smooth_compact_carrier K (set_val x)->
  ZN (@current_test_value R h2 N U hU k chi (set_val x))<=nu K 0%N (inc chi).
Proof.
move=>hx.
have h:=@smooth_derivative_seminorm_bound R X ZK NX ZN hNX hZN U E Dk K 0%N
  (nu K 0%N) (smooth_function_derivative_seminorm_laws hD K 0%N)
  (inc chi) 0%N (leqnn 0%N) (set_val x) hx.
rewrite (@smooth_derivative_zero_norm R X ZK NX ZN hNX hZN U E ev Dk hD
  (inc chi) (set_val x) (set_valP x)) in h.
exact:h.
Qed.

(** Source for [map_slice_functional_mass_value_bound]: for T in
    F_(m,K)(U) with M(T) < infinity, ||phi|| <= B and psi in
    D^(m-n)(U), |[T restricted f^# phi](psi)| <= Lip(f|K)^n B
    sup_K ||psi|| M(T), Federer 4.3.1, p. 436, the estimate used for
    M[(T - dS) restricted f^# phi] and M(S restricted f^# phi).
    Supporting lemma. *)
Theorem map_slice_functional_mass_value_bound
    (T:@current_space R h2 N U hU (k+n))
    (hFlat:@is_flat_current_supported_in R h2 N (k+n) U hU K T)
    (massT:R) (hMass:@CurrentMass.value R h2 N (k+n) U hU T=massT%:E)
    (hTF:@is_flat_current R h2 N (k+n) U hU T)
    (phi:Y->A) (B:R) (chi:@current_test_space R h2 N U hU k):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  `|@map_slice_functional R h2 N n k U hU f hLocal T hTF phi chi|<=
    L^+n*B*nu K 0%N (inc chi)*massT.
Proof.
move=>hPhi hB.
have hFinite:(@CurrentMass.value R h2 N (k+n) U hU T< +oo)%E.
  by rewrite hMass;exact:ltry.
have hT:=@current_finite_mass_representation R h2 N (k+n) U hU T hFinite.
have[a [hI hA]]:=@map_slice_functional_variation R h2 N n k U hU f hLocal K
  T hT hFlat hFinite chi L hLeast phi hPhi.
rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
  T T hTF (ex_intro _ K hFlat) phi chi (erefl T)).
rewrite -lee_fin;apply:(le_trans hA).
pose mu:=@NormalisedCurrent.measure R h2 N (k+n) U hU T hT.
have hRep:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws hRep).
have hTotal:mu setT=massT%:E.
  by rewrite /mu -(@current_represented_mass_total R h2 N (k+n) U hU T hT).
have hChar:is_characteristic_function (@setT UT) (fun _:UT=>(1:R)).
  by constructor=>[x _ //|x hx];exfalso;exact:hx I.
have hOne:=@measure_characteristic_integral R UT mu hm setT
  (fun _=>1) hChar (measure_measurable_whole hm).
rewrite hTotal in hOne.
pose c:=L^+n*B*nu K 0%N (inc chi).
have hC:=@real_total_integral_scale R UT mu hm (fun _=>1) massT c hOne.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hSupport:=@flat_current_supported_support R h2 N (k+n) U hU K T hFlat.
have hAlmost:measure_almost_everywhere mu
    [set x:UT|@current_support R h2 N U hU (k+n) T (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N (k+n) U hU T hT).
have hLe:=@measure_integral_monotone R UT mu hm _ _ _ _ hI hC.
apply:hLe.
apply:(measure_almost_everywhere_mono hm _ hAlmost)=>x hx.
exists (AN (phi (f (set_val x)))*(L^+n*ZN
  (@current_test_value R h2 N U hU k chi (set_val x))))%:E,(c*1)%:E.
split;first exact/real_total_integrand_graph.
split;first exact/real_total_integrand_graph.
rewrite lee_fin.
have hle:AN (phi (f (set_val x)))*(L^+n*ZN
    (@current_test_value R h2 N U hU k chi (set_val x)))<=
    B*(L^+n*nu K 0%N (inc chi)).
  apply:ler_pM.
  - exact:(real_seminorm_nonnegative
      (@current_form_comass_real_norm R h2 n n).1).
  - apply:mulr_ge0;first exact:exprn_ge0.
    exact:(real_seminorm_nonnegative hZN.1).
  - exact:hB.
  - apply:ler_wpM2l;first exact:exprn_ge0.
    exact:(map_slice_test_value_bound chi (hSupport _ hx)).
apply:(le_trans hle).
by rewrite /c mulr1 mulrA (mulrC B).
Qed.
End MapSliceMassValueBound.

Section MapSliceFlatFunctionalBound.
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
Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation dT:=(@current_test_exterior_derivative R h2 N k U hU).

(** Source for [map_slice_functional_flat_bound]: "For any T in
    F_(m,K)(U) we recall the last paragraph of 4.1.24 to choose S in
    F_(m+1,K)(U) with M(T - dS) + M(S) = F_K(T) < infinity, and infer
    T restricted f^# phi = (T - dS) restricted f^# phi +
    (-1)^n d(S restricted f^# phi), hence F_K(T restricted f^# phi) <=
    ... <= Lip(f|K)^n F_K(T) M(phi)", Federer 4.3.1, p. 436.  The
    functional form: |[T restricted f^# phi](psi)| <= Lip(f|K)^n B
    F_K(T) F_K(psi) whenever ||phi(y)|| <= B for all y. *)
Theorem map_slice_functional_flat_bound (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hTF:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (B c:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  @current_flat_norm R h2 N (k+n) U hU K T=c%:E->
  forall psi:DT k,`|Fn k T hTF phi psi|<=L^+n*B*c*Flat psi.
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
have hR:@is_flat_current R h2 N (k+n) U hU (T-bd (k+n) S):=ex_intro _ K hRF.
have hBd:@is_flat_current R h2 N (k+n) U hU (bd (k+n) S):=ex_intro _ K hBdF.
have hS:@is_flat_current R h2 N (k.+1+n) U hU S:=ex_intro _ K hSF.
have hSum:@is_flat_current R h2 N (k+n) U hU (1*:(T-bd (k+n) S)+bd (k+n) S).
  by rewrite scale1r subrK.
have hDecomp:Fn k T hTF phi psi=
    Fn k (T-bd (k+n) S) hR phi psi+Fn k (bd (k+n) S) hBd phi psi.
  rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
    T (1*:(T-bd (k+n) S)+bd (k+n) S) hTF hSum phi psi);last first.
    by rewrite scale1r subrK.
  by rewrite (@map_slice_functional_linear_current R h2 N n k U hU f hLocal
    1 _ _ hR hBd hSum phi psi hPhi) mul1r.
have hBoundary:=@map_slice_functional_boundary R h2 N n k U hU f hLocal S hS
  phi psi.
have hBdEq:Fn k (bd (k+n) S) hBd phi psi=
    (-1)^+n*Fn k.+1 S hS phi (dT psi).
  rewrite hBoundary mulrA -exprMn mulrNN mulr1 expr1n mul1r.
  exact:(@map_slice_functional_current_independent R h2 N n k U hU f hLocal
    _ _ hBd _ phi psi (erefl _)).
have hFirst:nu k K 0%N (inc k psi)<=Flat psi.
  by rewrite /current_flat_test_seminorm current_flat_form_seminorm_formula
    le_max lexx.
have hSecond:nu k.+1 K 0%N (inc k.+1 (dT psi))<=Flat psi.
  by rewrite current_test_exterior_derivative_inclusion
    /current_flat_test_seminorm current_flat_form_seminorm_formula le_max
    lexx orbT.
have hTR:=@map_slice_functional_mass_value_bound R h2 N n k U hU f hLocal K L
  hLeast (T-bd (k+n) S) hRF a hA hR phi B psi hPhi hB.
have hTS:=@map_slice_functional_mass_value_bound R h2 N n k.+1 U hU f hLocal K
  L hLeast S hSF b hBm hS phi B (dT psi) hPhi hB.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hLB:0<=L^+n*B by apply:mulr_ge0;[exact:exprn_ge0|exact:hB0].
rewrite hDecomp hBdEq hcab.
apply:(le_trans (ler_normD _ _)).
rewrite mulrDr mulrDl;apply:lerD.
- apply:(le_trans hTR).
  rewrite -[_*a*_]mulrA [a*_]mulrC mulrA.
  by apply:ler_wpM2r=>//;apply:ler_wpM2l.
- rewrite normrM normrX normrN1 expr1n mul1r.
  apply:(le_trans hTS).
  rewrite -[_*b*_]mulrA [b*_]mulrC mulrA.
  by apply:ler_wpM2r=>//;apply:ler_wpM2l.
Qed.
End MapSliceFlatFunctionalBound.
