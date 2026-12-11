(** Federer (1969), 4.3.1, p. 436, bottom: for normal T,
      M[g#(T restricted psi) - f#(T restricted psi)] <=
        ||boundary(T restricted psi)||(|g - f| sigma^(n-1))
        <= 2^m F_K(psi) [||T|| + ||boundary T||](|g - f| sigma^(n-1))
    whenever psi in D^(m-n)(U), "hence
      F_K(T restricted g^# phi - T restricted f^# phi) <=
        2^m M(phi) [||T|| + ||boundary T||](|g - f| sigma^(n-1))".
    We write n = j + 1 and m = k + n; T is normal with spt T in K
    (T in N_(m,K)(U)), and sigma is a continuous function on U with
    ||Df(x)|| <= sigma(x) and ||Dg(x)|| <= sigma(x) for L^N almost all
    x in U (4.1.14, p. 371).  The estimate follows from
    [map_slice_functional_homotopy_bound] (MapSliceHomotopy.v), the
    inequality of MapSliceBoundaryVariation.v and 4.1.12, p. 367. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormClassOneUP InnerNorm
  HilbertFormCompactness RealMetricBackground NormMetricContinuity
  NormClassZeroTopology NormScalarClassZeroTopology NormClassZeroArithmetic
  OpenLocalLipschitzCompact
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms LipschitzUP
  CurrentCoefficientNorms SmoothCompactSet
  SmoothTestSpaces CurrentDomain CurrentSpaces CurrentContraction
  CurrentBoundary CurrentDegreeTransport CurrentMassUP CurrentMassSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  NormalCurrentsUP NormalCurrentSmoothContraction
  SummableRealFunctionUP MeasureUP MeasureIntegralBounds
  MeasureNonnegativeLowerIntegral FlatCurrentsUP CurrentFlatNorm
  CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzAffineChainSealed
  CurrentCompactMajorantApproximationUP CurrentAEMajorantLaws
  CurrentRadonSupport CurrentMassRepresentation MeasureCharacteristicIntegral
  CharacteristicFunctionUP MeasureSplit SummableRealArithmetic
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralUniqueness
  PartialFunctionBasic CurrentBoundarySupport CurrentEvaluation
  MapSliceTopAction MapSliceImage MapSliceMassBound MapSliceCurrent
  MapSliceHomotopy MapSliceBoundaryVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceHomotopyFlat.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N j k:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R N U).
Variables f g:X->Y.
Hypothesis hFLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Hypothesis hGLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U g.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation normal d:=(@is_normal_current R h2 N U hU d).
Local Notation Tr a b e:=(@current_degree_transport R h2 N U hU a b e).
Local Notation mu d V hV:=(@NormalisedCurrent.measure R h2 N d U hU V hV).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation Flat K:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation Sg T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU g hGLocal T hT phi).
Local Notation Sf T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hFLocal T hT phi).

Variable sigma:X->R^o.
Hypothesis hSigma:norm_class_zero NX (fun t:R^o=>`|t|) U sigma.
Hypothesis hFMajorant:@is_current_ae_differential_majorant R N n U f sigma.
Hypothesis hGMajorant:@is_current_ae_differential_majorant R N n U g sigma.

(** Source for [map_slice_sigma_nonnegative]: sigma "as in 4.1.14",
    p. 371, is nonnegative on U, since it majorises ||Df|| almost
    everywhere and is continuous; used in Federer 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_sigma_nonnegative x:U x->0<=sigma x.
Proof.
exact:(@current_ae_differential_majorant_nonnegative R N n U f sigma hSigma
  hFMajorant x).
Qed.
Local Notation wfun:=(fun x:UT=>
  (NY (g (set_val x)-f (set_val x))*(sigma (set_val x))^+j)%R).
Local Notation weight:=(real_total_integrand wfun).

(** Source for [federer_4_3_1_homotopy_mass_normal]: "if ... T is
    normal, then ... M[g#(T restricted psi) - f#(T restricted psi)] <=
    ||boundary(T restricted psi)||(|g - f| sigma^(n-1))", Federer
    4.3.1, p. 436.  Direct formalisation with the book's hypothesis
    "T is normal"; the flat witness hT only names the images. *)
Theorem federer_4_3_1_homotopy_mass_normal (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):
  normal (k+n) T->
  rep j (bd j (contract psi T)) /\
  forall hRep:rep j (bd j (contract psi T)),
    (@CurrentMass.value R h2 n (1+j) Full hFull
      (@map_slice_image R h2 N n k U hU g hGLocal T hT psi-
       @map_slice_image R h2 N n k U hU f hFLocal T hT psi)<=
     measure_lower_integral (mu j _ hRep) weight)%E.
Proof.
move=>hN.
exact:(federer_4_3_1_homotopy_mass hFLocal hGLocal hSigma hFMajorant
  hGMajorant hT (federer_4_3_1_boundary_contraction_finite_mass psi hN)).
Qed.

(** Source for [map_slice_homotopy_weight_continuous]: the weight
    |g - f| sigma^(n-1) of Federer 4.3.1, p. 436, is a nonnegative
    continuous function on U, since f and g are locally Lipschitzian
    and sigma is continuous and nonnegative (4.1.14, p. 371).
    Supporting lemma. *)
Lemma map_slice_homotopy_weight_continuous:
  continuous (wfun:UT->R^o) /\ forall x,0<=wfun x.
Proof.
have hFC:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU
  hFLocal.
have hGC:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U g hU
  hGLocal.
have hD:=norm_class_zero_subtract hNY hGC hFC.
have hDc:=@norm_class_zero_restriction_continuous R X Y NX NY hNX hNY U _ hD.
have hNc:=@real_norm_metric_norm_continuous R _ _ hNY.
have hSc:=@norm_class_zero_scalar_restriction_continuous R X NX hNX U sigma
  hSigma.
have hPow i:continuous (fun x:UT=>(sigma (set_val x))^+i:R^o).
  elim:i=>[|i IH] x;first exact:cst_continuous.
  have->:(fun x:UT=>(sigma (set_val x))^+i.+1:R^o)=
      (fun x=>sigma (set_val x)*(sigma (set_val x))^+i).
    by apply/funext=>y;rewrite exprS.
  exact:continuousM (hSc x) (IH x).
split.
  move=>x;apply:continuousM (hPow j x).
  exact:(continuous_comp (hDc x) (hNc _)).
move=>x;apply:mulr_ge0;first exact:(real_seminorm_nonnegative hNY.1).
exact:exprn_ge0 (map_slice_sigma_nonnegative (set_valP x)).
Qed.

(** Source for [federer_4_3_1_homotopy_flat_bound]: "hence
    F_K(T restricted g^# phi - T restricted f^# phi) <= 2^m M(phi)
    [||T|| + ||boundary T||](|g - f| sigma^(n-1))", Federer 4.3.1,
    p. 436.  Direct formalisation for T in N_(m,K)(U), with M(phi)
    any bound B of ||phi(y)|| and a any real upper bound of
    [||T|| + ||boundary T||](|g - f| sigma^(n-1)). *)
Theorem federer_4_3_1_homotopy_flat_bound (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (B a:R):
  @normal_currents_supported_in R h2 N U hU (k+n) K T->
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  (forall (hTr:rep (k+n) T)
      (hdT:rep (k+j) (bd (k+j) (Tr _ _ (addnS k j) T))),
    (measure_lower_integral (mu (k+n) T hTr) weight+
     measure_lower_integral (mu (k+j) _ hdT) weight<=a%:E)%E)->
  (@current_flat_norm R h2 N k U hU K (Sg T hT phi-Sf T hT phi)<=
    (2^+(k+n)*B*a)%:E)%E.
Proof.
move=>hNK hPhi hB hA.
have[hN hK]:=hNK.
have[hWc hW0]:=map_slice_homotopy_weight_continuous.
have hTr:rep (k+n) T:=hN.1.1.
have hdT:rep (k+j) (bd (k+j) (Tr _ _ (addnS k j) T)):=
  (@locally_normal_current_degree_transport R h2 N U hU _ _ (addnS k j) T
    hN.1).2.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hI0 d (V:C d) (hV:rep d V):(0<=measure_lower_integral (mu d V hV)
    weight)%E.
  have hm:=distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 N d U hU V hV)).
  exact:(measure_lower_integral_nonnegative hm
    (map_slice_real_nonnegative_locus hm hW0)).
have ha0:0<=a.
  by rewrite -lee_fin;apply:le_trans (hA hTr hdT);exact:adde_ge0.
rewrite /current_flat_norm.
apply:(@current_flat_dual_upper_from_bound R h2 N k U hU K _
  (2^+(k+n)*B*a)).
  by apply:mulr_ge0;[apply:mulr_ge0;[exact:exprn_ge0|]|].
move=>psi.
rewrite -scaleN1r linearD linearZ hom_addE hom_scaleE.
rewrite (@map_slice_form_contraction_value R h2 N n k U hU g hGLocal T hT
  phi hPhi psi).
rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hFLocal T hT
  phi hPhi psi) scaleN1r.
have hFin:=federer_4_3_1_boundary_contraction_finite_mass psi hN.
have hF0:0<=Flat K psi.
  exact:(real_seminorm_nonnegative
    (@current_flat_test_is_seminorm R h2 N k U hU K) psi).
apply:le_trans (map_slice_functional_homotopy_bound hFLocal hGLocal hSigma
  hFMajorant hGMajorant hT hPhi hB hFin (a:=2^+(k+n)*Flat K psi*a) _) _.
  move=>hRep.
  apply:le_trans (federer_4_3_1_boundary_contraction_variation hNK hWc
    hW0 hRep hTr hdT) _.
  rewrite [X in (_<=X)%E]EFinM;apply:lee_wpmul2l;last exact:hA.
  by rewrite lee_fin;apply:mulr_ge0;[exact:exprn_ge0|].
suff->:B*(2^+(k+n)*Flat K psi*a)= 2^+(k+n)*B*a*Flat K psi by [].
by rewrite !mulrA [B*_]mulrC -!mulrA [Flat K psi*a]mulrC.
Qed.

(** Source for [federer_4_3_1_homotopy_flat_estimate]: "F_K(T
    restricted g^# phi - T restricted f^# phi) <= 2^m M(phi) [||T|| +
    ||boundary T||](|g - f| sigma^(n-1))", Federer 4.3.1, p. 436.
    Direct formalisation in [0, infinity] for T in N_(m,K)(U), with
    M(phi) replaced by any positive bound B of ||phi(y)||. *)
Theorem federer_4_3_1_homotopy_flat_estimate (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (B:R):
  @normal_currents_supported_in R h2 N U hU (k+n) K T->
  is_map_slice_bounded_baire_form h2 phi->0<B->(forall y,AN (phi y)<=B)->
  forall (hTr:rep (k+n) T)
    (hdT:rep (k+j) (bd (k+j) (Tr _ _ (addnS k j) T))),
  (@current_flat_norm R h2 N k U hU K (Sg T hT phi-Sf T hT phi)<=
    (2^+(k+n)*B)%:E*(measure_lower_integral (mu (k+n) T hTr) weight+
     measure_lower_integral (mu (k+j) _ hdT) weight))%E.
Proof.
move=>hNK hPhi hB0 hB hTr hdT.
have[_ hW0]:=map_slice_homotopy_weight_continuous.
set I:=(measure_lower_integral _ _+measure_lower_integral _ _)%E.
have hI0:(0<=I)%E.
  have hI0 d (V:C d) (hV:rep d V):(0<=measure_lower_integral (mu d V hV)
      weight)%E.
    have hm:=distribution_representation_measure
      (normalised_distribution_representation_laws
        (@NormalisedCurrent.laws R h2 N d U hU V hV)).
    exact:(measure_lower_integral_nonnegative hm
      (map_slice_real_nonnegative_locus hm hW0)).
  exact:adde_ge0.
have hc:0<2^+(k+n)*B by apply:mulr_gt0;[exact:exprn_gt0|].
have[hIy|hIy]:=eqVneq I +oo%E.
  by rewrite hIy gt0_muley ?lee_fin ?leey.
have hfin:I \is a fin_num by rewrite ge0_fin_numE// ltey.
rewrite -(fineK hfin) -EFinM.
apply:(federer_4_3_1_homotopy_flat_bound hT hNK hPhi hB)=>hTr' hdT'.
rewrite (Prop_irrelevance hTr' hTr) (Prop_irrelevance hdT' hdT).
by rewrite fineK.
Qed.
(** Source for [map_slice_lower_integral_mass_bound]: ||V||(w) <=
    d M(V) whenever w <= d on spt V, the estimate by which
    "[||T|| + ||boundary T||](|g - f| sigma^(n-1))" tends to 0 in
    Federer 4.3.1, p. 437.  Supporting lemma (2.4.2, p. 81). *)
Lemma map_slice_lower_integral_mass_bound d (V:C d) (hV:rep d V)
    (w:UT->R) (c mV:R):
  @CurrentMass.value R h2 N d U hU V=mV%:E->
  (forall x:UT,@current_support R h2 N U hU d V (set_val x)->w x<=c)->
  (measure_lower_integral (mu d V hV) (real_total_integrand w)<=
    (c*mV)%:E)%E.
Proof.
move=>hMass hw.
pose nu:=mu d V hV.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N d U hU V hV)).
have hTotal:nu setT=mV%:E.
  by rewrite /nu -(@current_represented_mass_total R h2 N d U hU V hV).
have hChar:is_characteristic_function (@setT UT) (fun _:UT=>(1:R)).
  by constructor=>[x _ //|x hx];exfalso;exact:hx I.
have hOne:=@measure_characteristic_integral R UT nu hm setT
  (fun _=>1) hChar (measure_measurable_whole hm).
rewrite hTotal in hOne.
have hC:=@real_total_integral_scale R UT nu hm (fun _=>1) mV c hOne.
rewrite mulr1 in hC.
have->:(c*mV)%:E=measure_lower_integral nu
    (real_total_integrand (fun _:UT=>c)).
  exact:(measure_lower_integral_unique hC.2.2
    (measure_lower_integral_specification _ _)).
apply:(measure_lower_integral_monotone hm).
have hSupp:measure_almost_everywhere nu
    [set x:UT|@current_support R h2 N U hU d V (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N d U hU V hV).
apply:(measure_almost_everywhere_mono hm _ hSupp)=>x hx.
exists (w x)%:E,c%:E.
split;first by rewrite real_total_integrand_graph.
split;first by rewrite real_total_integrand_graph.
by rewrite lee_fin;exact:hw.
Qed.

(** Source for [map_slice_homotopy_flat_sup_bound]: if |g - f| <= e
    and sigma <= c on K, then F_K(T restricted g^# phi - T restricted
    f^# phi) <= 2^m M(phi) e c^(n-1) [M(T) + M(boundary T)], the form
    of the estimate of Federer 4.3.1, p. 436, used for the limit at
    the top of p. 437.  Supporting lemma for T in N_(m,K)(U). *)
Lemma map_slice_homotopy_flat_sup_bound (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (B e c mT mdT:R):
  @normal_currents_supported_in R h2 N U hU (k+n) K T->
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  (forall x,smooth_compact_carrier K x->NY (g x-f x)<=e)->
  (forall x,smooth_compact_carrier K x->sigma x<=c)->
  @CurrentMass.value R h2 N (k+n) U hU T=mT%:E->
  @CurrentMass.value R h2 N (k+j) U hU
    (bd (k+j) (Tr _ _ (addnS k j) T))=mdT%:E->
  (@current_flat_norm R h2 N k U hU K (Sg T hT phi-Sf T hT phi)<=
    (2^+(k+n)*B*(e*c^+j*(mT+mdT)))%:E)%E.
Proof.
move=>hNK hPhi hB he hc hmT hmdT.
have[hN hK]:=hNK.
have hW x:smooth_compact_carrier K (set_val x)->wfun x<=e*c^+j.
  move=>hx;apply:ler_pM.
  - exact:(real_seminorm_nonnegative hNY.1).
  - exact:exprn_ge0 (map_slice_sigma_nonnegative (set_valP x)).
  - exact:he.
  - apply:lerXn2r;last exact:hc.
      by rewrite nnegrE;exact:(map_slice_sigma_nonnegative (set_valP x)).
    rewrite nnegrE;apply:le_trans (map_slice_sigma_nonnegative (set_valP x))
      (hc _ hx).
apply:(federer_4_3_1_homotopy_flat_bound hT hNK hPhi hB)=>hTr hdT.
rewrite mulrDr EFinD;apply:leeD.
  apply:(map_slice_lower_integral_mass_bound hTr hmT)=>x hx.
  exact:hW (hK _ hx).
apply:(map_slice_lower_integral_mass_bound hdT hmdT)=>x hx.
apply:hW;apply:hK.
rewrite -(map_slice_transport_support (addnS k j)).
exact:(current_boundary_support_subset hx).
Qed.
End MapSliceHomotopyFlat.
