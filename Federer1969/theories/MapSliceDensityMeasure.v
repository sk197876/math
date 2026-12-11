(** Federer (1969), 4.3.1, p. 437: the measure mu = f#(||T - dS|| +
    ||S||) and the estimate

      F_K(T restricted f^# [B(y,rho) ^ Omega]) <= Lip(f|K)^n mu B(y,rho).

    "Choosing S as in the preceding paragraph and taking mu = f#(||T -
    dS|| + ||S||), we also see from 2.9.7 that integral Theta^n(mu,y)
    dL^n y <= mu(R^n) = M(T - dS) + M(S) = F_K(T)."  Here S is a flat
    filling of 4.1.24, p. 382, with M(T - dS) + M(S) = F_K(T).  This file
    defines mu as the sum of the images of the two variation measures,
    proves that it is a finite Borel regular measure (so that 2.9.5 and
    2.9.7 apply), and proves the displayed estimate in its dual form
    |[T restricted f^# [B(y,rho) ^ Omega]](psi)| <= Lip(f|K)^n
    mu B(y,rho) F_K(psi), by the method of p. 436. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassZeroTopology OpenLocalLipschitzCompact InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP SmoothCompactSet SmoothFunctionTopology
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
  PartialExtendedOrderLoci AlternatingForms RadonMeasureUP
  BorelRegularMeasureUP TopologicalBorel MetricClosedBalls IsotropyGroupTopology
  MeasurePushforward MeasureBinaryAddition BorelRegularMeasureAddition
  CompactSupportedPushforwardRegularity MeasureDerivationContext
  MetricSubsetBackground RadonBorelRegularity
  MapSliceTopAction MapSliceImage MapSliceMassBound MapSliceFlatBound
  MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceDensityMeasure.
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
Local Notation UT:=(current_domain R N U).
Local Notation UM:=(metric_subset (U:set XT)).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation var d P hP:=(@NormalisedCurrent.measure R h2 N d U hU P hP).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation dT:=(@current_test_exterior_derivative R h2 N k U hU).
Local Notation ZN:=(@current_form_comass R h2 N k).
Local Notation hZN:=(@current_form_comass_real_norm R h2 N k).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation fT:=(fun x:UT=>(f (set_val x):YT)).
Local Notation phi y r:=(@map_slice_ball_form R h2 n y r).

(** Source for [map_slice_domain_map_continuous]: f is continuous on
    U, so f restricted to U is a continuous map from U into R^n,
    Federer 4.3.1, p. 437, as used for mu = f#(||T - dS|| + ||S||).
    Supporting lemma. *)
Lemma map_slice_domain_map_continuous:continuous fT.
Proof.
have hF:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU
  hLocal.
move=>x;apply:(@continuous_comp UT XT YT set_val f x).
- exact:(@set_type_val_continuous XT U x).
- exact:(@norm_class_zero_continuous_at R X Y NX NY hNX hNY U f (set_val x)
    hF (set_valP x)).
Qed.

(** Source for [map_slice_variation_borel_measurable]: Borel subsets of
    U are ||P|| measurable, Federer 4.1.7, p. 358, with 2.2.14,
    p. 70, as used for f#||P|| in 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_variation_borel_measurable d (P:C d) (hP:rep d P)
    (G:set UT):borel_set G->measure_measurable (var d P hP) G.
Proof.
move=>hG.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU P hP).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
exact:(@borel_regular_borel_measurable R UT _ hm (radon_borel_regular hm hr)
  G hG).
Qed.

(** Source for [map_slice_ball_preimage_measurable]: f^-1 B(y,rho) is
    ||P|| measurable, Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_ball_preimage_measurable d (P:C d) (hP:rep d P) (y:Y)
    (r:R):measure_measurable (var d P hP) (fT @^-1` ball y r).
Proof.
apply:map_slice_variation_borel_measurable;apply:closed_borel_set.
apply:(preimage_closed _ (@metric_closed_ball_closed R [the metricType R of YT]
  y r))=>x _.
exact:map_slice_domain_map_continuous.
Qed.

(** Source for [map_slice_functional_ball_value_bound]: for M(P) <
    infinity, |[P restricted f^# [B(y,rho) ^ Omega]](chi)| <=
    Lip(f|K)^n sup_K ||chi|| ||P||(f^-1 B(y,rho)), Federer 4.3.1,
    p. 437, from the measure estimate of p. 436 with ||B(y,rho) ^
    Omega|| <= the characteristic function of B(y,rho).  Supporting
    lemma. *)
Theorem map_slice_functional_ball_value_bound (P:C (k+n))
    (hFlat:FlatK (k+n) P) (hFin:(M (k+n) P< +oo)%E) (hP:rep (k+n) P)
    (hTF:@is_flat_current R h2 N (k+n) U hU P) (y:Y) (r:R) (chi:DT k):
  `|Fn k P hTF (phi y r) chi|<=
    L^+n*nu k K 0%N (inc k chi)*fine (var (k+n) P hP (fT @^-1` ball y r)).
Proof.
have[a [hI hA]]:=@map_slice_functional_variation R h2 N n k U hU f hLocal K
  P hP hFlat hFin chi L hLeast (phi y r) (map_slice_ball_form_baire h2 y r).
rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
  P P hTF (ex_intro _ K hFlat) (phi y r) chi (erefl P)).
rewrite -lee_fin;apply:(le_trans hA).
pose mu:=var (k+n) P hP.
have hRep:=@NormalisedCurrent.laws R h2 N (k+n) U hU P hP.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws hRep).
pose G:=fT @^-1` ball y r.
have hG:measure_measurable mu G:=map_slice_ball_preimage_measurable hP y r.
have hGfin:mu G=(fine (mu G))%:E.
  rewrite fineK// ge0_fin_numE;last exact:(measure_nonnegative hm).
  apply:(le_lt_trans (@measure_mono R UT mu hm G setT (@subsetT _ _))).
  by rewrite /mu -(@current_represented_mass_total R h2 N (k+n) U hU P hP).
pose s:=fun x:UT=>(if pselect (G x) then 1 else 0:R).
have hChar:is_characteristic_function G s.
  by constructor=>x hx;rewrite /s;case:pselect.
have hOne:=@measure_characteristic_integral R UT mu hm G s hChar hG.
rewrite hGfin in hOne.
pose c:=L^+n*nu k K 0%N (inc k chi).
have hC:=@real_total_integral_scale R UT mu hm s (fine (mu G)) c hOne.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hSupport:=@flat_current_supported_support R h2 N (k+n) U hU K P hFlat.
have hAlmost:measure_almost_everywhere mu
    [set x:UT|@current_support R h2 N U hU (k+n) P (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N (k+n) U hU P hP).
apply:(le_trans (@measure_integral_monotone R UT mu hm _ _ _ _ hI hC _)).
  apply:(measure_almost_everywhere_mono hm _ hAlmost)=>x hx.
  exists (AN (phi y r (f (set_val x)))*(L^+n*ZN
    (@current_test_value R h2 N U hU k chi (set_val x))))%:E,(c*s x)%:E.
  split;first exact/real_total_integrand_graph.
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin /s;case:pselect=>hGx.
  - rewrite mulr1;apply:(le_trans (ler_wpM2r _ (map_slice_ball_form_unit h2
      y r (f (set_val x))))).
      apply:mulr_ge0;first exact:exprn_ge0.
      exact:(real_seminorm_nonnegative hZN.1).
    rewrite mul1r /c;apply:ler_wpM2l;first exact:exprn_ge0.
    exact:(@map_slice_test_value_bound R h2 N k U hU K chi x (hSupport _ hx)).
  - have->:phi y r (f (set_val x))=0.
      by rewrite /map_slice_ball_form;case:pselect.
    by rewrite (real_seminorm_zero (@current_form_comass_real_norm R h2 n n).1)
      mul0r mulr0.
by rewrite lee_fin /c.
Qed.

(** Source for [map_slice_density_measure]: "taking mu = f#(||T - dS||
    + ||S||)", Federer 4.3.1, p. 437.  Definition: for P = T - dS and
    Q = S, mu(A) = ||P||(f^-1 A) + ||Q||(f^-1 A) for A in R^n. *)
Definition map_slice_density_measure (P:C (k+n)) (hP:rep (k+n) P)
    (Q:C (k+n).+1) (hQ:rep (k+n).+1 Q) (B:set YT):(\bar R):=
  (var (k+n) P hP (fT @^-1` B)+var (k+n).+1 Q hQ (fT @^-1` B))%E.

(** Source for [map_slice_density_measure_total]: "mu(R^n) = M(T - dS)
    + M(S)", Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_density_measure_total (P:C (k+n)) (hP:rep (k+n) P)
    (Q:C (k+n).+1) (hQ:rep (k+n).+1 Q):
  map_slice_density_measure hP hQ setT=(M (k+n) P+M (k+n).+1 Q)%E.
Proof.
rewrite /map_slice_density_measure !preimage_setT.
by rewrite -!current_represented_mass_total.
Qed.

(** Source for [map_slice_image_variation_borel_regular]: f#||P|| is a
    Borel regular measure over R^n when spt P is in K and M(P) <
    infinity, Federer 4.3.1, p. 437, by 2.2.17, p. 72 (compact case).
    Supporting lemma. *)
Lemma map_slice_image_variation_borel_regular d (P:C d) (hP:rep d P):
  @current_support R h2 N U hU d P `<=` smooth_compact_carrier K->
  (M d P< +oo)%E->
  is_borel_regular_measure (measure_pushforward fT (var d P hP)).
Proof.
move=>hSupp hFin.
have hRep:=@NormalisedCurrent.laws R h2 N d U hU P hP.
have hBase:=normalised_distribution_representation_laws hRep.
have hm:=distribution_representation_measure hBase.
have hr:=distribution_representation_radon hBase.
pose KU:set UT:=set_val @^-1` smooth_compact_carrier K.
have hK:@compact UT KU.
  exact:(@set_type_compact_preimage XT U (smooth_compact_carrier K)
    (smooth_compact_is_compact K) (smooth_compact_in_domain K)).
apply:(@compact_supported_continuous_pushforward_borel_regular R UM YT
  (var d P hP) hm (radon_borel_regular hm hr) KU fT).
- exact:(@metric_hausdorff R YT).
- exact:hK.
- exact:map_slice_domain_map_continuous.
- by rewrite -(@current_represented_mass_total R h2 N d U hU P hP).
- apply:(@measure_null_subset R UT _ hm _ _ _
    (@current_radon_outside_support_null R h2 N d U hU P hP)).
  move=>x hx hS;apply:hx;exact:hSupp _ hS.
Qed.

(** Source for [map_slice_density_measure_derivation]: mu =
    f#(||T - dS|| + ||S||) is a finite Borel regular measure over R^n,
    so 2.9.5-2.9.7, pp. 154-156, apply to it, Federer 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_density_measure_derivation (P:C (k+n)) (hP:rep (k+n) P)
    (Q:C (k+n).+1) (hQ:rep (k+n).+1 Q):
  @current_support R h2 N U hU (k+n) P `<=` smooth_compact_carrier K->
  @current_support R h2 N U hU (k+n).+1 Q `<=` smooth_compact_carrier K->
  (M (k+n) P< +oo)%E->(M (k+n).+1 Q< +oo)%E->
  @is_derivation_measure R [the metricType R of YT]
    (map_slice_density_measure hP hQ).
Proof.
move=>hSP hSQ hFP hFQ.
have hmP:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n) U hU P hP)).
have hmQ:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n).+1 U hU Q hQ)).
have hPm:=@measure_pushforward_is_measure R UT YT fT _ hmP.
have hQm:=@measure_pushforward_is_measure R UT YT fT _ hmQ.
constructor.
- exact:(measure_binary_addition_is_measure hPm hQm).
- have h:=measure_binary_addition_borel_regular hPm hQm
    (map_slice_image_variation_borel_regular hP hSP hFP)
    (map_slice_image_variation_borel_regular hQ hSQ hFQ).
  exact:h.
- move=>B _.
  apply:(le_lt_trans (@measure_mono R YT _
    (measure_binary_addition_is_measure hPm hQm) B setT (@subsetT _ _))).
  change (map_slice_density_measure hP hQ setT< +oo)%E.
  by rewrite map_slice_density_measure_total lte_add_pinfty.
Qed.
End MapSliceDensityMeasure.
