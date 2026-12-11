(** Federer (1969), 4.3.1, p. 436: the measure estimate
    "If M(T) < infinity we see ... that [T restricted f^# phi](psi) <=
    Lip(f|K)^n ||T||[(||phi|| o f) ||psi||], hence T restricted f^# phi
    in D_(m-n)(U) with M(T restricted f^# phi) < infinity and
    ||T restricted f^# phi|| <= Lip(f|K)^n ||T|| restricted
    (||phi|| o f)."

    The measure Lip(f|K)^n ||T|| restricted (||phi|| o f) is
    [measure_with_density] of ||T|| with the density
    x |-> Lip(f|K)^n ||phi(f(x))||.  It is a Radon measure, because the
    density is a bounded Borel function and ||T|| is a finite Radon
    measure (2.4.10, p. 85, and 2.2.5, p. 61).  The functional estimate
    of p. 436 ([map_slice_functional_variation]) bounds
    [T restricted f^# phi](psi) by the integral of ||psi|| with respect
    to that measure; the criterion of 4.1.7, p. 358, in the form of
    [current_weak_limit_compact_bounds_variation] applied to the
    constant sequence, gives representability and the measure
    inequality on every set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassZeroTopology NormScalarClassZeroTopology NormOpenDomainLaws
  CurrentLipschitzCompactImage NormMetricContinuity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic OpenLocalLipschitzCompact SmoothCompactSet
  RealMetricBackground MetricSubsetBackground CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentDualNorm RealFunctionalNormUP PairingLinear
  CurrentMassSealed CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentCompactMapProper
  CurrentProperSupportDomain FlatCurrentsUP
  CurrentCompactLipschitzPushforwardUP CurrentCompactLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  CurrentContinuousPushforwardWeight ContinuousRadonDensity
  CurrentContraction FlatCurrentSmoothContraction SmoothTestSpaces
  CurrentTopFlatDensity CompactSummableMultivectors
  CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CompactSummableAmbientFieldRepresentative
  CompactSummableFullCurrentAction CompactSummableFieldUP
  CompactSummableFieldSealed CompactSummableFieldLaws CurrentDensityVariation
  CurrentDensityNormMeasurable EuclideanOpenDomainMeasure
  EuclideanFullDomainMeasure EuclideanLebesgueDimensions
  ExtendedRealOrderTopology BaireFunctions BaireBorel TopologicalBorel
  BorelFunctionUP BorelFunctionBasic
  MeasureUP MeasureBasic MeasureDensity MeasurePushforward MeasureAlmostUP
  MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableGraphEquivalence MeasurableRealEmbedding SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialExtendedOrderLoci MeasureIntegralComparison
  RealFiniteDensityIntegral MeasureNonnegativeFiniteIntegral
  BorelDominatedNonnegativeIntegral CountablyMeasurableUP
  CountablyMeasurableFunctions CountablyMeasurableSubsets
  CurrentDomainRadonSigmaFinite RadonWeightedPushforwardIntegral
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDensityAction
  MapSliceTopAction
  MapSliceImage
  MapSliceVariation MapSliceMassBound MapSliceFlatBound MapSliceCurrent
  CurrentWeakSequenceLimit CurrentWeakCompactTestBounds CountableRadonDensity
  SmoothDomainCompactOpenCover NonnegativeDensitySetUpperBound
  RadonCompactScalarIntegral RealIntegralFunctionalUP CompactSupportFunctionUP
  FunctionLatticeUP RealFiniteDensityIntegral MeasureDensity
  MeasureIntegralComparison CurrentRadonSupport CurrentFiniteMassRepresentation
  RadonMeasureUP BorelFunctionBasic FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceMeasureBound.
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
Local Notation UT:=(current_domain R N U).
Local Notation VT:=(current_domain R n Full).
Local Notation UM:=(metric_subset (U:set XT)).
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation fU:=(@current_map_on_domain R N n U Full f hImage).
Variable K:smooth_compact_set hNX U.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_integration_representable_current R h2 N (k+n) U hU T.
Hypothesis hFlat:@is_flat_current_supported_in R h2 N (k+n) U hU K T.
Hypothesis hFinite:(@CurrentMass.value R h2 N (k+n) U hU T< +oo)%E.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Variable phi:Y->A.
Hypothesis hPhi:is_map_slice_bounded_baire_form h2 phi.
Local Notation mu:=(@NormalisedCurrent.measure R h2 N (k+n) U hU T hT).
Local Notation H:=(fun x:UT=>L^+n*AN (phi (f (set_val x)))).
Local Notation nu:=(measure_with_density mu (real_total_integrand H)).
Let hTF:@is_flat_current R h2 N (k+n) U hU T:=ex_intro _ K hFlat.
Local Notation S:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hTF phi).

(** Source for [map_slice_density_laws]: the density
    x |-> Lip(f|K)^n ||phi(f(x))|| of Lip(f|K)^n ||T|| restricted
    (||phi|| o f) is a nonnegative ||T|| measurable function and the
    measure is a Radon measure, Federer 4.3.1, p. 436, by 2.4.10,
    p. 85, and 2.2.5, p. 61.  Supporting lemma. *)
Lemma map_slice_density_laws:
  [/\ is_measure_measurable_function mu (real_total_integrand H),
    forall x,0<=H x, is_measure nu & is_radon_measure nu].
Proof.
have hRep:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
have hBase:=normalised_distribution_representation_laws hRep.
have hmT:=distribution_representation_measure hBase.
have hrT:=distribution_representation_radon hBase.
have hBT:forall B,borel_set B->measure_measurable mu B.
  exact:(borel_regular_borel_measurable hmT (radon_borel_regular hmT hrT)).
have hFClass:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  U f hU hLocal.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hPhiB:=baire_function_borel hPhi.1.
have hNormB:=continuous_borel_function
  (@real_norm_metric_norm_continuous R _ _ hAN).
have hValC:continuous (set_val:VT->YT) by exact:initial_continuous.
have hValB:=continuous_borel_function hValC.
have hFUB:is_borel_function fU.
  exact:(continuous_borel_function
    (@current_map_on_domain_continuous R N n U Full f hImage hFClass)).
pose hphi:=fun v:VT=>AN (phi (set_val v)).
have hphiB:is_borel_function (hphi:VT->real_line_metric R).
  exact:(borel_function_composition (borel_function_composition hValB hPhiB)
    hNormB).
have hScale:continuous (fun t:real_line_metric R=>
    (L^+n*t:real_line_metric R)).
  exact:(@mulrl_continuous R (L^+n)).
have hHB:is_borel_function (H:UT->real_line_metric R).
  exact:(borel_function_composition (borel_function_composition hFUB hphiB)
    (continuous_borel_function hScale)).
have hHM:=map_slice_borel_real_measurable hmT hBT hHB.
have hHPos:forall x,0<=H x.
  move=>x;apply:mulr_ge0;first exact:exprn_ge0.
  exact:(real_seminorm_nonnegative hAN.1 _).
have hHPosAE:=map_slice_real_nonnegative_locus hmT hHPos.
have hNu:=measure_with_density_is_measure hmT hHPosAE.
split=>//.
have[C [W [hC [hW [hWC [hCover hWCover]]]]]]:=
  @smooth_domain_compact_open_cover R X NX hNX N (@coordinate_basis R N)
    (@coordinate_basisP R N) U hU.
apply:(@countable_compact_finite_radon_density R UM mu nu hmT hrT _ C W
  (measure_with_density_laws mu (real_total_integrand H)) hHM hHPosAE _ hC hW
  hWC hCover hWCover)=>Q hQ.
have[B [hB0 hB]]:=hPhi.2.
have hc:0<L^+n*B+1 by apply:ltr_wpDl;[apply:mulr_ge0;[exact:exprn_ge0|]|].
have hRegular:=borel_regular_is_regular hmT (radon_borel_regular hmT hrT).
have hDensity:=real_finite_density_total_laws
  (measure_with_density_laws mu (real_total_integrand H)).
have hUpper:=@nonnegative_density_set_upper_bound R UT mu nu hmT
  (fun x=>(H x)%:E) Q (L^+n*B+1) hRegular hDensity hc.
apply:(le_lt_trans (hUpper _)).
  move=>x _;rewrite lee_fin;apply:(le_trans _ (ler_wpDr ler01 _))=>//.
  by apply:ler_wpM2l;[exact:exprn_ge0|exact:hB].
have hQFin:=radon_compact_finite hrT hQ.
have hQ0:(0<=mu Q)%E:=measure_nonnegative hmT Q.
have hQnum:mu Q \is a fin_num by rewrite ge0_fin_numE.
by rewrite -(fineK hQnum) -EFinM ltry.
Qed.

(** Source for [federer_4_3_1_measure_estimate]: "If M(T) < infinity
    ... hence T restricted f^# phi in D_(m-n)(U) with M(T restricted
    f^# phi) < infinity and ||T restricted f^# phi|| <= Lip(f|K)^n ||T||
    restricted (||phi|| o f)", Federer 4.3.1, p. 436.  Direct
    formalisation for T in F_(m,K)(U) with M(T) < infinity: the
    current is representable by integration and its variation measure
    is at most Lip(f|K)^n ||T|| restricted (||phi|| o f) on every set
    (the constant Lip(f|K)^n is moved into the density). *)
Theorem federer_4_3_1_measure_estimate:
  @is_integration_representable_current R h2 N k U hU S /\
  forall hS:@is_integration_representable_current R h2 N k U hU S,
    forall B,(@NormalisedCurrent.measure R h2 N k U hU S hS B<=nu B)%E.
Proof.
have[hHM hHPos hNu hNuR]:=map_slice_density_laws.
have hRep:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
have hBase:=normalised_distribution_representation_laws hRep.
have hmT:=distribution_representation_measure hBase.
have hrT:=distribution_representation_radon hBase.
have hBT:forall B,borel_set B->measure_measurable mu B.
  exact:(borel_regular_borel_measurable hmT (radon_borel_regular hmT hrT)).
have hHPosAE:=map_slice_real_nonnegative_locus hmT hHPos.
have hWeak:@is_current_weak_sequence_limit R h2 N k U hU (fun _=>S) S.
  by move=>psi e he;exists 0%N=>i _;rewrite subrr normr0.
have hBounds h
    (hH:positive_function_lattice
      (@compactly_supported_continuous_functions R UT) h):
    exists b:nat->R,
      (forall eps:R,0<eps->exists N0:nat,forall i:nat,(N0<=i)%N->
        `|b i-@radon_positive_compact_integral R UT nu hNu hNuR h|<eps) /\
      forall i,forall psi:@current_test_space R h2 N U hU k,
        (forall x,@current_form_comass R h2 N k
          (@current_test_value R h2 N U hU k psi (set_val x))<=h x)->
        @current_value R h2 N U hU k S psi<=b i.
  exists (fun _=>@radon_positive_compact_integral R UT nu hNu hNuR h).
  split;first by move=>e he;exists 0%N=>i _;rewrite subrr normr0.
  move=>_ psi hPsi.
  rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hLocal T hTF
    phi hPhi psi).
  have[a [hI hA]]:=@map_slice_functional_variation R h2 N n k U hU f hLocal
    K T hT hFlat hFinite psi L hLeast phi hPhi.
  apply:(le_trans (ler_norm _));rewrite -lee_fin;apply:(le_trans hA).
  have hFI:=@radon_positive_compact_integral_laws R UT nu hNu hNuR h hH.
  have hhM:=map_slice_borel_real_measurable hmT hBT
    (continuous_borel_function hH.1.1).
  have hFI':=(@real_finite_density_integral_iff R UT mu nu hmT H h
    (measure_with_density_laws mu (real_total_integrand H)) hHM hHPosAE hhM
    _).1 hFI.
  apply:(measure_integral_monotone hmT hI hFI').
  apply:(measure_almost_everywhere_mono hmT _
    (measure_almost_everywhere_true hmT))=>x _.
  exists (AN (phi (f (set_val x)))*(L^+n*@current_form_comass R h2 N k
    (@current_test_value R h2 N U hU k psi (set_val x))))%:E,
    (h x*H x)%:E.
  split;first exact/real_total_integrand_graph.
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin mulrCA mulrA [h x*_]mulrC.
  by apply:ler_wpM2l;[exact:hHPos|exact:hPsi].
split.
- exact:(@current_weak_limit_compact_bounds_representable R h2 N k U hU
    (fun _=>S) S hWeak nu hNu hNuR hBounds).
- move=>hS.
  exact:(@current_weak_limit_compact_bounds_variation R h2 N k U hU
    (fun _=>S) S hWeak nu hNu hNuR hBounds hS).
Qed.
End MapSliceMeasureBound.
