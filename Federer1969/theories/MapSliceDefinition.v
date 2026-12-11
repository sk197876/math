(** Federer (1969), 4.3.1, p. 437: the definition of the slices
    <T,f,y>.

    "Then we define <T,f,y> in D_(m-n)(U) by the formula
      <T,f,y>(psi) = lim_(rho -> 0+) [T restricted f^# [B(y,rho) ^
      Omega]/[alpha(n) rho^n]](psi)
    whenever psi in D^(m-n)(U) and the limit exists."  (The printed
    "psi in D^(n-m)(U)" is a misprint for D^(m-n)(U).)  Here Omega =
    DY_1 ^ ... ^ DY_n.  This file defines the quotient currents, the
    predicate "<T,f,y> exists and equals Z", the slice itself (an
    xget-based current, meaningful where the predicate holds), and
    proves
    - the formula "(T restricted f^# [B(y,rho) ^ Omega])(psi) =
      (-1)^(n(m-n)) f#(T restricted psi)(B(y,rho) ^ Omega)", whose
      quotient tends to (-1)^(n(m-n)) <xi_psi(y), Y_1 ^ ... ^ Y_n> for
      L^n almost all y by 2.9.8;
    - the estimate |[T restricted f^# [B(y,rho) ^ Omega]](psi)| <=
      Lip(f|K)^n mu B(y,rho) F_K(psi), with mu = f#(||T - dS|| +
      ||S||). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear CovectorProducts
  ExteriorDeterminant EuclideanCoordinateForms CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMultivectorDual MultivectorDualUP
  MultivectorDualSealed CurrentDensityAction FlatCurrentsUP
  CompactSummableFieldUP CompactSummableFieldSealed CompactSummableFieldLaws
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume EuclideanClosedBallVolume BaireFunctions
  ClosedCharacteristicBaire BairePostcomposition NormMetricScaleContinuity
  MetricClosedBalls CharacteristicFunctionUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP MeasureIntegralUniqueness MeasureSubsetIntegral
  HomogeneousAnnulusPolar PartialFunctionUP ExtendedRealOrderTopology
  LocalAbsoluteIntegrability SummablePrimitiveDifferentiation
  MeasureDerivationContext CenteredBallRelations CoveringRelationLimits
  MeasureMeanFunction MeasureDifferentiation BallIntegralQuotientLimitUP
  CoveringBallIntegralQuotientLimit
  CurrentLipschitzLebesgueActionLebesguePoints RealMetricBackground ComassUP
  Comass TopExteriorNorm CurrentSimpleVectorEuclideanNorm
  EuclideanTopCurrentMass ExteriorFrameUnitNorm ExteriorNorm
  CurrentZeroCovectorMaps CurrentDiracDensity GradedComponents
  SimpleZeroDegree ExteriorAlgebra ExteriorPowers FiniteExteriorPowers
  ExteriorQuotient FiniteCoordinates AlternatingZero MapSliceTopAction
  NormClassZeroTopology OpenLocalLipschitzCompact LipschitzUP SmoothCompactSet
  SmoothFunctionTopology SmoothFunctionSeminormFamily
  SmoothDerivativeSeminormUP SmoothTestSpaces CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentRadonSupport CurrentBoundary
  CurrentTestExteriorDerivative FlatCurrentBoundary FlatCurrentFinite
  CurrentFlatNorm CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic CurrentFlatMinimum
  FlatCurrentAttainedFlatFilling MeasureSplit SummableRealArithmetic
  MeasureIntegralComparison MeasureCharacteristicIntegral
  PartialExtendedOrderLoci RadonMeasureUP BorelRegularMeasureUP
  TopologicalBorel IsotropyGroupTopology MeasurePushforward
  MeasureBinaryAddition BorelRegularMeasureAddition
  CompactSupportedPushforwardRegularity MetricSubsetBackground
  RadonBorelRegularity MapSliceImage MapSliceMassBound MapSliceFlatBound
  MapSliceBallForm MapSliceCurrent MapSliceLimitExtension CurrentEvaluation
  CurrentPointEvaluation MapSliceDensityMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceDefinition.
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
Local Notation UT:=(current_domain R N U).
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation var d P hP:=(@NormalisedCurrent.measure R h2 N d U hU P hP).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation dT:=(@current_test_exterior_derivative R h2 N k U hU).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation fT:=(fun x:UT=>(f (set_val x):YT)).
Local Notation phi y r:=(@map_slice_ball_form R h2 n y r).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation V:=(exterior_power Y n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation WA:=(@CompactSummableField.space R YT V VN hVN Leb hLeb).
Local Notation fval:=(@compact_summable_field_value R YT V VN hVN Leb hLeb).

(** Source for [map_slice_ball_quotient]: "T restricted f^# [B(y,rho) ^
    Omega]/[alpha(n) rho^n]", Federer 4.3.1, p. 437.  Definition: the
    current of degree m - n whose limit as rho -> 0+ defines <T,f,y>. *)
Definition map_slice_ball_quotient (T:C (k+n)) (hT:flat (k+n) T) (y:Y)
    (r:R):C k:=
  (alpha*r^+n)^-1*:contraction T hT (phi y r).

(** Source for [map_slice_ball_quotient_value]: "[T restricted f^#
    [B(y,rho) ^ Omega]/[alpha(n) rho^n]](psi)", Federer 4.3.1, p. 437.
    Supporting lemma: the value is the quotient of the value of the
    functional of p. 435. *)
Lemma map_slice_ball_quotient_value (T:C (k+n)) (hT:flat (k+n) T) (y:Y)
    (r:R) (psi:DT k):
  value k (map_slice_ball_quotient hT y r) psi=
    (alpha*r^+n)^-1*Fn k T hT (phi y r) psi.
Proof.
rewrite /map_slice_ball_quotient current_value_scale.
by rewrite (map_slice_form_contraction_value hLocal hT
  (map_slice_ball_form_baire h2 y r)).
Qed.

(** Source for [is_map_slice_at]: "<T,f,y>(psi) = lim_(rho -> 0+) [T
    restricted f^# [B(y,rho) ^ Omega]/[alpha(n) rho^n]](psi) whenever
    psi in D^(m-n)(U)", Federer 4.3.1, p. 437.  Definition: the limit
    exists for every psi and defines the current Z. *)
Definition is_map_slice_at (T:C (k+n)) (hT:flat (k+n) T) (y:Y) (Z:C k):
    Prop:=
  forall psi:DT k,map_slice_radial_limit
    (fun r=>value k (map_slice_ball_quotient hT y r) psi) (value k Z psi).

(** Source for [map_slice]: "we define <T,f,y> in D_(m-n)(U) by the
    formula ...", Federer 4.3.1, p. 437.  Definition: the slice
    <T,f,y>; it is the current of [is_map_slice_at] whenever that
    current exists, and 0 otherwise. *)
Definition map_slice (T:C (k+n)) (hT:flat (k+n) T) (y:Y):C k:=
  xget 0 [set Z|is_map_slice_at hT y Z].

(** Source for [map_slice_at_unique]: the limit defining <T,f,y> is
    unique, Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_at_unique (T:C (k+n)) (hT:flat (k+n) T) (y:Y) (Z Z':C k):
  is_map_slice_at hT y Z->is_map_slice_at hT y Z'->Z=Z'.
Proof.
move=>hZ hZ';apply:(@current_values_extensional R h2 N k U hU)=>psi.
exact:(map_slice_radial_limit_unique (hZ psi) (hZ' psi)).
Qed.

(** Source for [map_slice_at_eq]: whenever <T,f,y> exists it is the
    current Z of the defining limit, Federer 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_at_eq (T:C (k+n)) (hT:flat (k+n) T) (y:Y) (Z:C k):
  is_map_slice_at hT y Z->map_slice hT y=Z.
Proof.
move=>hZ;apply:(map_slice_at_unique _ hZ).
exact:(xgetPex 0 (ex_intro _ Z hZ)).
Qed.

(** Source for [federer_4_3_1_slice_limit_formula]: "(T restricted f^#
    [B(y,rho) ^ Omega])(psi) = (-1)^(n(m-n)) f#(T restricted psi)
    (B(y,rho) ^ Omega) = (-1)^(n(m-n)) integral_(B(y,rho)) <Omega,
    xi_psi> dL^n, hence the limit in question equals (-1)^(n(m-n))
    <xi_psi(y), Y_1 ^ ... ^ Y_n> for L^n almost all y, by 2.9.8",
    Federer 4.3.1, p. 437.  Here xi_psi is any density of the flat
    current f#(T restricted psi) in F_n(R^n) (4.1.18). *)
Theorem federer_4_3_1_slice_limit_formula (T:C (k+n)) (hT:flat (k+n) T)
    (psi:DT k) (g:WA):
  @is_current_density_action R h2 n n Leb (fval g)
    (@map_slice_image R h2 N n k U hU f hLocal T hT psi)->
  measure_almost_everywhere Leb [set y|map_slice_radial_limit
    (fun r=>value k (map_slice_ball_quotient hT y r) psi)
    ((-1)^+(n*k)*pairing (fval g y) Omega)].
Proof.
move=>hg.
apply:(measure_almost_everywhere_mono hLeb _ (map_slice_ball_mean_limit g)).
move=>y hy e he;have[d [hd hD]]:=hy e he.
exists d;split=>// r hr hrd.
rewrite map_slice_ball_quotient_value /map_slice_functional.
have h:=hD r hr hrd _ (map_slice_ball_subset_integral y r hg).
rewrite mulrCA -mulrBr normrM normrX normrN1 expr1n mul1r mulrC.
exact:h.
Qed.

(** Source for [map_slice_variation_preimage_finite]: ||P||(f^-1 B) <=
    M(P) < infinity, Federer 4.3.1, p. 437, for mu = f#(||T - dS|| +
    ||S||).  Supporting lemma. *)
Lemma map_slice_variation_preimage_finite d (P:C d) (hP:rep d P)
    (B:set YT):
  (M d P< +oo)%E->
  var d P hP (fT @^-1` B)=(fine (var d P hP (fT @^-1` B)))%:E.
Proof.
move=>hFin.
have hRep:=@NormalisedCurrent.laws R h2 N d U hU P hP.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws hRep).
rewrite fineK// ge0_fin_numE;last exact:(measure_nonnegative hm).
apply:(le_lt_trans (@measure_mono R UT _ hm _ setT (@subsetT _ _))).
by rewrite -(@current_represented_mass_total R h2 N d U hU P hP).
Qed.

Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).

(** Source for [map_slice_ball_flat_bound]: "for each such y we apply
    the estimate F_K(T restricted f^# [B(y,rho) ^ Omega]/[alpha(n)
    rho^n]) <= Lip(f|K)^n mu B(y,rho)/[alpha(n) rho^n]", Federer 4.3.1,
    p. 437, in its dual form, for T = (T - dS) + dS with S as in
    4.1.24 and mu = f#(||T - dS|| + ||S||); proved by the method of
    p. 436. *)
Lemma map_slice_ball_flat_bound (T:C (k+n)) (hT:flat (k+n) T)
    (S:C (k+n).+1) (hSF:FlatK (k+n).+1 S) (hRF:FlatK (k+n) (T-bd (k+n) S))
    (hSfin:(M (k+n).+1 S< +oo)%E) (hRfin:(M (k+n) (T-bd (k+n) S)< +oo)%E)
    (hR:rep (k+n) (T-bd (k+n) S)) (hS:rep (k+n).+1 S) (y:Y) (r:R)
    (psi:DT k):
  `|Fn k T hT (phi y r) psi|<=
    L^+n*Flat psi*fine (map_slice_density_measure f hR hS (ball y r)).
Proof.
have hBdF:=@flat_current_boundary_supported R h2 N (k+n) U hU K S hSF.
have hRflat:flat (k+n) (T-bd (k+n) S):=ex_intro _ K hRF.
have hBd:flat (k+n) (bd (k+n) S):=ex_intro _ K hBdF.
have hSflat:flat (k.+1+n) S:=ex_intro _ K hSF.
have hSum:flat (k+n) (1*:(T-bd (k+n) S)+bd (k+n) S).
  by rewrite scale1r subrK.
have hBaire:=map_slice_ball_form_baire h2 y r.
have hDecomp:Fn k T hT (phi y r) psi=
    Fn k (T-bd (k+n) S) hRflat (phi y r) psi+
    Fn k (bd (k+n) S) hBd (phi y r) psi.
  rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
    T (1*:(T-bd (k+n) S)+bd (k+n) S) hT hSum (phi y r) psi);last first.
    by rewrite scale1r subrK.
  by rewrite (@map_slice_functional_linear_current R h2 N n k U hU f hLocal
    1 _ _ hRflat hBd hSum (phi y r) psi hBaire) mul1r.
have hBoundary:=@map_slice_functional_boundary R h2 N n k U hU f hLocal S
  hSflat (phi y r) psi.
have hBdEq:Fn k (bd (k+n) S) hBd (phi y r) psi=
    (-1)^+n*Fn k.+1 S hSflat (phi y r) (dT psi).
  rewrite hBoundary mulrA -exprMn mulrNN mulr1 expr1n mul1r.
  exact:(@map_slice_functional_current_independent R h2 N n k U hU f hLocal
    _ _ hBd _ (phi y r) psi (erefl _)).
have hFirst:nu k K 0%N (inc k psi)<=Flat psi.
  by rewrite /current_flat_test_seminorm current_flat_form_seminorm_formula
    le_max lexx.
have hSecond:nu k.+1 K 0%N (inc k.+1 (dT psi))<=Flat psi.
  by rewrite current_test_exterior_derivative_inclusion
    /current_flat_test_seminorm current_flat_form_seminorm_formula le_max
    lexx orbT.
have hTR:=@map_slice_functional_ball_value_bound R h2 N n k U hU f hLocal K
  L hLeast (T-bd (k+n) S) hRF hRfin hR hRflat y r psi.
have hTS:=@map_slice_functional_ball_value_bound R h2 N n k.+1 U hU f hLocal
  K L hLeast S hSF hSfin hS hSflat y r (dT psi).
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
pose a:=fine (var (k+n) (T-bd (k+n) S) hR (fT @^-1` ball y r)).
pose b:=fine (var (k+n).+1 S hS (fT @^-1` ball y r)).
have hmu:fine (map_slice_density_measure f hR hS (ball y r))=a+b.
  rewrite /map_slice_density_measure.
  rewrite (map_slice_variation_preimage_finite hR _ hRfin).
  by rewrite (map_slice_variation_preimage_finite hS _ hSfin).
have ha:0<=a.
  rewrite /a fine_ge0//;exact:(measure_nonnegative
    (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n) U hU _ hR)))).
have hb:0<=b.
  rewrite /b fine_ge0//;exact:(measure_nonnegative
    (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n).+1 U hU _ hS)))).
rewrite hDecomp hBdEq hmu.
apply:(le_trans (ler_normD _ _)).
rewrite mulrDr;apply:lerD.
- apply:(le_trans hTR);rewrite -/a.
  by apply:ler_wpM2r=>//;apply:ler_wpM2l.
- rewrite normrM normrX normrN1 expr1n mul1r.
  apply:(le_trans hTS);rewrite -/b.
  by apply:ler_wpM2r=>//;apply:ler_wpM2l.
Qed.
End MapSliceDefinition.
