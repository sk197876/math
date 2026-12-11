(** Federer (1969), 4.2.1, p. 396: same-compact flat slicing and the
    corrected unscaled length estimate.  The slice is lifted to the complete
    original flat-current space F_(m,K)(U).  Finite partitions are charged
    to disjoint strict-lower, closed-upper bands. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring lra.
From Federer Require Import Hom Bilinear ModuleQuotient RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingZero ScalarCoefficients
  CurrentCoefficientNorms CurrentScalarProductNorm
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassRepresentation
  CurrentMeasurableRestriction CurrentMeasurableMultiplierUP
  CharacteristicRadonLocalIntegral CurrentSlicesUP CurrentSliceRelations
  CurrentSliceFlatError CurrentCharacteristicContraction
  MeasureVectorCharacteristicIntegral MeasureLpMembershipUP PartialFunctionUP PartialFunctionBasic
  FlatCurrentMeasurableContraction
  FlatCurrentsUP FlatCurrentFinite FlatCurrentClosure FlatCurrentBoundary
  FlatCurrentSpaces LinearSubspaceRepresentationUP SmoothCompactSet
  NormalCurrentsUP NormalCurrentBoundary
  NormalCurrentLinear NormalCurrentFiniteMass CurrentNormalMass
  CompactRepresentedCurrentMass CurrentFlatCompactMonotone CurveVariationUP
  CurveArcLength CurveJumpVariationLower ExtendedRealBounds MeasureUP MeasureBasic
  MeasureFiniteAdditivity NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From Federer Require Import AlternatingPairing PairingLinear
  CurrentCoefficientCompleteness CurrentEvaluation
  MultivectorDualSealed CurrentRepresentableLinear CurrentSupportGeometry
  CurrentSupportNegate CurrentFiniteMassNegation CurrentFiniteMassHomogeneity
  CurrentSupportLinearUnion
  CurrentMassBasic CurrentFlatNorm
  CurrentFlatMassComparison NormalCurrentFlatMinimumPair
  CurrentMeasurableRestrictionVariation CurrentPointEvaluation CurrentTestOutside
  CurrentTestSupportValueZero CompactContinuousTestApproximation
  SmoothTestCompactContinuous CompactContinuousFieldMultiplier
  PartialDominatedConvergence ExtendedIncreasingLimitSupremum
  MeasureAlmostUP MeasureAlmostBasic RealSubsetCharacteristicIntegral
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureBoundedConvergence MeasurableFunctionUP
  PartialZeroExtension PartialExtendedArithmetic PartialExtendedOrderLoci
  PartialAbsolutePartsGraph ExtendedRealPartial ExtendedRealOrderTopology
  ExtendedRealOrderLimit SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm RealErrorOrderLimit
  RealFiniteOrderLimitSum RealScalarOrderLimits ReciprocalSequenceLimits
  CurrentFlatFiniteArithmetic CurrentFlatDualSeminormBasic CurrentDualNorm
  RealFunctionalNormUP MeasureUpperIntegralMonotone
  MeasureUpperIntegralSubadditive MeasureSubsetConstantIntegral
  BorelRegularMeasureUP TopologicalBorel IntervalBumpFunctions
  LebesgueScalarMeasure LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity LebesgueIntervalCharacteristics
  MeasureSubsetIntegral CurrentSliceMonotoneIntegral CurrentSliceNormal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports
  numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatSummableMeasurableRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY:=(@current_form_comass R h2 n 0%N).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Variable K:smooth_compact_set hNX U.

(** Source for [flat_summable_measurable_restriction_supported]: supporting
    consequence of Federer 4.1.17, p. 374, for the flat slicing curve in
    4.2.1, p. 396.  Finite total mass makes every characteristic zero-form
    globally L1, without requiring the restricting set to be compact. *)
Theorem flat_summable_measurable_restriction_supported
    (T:C) (hT:@is_integration_representable_current R h2 n m U hU T)
    (hMass:(@CurrentMass.value R h2 n m U hU T< +oo)%E)
    (hFlat:@is_flat_current_supported_in R h2 n m U hU K T)
    (A:set UT) (hA:measure_measurable
      (@NormalisedCurrent.measure R h2 n m U hU T hT) A):
  @is_flat_current_supported_in R h2 n m U hU K
    (@current_measurable_restriction R h2 n m U hU T hT A hA).
Proof.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hTotal:(mu setT< +oo)%E.
  have h:=hMass.
  rewrite (@current_represented_mass_total R h2 n m U hU T hT) in h.
  exact:h.
have hFinite:(mu A< +oo)%E.
  apply:le_lt_trans _ hTotal;exact:(@measure_mono R UT mu hm A setT
    (fun x hx=>Logic.I)).
have hNumber:mu A \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hm A)).
pose b:=fine (mu A).
have hMassA:mu A=b%:E by rewrite /b fineK.
pose chi:=@CharacteristicFunction.value R UT A.
pose y:Y:=@zero_form R X R^o 1.
pose phi:=fun x:UT=>chi x*:y.
have hValues x:phi x=@zero_form R X R^o (chi x).
  rewrite /phi /y -linearZ.
  change (@zero_form R X R^o (chi x*1)=@zero_form R X R^o (chi x)).
  by rewrite mulr1.
have hLone:is_measure_lp_function mu 1 (partial_function_total
    (fun x:UT=>(phi x:real_norm_metric_space hNY))).
  exact:(@measure_vector_characteristic_integral R UT Y NY hNY mu hm A
    chi b y (@CharacteristicFunction.laws R UT A) hA hMassA).1.
have hLocal:is_locally_summable_current_field hNY mu phi.
  have hEq:phi=(fun x:UT=>@zero_form R X R^o (chi x)).
    exact:funext hValues.
  rewrite hEq;exact:(@current_slice_zero_form_characteristic_locally_summable
    R h2 n U mu hm hr A hA).
have hFlatContraction:=@flat_current_measurable_contraction_supported
  R h2 n 0%N m U hU K T hT phi hLocal hFlat hLone.
have hRestriction:=@current_characteristic_contraction_restriction
  R h2 n m U hU T hT A hA phi hLocal hValues.
by rewrite -hRestriction.
Qed.
End FlatSummableMeasurableRestriction.

Section CurrentSliceFlatIndex.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable K:smooth_compact_set hNX U.
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:C m.+1.
Hypothesis hNormal:@is_normal_current R h2 n U hU m.+1 T.
Hypothesis hTK:@current_support R h2 n U hU m.+1 T `<=`
  smooth_compact_carrier K.

(** Source for [current_slice_plus_flat_index]: the compact-index assertion
    implicit in the slicing function on printed p.396 of Federer 4.2.1.
    Both summable restrictions and the boundary retain the original compact
    index, so every plus slice belongs to F_(m,K)(U), including exceptional
    levels; no almost-everywhere qualifier is added. *)
Theorem current_slice_plus_flat_index r:
  @is_flat_current_supported_in R h2 n m U hU K
    (@current_slice_plus R h2 n m U hU u hu T hNormal.1.1 hNormal.1.2 r).
Proof.
pose hT:=hNormal.1.1.
pose hBT:=hNormal.1.2.
pose B:=@current_boundary R h2 n m U hU T.
pose hNormalB:=@normal_current_boundary R h2 n U hU m T hNormal.
have hBK:@current_support R h2 n U hU m B `<=` smooth_compact_carrier K.
  move=>x hx;exact:hTK x
    (@current_boundary_support_subset R h2 n m U hU T x hx).
pose hFlatT:@is_flat_current_supported_in R h2 n m.+1 U hU K T:=
  @supported_normal_current_is_flat R h2 n m.+1 U hU K T
    (conj hNormal hTK).
pose hFlatB:@is_flat_current_supported_in R h2 n m U hU K B:=
  @supported_normal_current_is_flat R h2 n m U hU K B
    (conj hNormalB hBK).
pose hMassT:=@compact_represented_current_finite_mass
  R h2 n m.+1 U hU T hT hNormal.2.
pose hMassB:=@compact_represented_current_finite_mass
  R h2 n m U hU B hBT hNormalB.2.
pose hG:=@current_slice_strict_superlevel_measurable R h2 n U hU u hu m.+1
  T hT r.
pose hBG:=@current_slice_strict_superlevel_measurable R h2 n U hU u hu m
  B hBT r.
pose hTR:=@flat_summable_measurable_restriction_supported
  R h2 n m.+1 U hU K T hT hMassT hFlatT
  (@current_slice_strict_superlevel R n U u r) hG.
pose hBR:=@flat_summable_measurable_restriction_supported
  R h2 n m U hU K B hBT hMassB hFlatB
  (@current_slice_strict_superlevel R n U u r) hBG.
exact:(@subspace_sub R (C m) (@flat_current_subspace R h2 n m U hU K)
  (@current_measurable_restriction R h2 n m U hU B hBT
    (@current_slice_strict_superlevel R n U u r) hBG)
  (@current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT
      (@current_slice_strict_superlevel R n U u r) hG)) hBR
  (@flat_current_boundary_supported R h2 n m U hU K _ hTR)).
Qed.

Local Notation hFN:=(@flat_current_norm_is_norm R h2 n m U hU K).
Local Notation FM:=(real_norm_metric_space hFN).

(** Source for [current_slice_flat_lift_exists]: supporting existence of the
    original F_(m,K)(U)-valued slicing function in Federer 4.2.1, p. 396.
    The full-representation law of 4.1.12 identifies the included current
    with the literal plus slice. *)
Theorem current_slice_flat_lift_exists r:
  exists z:@flat_current_space R h2 n m U hU K,
    @flat_current_inclusion R h2 n m U hU K z=
    @current_slice_plus R h2 n m U hU u hu T hNormal.1.1 hNormal.1.2 r.
Proof.
pose hW:=@flat_current_space_laws R h2 n m U hU K.
pose hFlat:=current_slice_plus_flat_index r.
have [z hZ]:=@subspace_representation_full R _ _ _ _ hW _ hFlat.
exists z;exact:hZ.
Qed.

(** Source for [current_slice_flat_lift]: the explicit original flat-space
    representative of the slicing function in Federer 4.2.1, p. 396.
    Constructive indefinite description chooses a representative only after
    [current_slice_flat_lift_exists] has proved that one exists. *)
Definition current_slice_flat_lift (r:R):FM:=
  projT1 (cid (current_slice_flat_lift_exists r)).

(** Source for [current_slice_flat_lift_inclusion]: the defining inclusion
    law for [current_slice_flat_lift], supporting the length assertion of
    Federer 4.2.1, p. 396. *)
Theorem current_slice_flat_lift_inclusion r:
  @flat_current_inclusion R h2 n m U hU K (current_slice_flat_lift r)=
  @current_slice_plus R h2 n m U hU u hu T hNormal.1.1 hNormal.1.2 r.
Proof. exact:projT2 (cid (current_slice_flat_lift_exists r)). Qed.

Local Notation muT:=(@NormalisedCurrent.measure R h2 n m.+1 U hU T hNormal.1.1).
Local Notation muB:=(@NormalisedCurrent.measure R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hNormal.1.2).
Local Notation E:=(fun r s:R=>@current_slice_open_closed_band R n U u r s).

(** Source for [current_slice_band_ordered_union]: the concatenation of
    adjacent bands E(r,s) on printed p.396 of Federer 4.2.1.  Repetitions
    are allowed by the non-strict endpoint hypotheses. *)
Lemma current_slice_band_ordered_union a b c:
  (a<=b)%R->(b<=c)%R->E a b `|` E b c=E a c.
Proof.
move=>hab hbc;apply/seteqP;split=>x.
- move=>[[hax hxb]|[hbx hxc]];split.
  + exact:hax.
  + exact:le_trans hxb hbc.
  + exact:le_lt_trans hab hbx.
  + exact:hxc.
- move=>[hax hxc];case:(pselect (u (set_val x)<=b))=>hxb.
  + by left;split.
  + right;split=>//;case:(ltP b (u (set_val x)))=>[hlt|hle]=>//.
Qed.

(** Source for [current_slice_plus_flat_length_distance]: the corrected
    unscaled increment estimate for the original flat-space slicing curve
    in Federer 4.2.1, p. 396.  The printed Lip(u) factor is omitted. *)
Theorem current_slice_plus_flat_length_distance r s:(r<s)%R->
  ((mdist (current_slice_flat_lift r) (current_slice_flat_lift s))%:E<=
  muB (E r s)+muT (E r s))%E.
Proof.
move=>hrs;rewrite real_norm_metric_distanceE.
have hValue:=@flat_current_norm_value R h2 n m U hU K
  (current_slice_flat_lift r-current_slice_flat_lift s).
rewrite -hValue.
have hInc:
  @flat_current_inclusion R h2 n m U hU K
    (current_slice_flat_lift r-current_slice_flat_lift s)=
  @current_slice_plus R h2 n m U hU u hu T hNormal.1.1 hNormal.1.2 r-
  @current_slice_plus R h2 n m U hU u hu T hNormal.1.1 hNormal.1.2 s.
  rewrite (linB (hom_linear (@flat_current_inclusion R h2 n m U hU K))).
  by rewrite !current_slice_flat_lift_inclusion.
rewrite hInc.
exact:(@current_slice_plus_difference_flat_bound R h2 n m U hU u hu T
  hNormal.1.1 hNormal.1.2 r s hrs K hTK).
Qed.

(** Source for [current_slice_plus_flat_chain_bound]: the finite-partition
    form of the corrected FK length assertion in Federer 4.2.1, p. 396.
    Ordered adjacent bands partition the terminal band, hence every chain
    sum is bounded by N(T), with no Lipschitz factor. *)
Theorem current_slice_plus_flat_chain_bound (s:seq R):
  sorted <=%O s->((chain_sum current_slice_flat_lift s)%:E<=
  @current_normal_mass R h2 n U hU m.+1 T)%E.
Proof.
move=>hs.
pose B:=@current_boundary R h2 n m U hU T.
pose cost:=fun a b:R=>muB (E a b)+muT (E a b).
pose hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hNormal.1.1)).
pose hmB:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU B hNormal.1.2)).
have hNonnegative a b:(0<=cost a b)%E.
  by apply:adde_ge0;[exact:measure_nonnegative hmB _|
    exact:measure_nonnegative hmT _].
have hDistance a b:(a<=b)%R->
    ((mdist (current_slice_flat_lift a) (current_slice_flat_lift b))%:E<=
    cost a b)%E.
  move=>hab;move:hab;rewrite le_eqVlt=>/orP[/eqP hba|hlt].
  - by subst b;rewrite mdistxx;exact:hNonnegative.
  - exact:current_slice_plus_flat_length_distance hlt.
have hConcat a b c:(a<=b)%R->(b<=c)%R->
    (cost a b+cost b c<=cost a c)%E.
  move=>hab hbc.
  have hDisjoint x:E a b x->E b c x->False.
    move=>[_ hxb] [hbx _];have:=le_lt_trans hxb hbx;by rewrite ltxx.
  have hCatB:muB (E a c)=muB (E a b)+muB (E b c).
    have h:=@measure_disjoint_union R UT muB (E a b) (E b c)
      (@current_slice_open_closed_band_measurable R h2 n U hU u hu m B
        hNormal.1.2 a b) hDisjoint.
    by rewrite (current_slice_band_ordered_union hab hbc) in h.
  have hCatT:muT (E a c)=muT (E a b)+muT (E b c).
    have h:=@measure_disjoint_union R UT muT (E a b) (E b c)
      (@current_slice_open_closed_band_measurable R h2 n U hU u hu m.+1 T
        hNormal.1.1 a b) hDisjoint.
    by rewrite (current_slice_band_ordered_union hab hbc) in h.
  by rewrite /cost hCatB hCatT addeACA;exact:lexx.
have hCostNormal a b:(cost a b<=@current_normal_mass R h2 n U hU m.+1 T)%E.
  change (muB (E a b)+muT (E a b)<=
    @CurrentMass.value R h2 n m.+1 U hU T+
    @CurrentMass.value R h2 n m U hU B)%E.
  rewrite (@current_represented_mass_total R h2 n m.+1 U hU T hNormal.1.1)
    (@current_represented_mass_total R h2 n m U hU B hNormal.1.2).
  have hLeB:(muB (E a b)<=muB setT)%E.
    exact:(@measure_mono R UT muB hmB (E a b) setT (fun x hx=>Logic.I)).
  have hLeT:(muT (E a b)<=muT setT)%E.
    exact:(@measure_mono R UT muT hmT (E a b) setT (fun x hx=>Logic.I)).
  rewrite [in X in (_<=X)%E]addeC.
  by apply:leeD;[exact:hLeB|exact:hLeT].
have hChain:=@metric_chain_sum_interval_cost_bound R FM
  current_slice_flat_lift cost s hNonnegative hDistance hConcat hs.
exact:le_trans hChain (hCostNormal (head 0%R s) (last 0%R s)).
Qed.

(** Source for [current_slice_plus_flat_length_bound]: the corrected total
    FK length bound in Federer 4.2.1, p. 396.  Taking the supremum over every
    finite variation partition gives V_a^b<=N(T) for all real a,b; the
    erroneous printed Lip(u) factor is absent. *)
Theorem current_slice_plus_flat_length_bound a b:
  (curve_variation current_slice_flat_lift a b<=
  @current_normal_mass R h2 n U hU m.+1 T)%E.
Proof.
apply:extended_real_sup_least=>z [s [hs ->]].
apply:(current_slice_plus_flat_chain_bound (s:=s)).
exact:hs.1.
Qed.

(** Source for [current_slice_plus_flat_locally_finite_variation]: local
    finiteness of the corrected flat slicing length in Federer 4.2.1, p. 396,
    immediately from its bound by the finite normal mass of T. *)
Theorem current_slice_plus_flat_locally_finite_variation:
  curve_locally_finite_variation current_slice_flat_lift.
Proof.
move=>a b hab;exact:le_lt_trans (current_slice_plus_flat_length_bound a b)
  (@normal_current_finite_normal_mass R h2 n U hU m.+1 T hNormal).
Qed.
End CurrentSliceFlatIndex.

(** Source for [current_slice_linear_difference]: auxiliary module algebra
    for the linearity of <T,u,r+> in T, used for the first displayed
    identity after the two integral inequalities in Federer 4.2.1, p. 396. *)
Lemma current_slice_linear_difference (R:realType) (V:lmodType R) (b:R)
    (x y z w:V):
  b*:x+y-(b*:z+w)=b*:(x-z)+(y-w).
Proof. by rewrite scalerBr opprD addrACA. Qed.

(** Source for [current_slice_add_sub_cancel]: auxiliary group algebra for
    the second displayed identity after the two integral inequalities in
    Federer 4.2.1, p. 396. *)
Lemma current_slice_add_sub_cancel (V:zmodType) (x y z:V):x+y-(y-z)=x+z.
Proof. by rewrite opprB addrA addrAC addrK. Qed.

Section CurrentSublevelRamp.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).

(** Source for [current_sublevel_ramp]: auxiliary continuous cut-off
    max(0,1-k max(0,x-r)), equal to one on {x<=r} and eventually zero at
    every x>r.  It plays for {u<=r} the part of gamma_h in Federer 4.2.1,
    p. 395, and serves the linearity in T of T restricted to {u<=r} used on
    p. 396. *)
Definition current_sublevel_ramp (k:nat) (r x:R):R:=
  Order.max 0 (1-k%:R*Order.max 0 (x-r)).

(** Source for [current_sublevel_ramp_continuous]: continuity of the
    composition of the cut-off with u, auxiliary for the linearity of the
    restriction to {u<=r} used in Federer 4.2.1, p. 396. *)
Lemma current_sublevel_ramp_continuous k r:
  continuous (fun x:XT=>current_sublevel_ramp k r (u x):real_line_metric R).
Proof.
move=>x;apply:(@continuous_max R XT (fun _=>0)
  (fun y:XT=>1-k%:R*Order.max 0 (u y-r)) x);
  first exact:(@cvg_cst (real_line_metric R) 0 XT (nbhs x) _).
apply:(@continuousB R R^o XT (fun _=>1) (fun y:XT=>k%:R*Order.max 0 (u y-r)) x);
  first exact:(@cvg_cst (real_line_metric R) 1 XT (nbhs x) _).
apply:(@continuousM R XT (fun _=>k%:R) (fun y:XT=>Order.max 0 (u y-r)) x);
  first exact:(@cvg_cst (real_line_metric R) k%:R XT (nbhs x) _).
apply:(@continuous_max R XT (fun _=>0) (fun y:XT=>u y-r) x);
  first exact:(@cvg_cst (real_line_metric R) 0 XT (nbhs x) _).
have hux:{for x,continuous (u:XT->R^o)}:=@hu x.
apply:(@continuousB R R^o XT (u:XT->R^o) (fun _=>r) x);
  [exact:hux|exact:(@cvg_cst (real_line_metric R) r XT (nbhs x) _)].
Qed.

(** Source for [current_sublevel_ramp_bounds]: the cut-off takes values
    between zero and one, auxiliary for the dominated passage to the limit
    behind the linearity of the restriction to {u<=r}, Federer 4.2.1,
    p. 396. *)
Lemma current_sublevel_ramp_bounds k r x:
  0<=current_sublevel_ramp k r x /\ current_sublevel_ramp k r x<=1.
Proof.
rewrite /current_sublevel_ramp;split;first by rewrite le_max lexx.
rewrite ge_max;apply/andP;split;first exact:ler01.
have hNonnegative:0<=k%:R*Order.max 0 (x-r).
  apply:mulr_ge0;first exact:ler0n.
  by rewrite le_max lexx.
by rewrite lerBlDr lerDl.
Qed.

(** Source for [current_sublevel_ramp_on]: the cut-off equals one on
    {x<=r}, auxiliary for the restriction to {u<=r} in Federer 4.2.1,
    p. 396. *)
Lemma current_sublevel_ramp_on k r x:x<=r->current_sublevel_ramp k r x = 1.
Proof.
move=>hx.
have hNonpositive:x-r<=0 by rewrite subr_le0.
rewrite /current_sublevel_ramp (max_l hNonpositive) mulr0 subr0.
exact:(max_r ler01).
Qed.

(** Source for [current_sublevel_ramp_eventually_off]: at every x>r the
    cut-off vanishes for all large indices, auxiliary for the restriction
    to {u<=r} in Federer 4.2.1, p. 396. *)
Lemma current_sublevel_ramp_eventually_off r x:r<x->
  exists N,forall k,(N<=k)%N->current_sublevel_ramp k r x=0.
Proof.
move=>hx.
pose d:=x-r.
have hd:0<d by rewrite /d subr_gt0.
pose N:=Num.bound d^-1.
have hN:d^-1<N%:R by apply:archi_boundP;rewrite invr_ge0;exact:ltW hd.
exists N=>k hk.
have hkn:(N%:R:R)<=k%:R by rewrite ler_nat.
have hkd:d^-1<k%:R:=lt_le_trans hN hkn.
have hOne:1<k%:R*d by rewrite -ltr_pdivrMr // div1r.
have hMax:Order.max 0 (x-r)=d:=max_r (ltW hd).
have hNonpositive:1-k%:R*d<=0 by rewrite subr_le0;exact:ltW hOne.
by rewrite /current_sublevel_ramp hMax (max_l hNonpositive).
Qed.

End CurrentSublevelRamp.

Section CurrentSliceCompactIndices.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable K:smooth_compact_set hNX U.
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).

(** Source for [current_slice_compact_level]: the compact index
    "K cap {x: u(x)=r}" of the flat norm in the first integral inequality
    of Federer 4.2.1, p. 396.  It is compact because u is continuous. *)
Definition current_slice_compact_level (r:R):smooth_compact_set hNX U.
Proof.
refine (@Build_smooth_compact_set R X NX hNX U
  (smooth_compact_carrier K `&` [set x|u x=r]) _ _).
- move=>x [hx _];exact:smooth_compact_in_domain K x hx.
- have hClosed:closed [set x:XT|u x=r].
    change (closed ((u:XT->real_line_metric R) @^-1` [set r])).
    apply:((@continuous_closedP XT (real_line_metric R) _).1 hu).
    apply:accessible_closed_set1;apply:hausdorff_accessible;exact:metric_hausdorff.
  change (compact ([set x:XT|smooth_compact_carrier K x] `&`
    [set x:XT|u x=r])).
  exact:compact_closedI (smooth_compact_is_compact K) hClosed.
Defined.

(** Source for [current_slice_compact_level_carrier]: the carrier of the
    index is literally "K cap {x: u(x)=r}", Federer 4.2.1, p. 396. *)
Lemma current_slice_compact_level_carrier r:
  smooth_compact_carrier (current_slice_compact_level r)=
    smooth_compact_carrier K `&` [set x|u x=r].
Proof. by []. Qed.

(** Source for [current_slice_compact_sublevel]: the compact index
    "K cap {x: u(x)<=r}" of the flat norm in the second integral inequality
    of Federer 4.2.1, p. 396.  It is compact because u is continuous. *)
Definition current_slice_compact_sublevel (r:R):smooth_compact_set hNX U.
Proof.
refine (@Build_smooth_compact_set R X NX hNX U
  (smooth_compact_carrier K `&` [set x|u x<=r]) _ _).
- move=>x [hx _];exact:smooth_compact_in_domain K x hx.
- have hClosed:closed [set x:XT|u x<=r].
    change (closed ((u:XT->real_line_metric R) @^-1` [set t:R|t<=r])).
    exact ((@continuous_closedP XT (real_line_metric R) _).1 hu _ (@closed_le R r)).
  change (compact ([set x:XT|smooth_compact_carrier K x] `&`
    [set x:XT|u x<=r])).
  exact:compact_closedI (smooth_compact_is_compact K) hClosed.
Defined.

(** Source for [current_slice_compact_sublevel_carrier]: the carrier of the
    index is literally "K cap {x: u(x)<=r}", Federer 4.2.1, p. 396. *)
Lemma current_slice_compact_sublevel_carrier r:
  smooth_compact_carrier (current_slice_compact_sublevel r)=
    smooth_compact_carrier K `&` [set x|u x<=r].
Proof. by []. Qed.

Variable T:C m.+1.
Hypothesis hT:@is_integration_representable_current R h2 n m.+1 U hU T.
Hypothesis hBT:@is_integration_representable_current R h2 n m U hU
  (@current_boundary R h2 n m U hU T).
Hypothesis hTK:@current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.

(** Source for [current_slice_plus_compact_level_support]: by "spt <T,u,r+>
    in u^{-1}{r} cap spt T", Federer 4.2.1, p. 395, the slice of a current
    supported in K is supported in K cap {u=r}; this makes the flat norm of
    the first integral inequality of p. 396 meaningful. *)
Theorem current_slice_plus_compact_level_support r:
  @current_support R h2 n U hU m
    (@current_slice_plus R h2 n m U hU u hu T hT hBT r) `<=`
  smooth_compact_carrier (current_slice_compact_level r).
Proof.
move=>x hx.
have hSlice:=@current_slice_plus_support_subset R h2 n m U hU u hu T hT hBT r x hx.
split;last exact:hSlice.1.
exact:hTK x hSlice.2.
Qed.

End CurrentSliceCompactIndices.

Section CurrentSublevelCompactSupport.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable K:smooth_compact_set hNX U.
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:C m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Hypothesis hTK:@current_support R h2 n U hU m T `<=` smooth_compact_carrier K.

(** Source for [current_sublevel_restriction_compact_support]: the
    restriction of a current supported in K to {x: u(x)<=r} is supported
    in K cap {x: u(x)<=r}; this makes the flat norm of the second integral
    inequality of Federer 4.2.1, p. 396, meaningful.  The restriction is
    that of 4.1.7, p. 356. *)
Theorem current_sublevel_restriction_compact_support r:
  @current_support R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT
      (@current_slice_closed_sublevel R n U u r)
      (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hT r)) `<=`
  smooth_compact_carrier (current_slice_compact_sublevel K hu r).
Proof.
move=>x hx.
have hOriginal:=@current_measurable_restriction_support_subset R h2 n m U hU T hT
  (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hT r) x hx.
split;first exact:hTK x hOriginal.
case:(leP (u x) r)=>//hgt.
exfalso;apply:hx.2.
exists [set y|r<u y];split;last exact:hgt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
- move=>phi hPhi.
  apply:current_measurable_restriction_test_outside=>z hz.
  have hUpper:r<u (set_val z):=hPhi _ hz.
  move=>hle;have:=lt_le_trans hUpper hle;by rewrite ltxx.
Qed.

End CurrentSublevelCompactSupport.

Section PointwiseDominatedKnownIntegralLimit.
Variable R:realType.

(** Source for [real_pointwise_dominated_known_integral_limit]: Lebesgue's
    bounded convergence theorem, Federer 2.4.9, p. 85, for real integrands
    with known integrals.  It is used to pass to the limit in the action of
    T on the cut-off test forms, for the restriction to {u<=r} in Federer
    4.2.1, p. 396. *)
Lemma real_pointwise_dominated_known_integral_limit (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu)
    (f:nat->X->R) (g H:X->R) (a:nat->R) (b:R):
  is_measure_summable mu (real_total_integrand H)->
  (forall k,is_measure_integral mu (real_total_integrand (f k)) (a k)%:E)->
  is_measure_integral mu (real_total_integrand g) b%:E->
  (forall k x,`|f k x|<=H x)->
  (forall x,extended_order_limit (fun k=>(f k x)%:E) (g x)%:E)->
  extended_order_limit (fun k=>(a k)%:E) b%:E.
Proof.
move=>hH hIntegrals hTarget hBound hPointwise.
have hDom k:measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (f k)))
    (real_total_integrand H)).
  apply:(@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (`|f k x|)%:E,(H x)%:E;split.
  - exists (f k x)%:E;split;first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split;first exact/real_total_integrand_graph.
    by rewrite lee_fin;exact:hBound.
have hConverges:measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun k=>real_total_integrand (f k)) (real_total_integrand g)).
  apply:(@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (fun k=>(f k x)%:E),(g x)%:E;split.
  - move=>k;exact/real_total_integrand_graph.
  - split;first exact/real_total_integrand_graph.
    exact:hPointwise.
have [values [errors [limit [hValues [hLimit [_ [_ hValueLimit]]]]]]]:=
  @measure_bounded_convergence R X mu hm (fun k=>real_total_integrand (f k))
    (real_total_integrand g) (real_total_integrand H) hH
    (fun k=>(hIntegrals k).1) hTarget.1 hDom hConverges.
have hValue:values=a.
  apply:funext=>k;exact:EFin_inj (measure_integral_unique (hValues k) (hIntegrals k)).
have hLimitValue:limit=b:=EFin_inj (measure_integral_unique hLimit hTarget).
by rewrite hValue hLimitValue in hValueLimit.
Qed.

End PointwiseDominatedKnownIntegralLimit.

Section CurrentSublevelTestApproximation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation Y:=(A_m X R^o m).
Local Notation NY:=(@current_form_comass R h2 n m).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation E:=(@current_smooth_space R h2 n U hU m).
Local Notation ev:=(@current_smooth_value R h2 n U hU m).
Local Notation hE:=(@current_smooth_space_laws R h2 n U hU m).
Local Notation DT:=(@current_test_space R h2 n U hU m).
Local Notation value:=(@current_test_value R h2 n U hU m).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable r:R.
Variable phi:DT.

(** Source for [current_sublevel_test_approximation_exists]: test forms
    uniformly close to the products of phi with the continuous cut-offs,
    by the approximation of compactly supported continuous fields in
    Federer 4.1.5, p. 349.  This is the analogue for {u<=r} of the
    approximation of gamma_h o u by smooth functions in Federer 4.2.1,
    p. 395, and serves the restriction identities of p. 396. *)
Theorem current_sublevel_test_approximation_exists:
  exists P:nat->DT,forall k x,
    NY (value (P k) x-current_sublevel_ramp k r (u x)*:value phi x)<
      (k.+1%:R)^-1.
Proof.
have hTest:=@smooth_test_compact_continuous_field R X Y NX NY hNX hNY
  U E ev hE phi.
have hGamma k:=@current_sublevel_ramp_continuous R n u hu k r.
have hField k:=@compact_continuous_field_multiplier R XT U Y NY hNY _ _
  hTest (hGamma k).
have hEach k:exists psi:DT,forall x,
    NY (value psi x-current_sublevel_ramp k r (u x)*:value phi x)<
      (k.+1%:R)^-1.
  have [P [C [hC [hCU [e [he [hOff hUniform]]]]]]]:=
    @compact_continuous_field_test_approximation R n Y NY hNY
      (@current_form_complete R h2 n m) U hU E ev hE _
      (hField k).1 (hField k).2.
  have hRate:0<(k.+1%:R:R)^-1 by rewrite invr_gt0 ltr0n.
  have [d [hd hBound]]:=hUniform _ hRate.
  have hHalf:0<d/2 by rewrite divr_gt0 // ltr0n.
  have hSmall:d/2<d by lra.
  exists (P (d/2))=>x;exact:hBound (d/2) hHalf hSmall x.
exists (fun k=>projT1 (cid (hEach k)))=>k x.
exact:(projT2 (cid (hEach k))).
Qed.

End CurrentSublevelTestApproximation.

Section CurrentSublevelRestrictionLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation Y:=(A_m X R^o m).
Local Notation NY:=(@current_form_comass R h2 n m).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n m).
Local Notation VN:=(@current_vector_mass R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation DT:=(@current_test_space R h2 n U hU m).
Local Notation value:=(@current_test_value R h2 n U hU m).
Local Notation action:=(@current_value R h2 n U hU m).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Hypothesis hMass:(@CurrentMass.value R h2 n m U hU T< +oo)%E.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hRep:=(@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase:=(normalised_distribution_representation_laws hRep).
Local Notation hm:=(distribution_representation_measure hBase).
Variable r:R.
Local Notation A:=(@current_slice_closed_sublevel R n U u r).
Local Notation hA:=(@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hT r).
Local Notation RCut:=(@current_measurable_restriction R h2 n m U hU T hT A hA).
Local Notation chi:=(@CharacteristicFunction.value R UT A).
Local Notation hChi:=(@CharacteristicFunction.laws R UT A).
Variable phi:DT.
Variable P:nat->DT.
Hypothesis hP:forall k x,
  NY (value (P k) x-current_sublevel_ramp k r (u x)*:value phi x)<
    (k.+1%:R)^-1.

(** Source for [current_sublevel_restriction_limit]: for a current T of
    finite mass represented by integration, (T restricted to {u<=r})(phi)
    is the limit of T(P_k) whenever the test forms P_k approximate the
    cut-off multiples of phi uniformly.  This is Lebesgue's bounded
    convergence theorem, Federer 2.4.9, p. 85, applied to the integral
    representation of 4.1.7, p. 356; it serves the linearity of the
    restriction used in Federer 4.2.1, p. 396. *)
Theorem current_sublevel_restriction_limit:
  extended_order_limit
    (fun k=>(action T (P k))%:E) (action RCut phi)%:E.
Proof.
pose F:=fun x:UT=>pairing (eta x) (value phi (set_val x)).
pose mid:=fun k (x:UT)=>pairing (eta x)
  (current_sublevel_ramp k r (u (set_val x)) *: value phi (set_val x)).
pose f:=fun k (x:UT)=>pairing (eta x) (value (P k) (set_val x)).
pose g:=fun x:UT=>chi x*F x.
pose H:=fun x:UT=>`|F x|+1.
have hErrorBound k x:`|f k x-mid k x|<=(k.+1%:R)^-1.
  pose v:=value (P k) (set_val x)-
    current_sublevel_ramp k r (u (set_val x)) *: value phi (set_val x).
  have hDiff:f k x-mid k x=pairing_right (eta x) v.
    by rewrite /f /mid /v -!pairing_rightE linearB.
  have hPair:=real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n m (eta x)) v.
  have hUnit:VN (eta x)<=1:=normalised_distribution_density_unit_bound hRep x.
  have hNonnegative:0<=NY v:=real_seminorm_nonnegative hNY.1 v.
  have hDensity:VN (eta x)*NY v<=NY v.
    have hMultiplied:=ler_wpM2r hNonnegative hUnit.
    by rewrite mul1r in hMultiplied.
  rewrite hDiff;apply:(le_trans hPair);apply:(le_trans hDensity).
  exact:ltW (hP k (set_val x)).
have hOriginal:is_measure_integral mu (real_total_integrand F) (action T phi)%:E.
  have h:=distribution_representation_action hBase phi.
  change (is_measure_integral mu (real_total_integrand
    (fun x:UT=>@MultivectorDual.evaluation R X m (eta x) (value phi (set_val x))))
    (action T phi)%:E) in h.
  have hPoint:(fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
      (value phi (set_val x)))=F.
    apply:funext=>x;exact:(@MultivectorDual.laws R X m (eta x)
      (value phi (set_val x))).
  by rewrite hPoint in h.
have hIntegrals k:is_measure_integral mu (real_total_integrand (f k))
    (action T (P k))%:E.
  have h:=distribution_representation_action hBase (P k).
  change (is_measure_integral mu (real_total_integrand
    (fun x:UT=>@MultivectorDual.evaluation R X m (eta x) (value (P k) (set_val x))))
    (action T (P k))%:E) in h.
  have hPoint:(fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
      (value (P k) (set_val x)))=f k.
    apply:funext=>x;exact:(@MultivectorDual.laws R X m (eta x)
      (value (P k) (set_val x))).
  by rewrite hPoint in h.
have hLimit:is_measure_integral mu (real_total_integrand g) (action RCut phi)%:E.
  apply:(@real_subset_characteristic_integral R UT mu A chi F
    (action RCut phi)%:E hChi).1.
  exact:current_measurable_restriction_action.
have hBound k x:`|f k x|<=H x.
  have hError:=hErrorBound k x.
  have hMidpoint:mid k x=current_sublevel_ramp k r (u (set_val x))*F x.
    by rewrite /mid /F -!pairing_rightE linearZ.
  have hRamp:=current_sublevel_ramp_bounds k r (u (set_val x)).
  have hMidBound:`|mid k x|<=`|F x|.
    rewrite hMidpoint normrM (ger0_norm hRamp.1).
    have hProduct:=ler_wpM2r (normr_ge0 (F x)) hRamp.2.
    by rewrite mul1r in hProduct.
  have hTriangle:=ler_normD (f k x-mid k x) (mid k x).
  rewrite subrK in hTriangle.
  have hRecip:(k.+1%:R:R)^-1<=1 by rewrite invf_le1 ?ltr0n // ler1n.
  rewrite /H [`|F x|+1]addrC;apply:(le_trans hTriangle).
  apply:lerD;[exact:le_trans hError hRecip|exact:hMidBound].
have hPointwise x:extended_order_limit (fun k=>(f k x)%:E) (g x)%:E.
  have hEventually:exists N,forall k,(N<=k)%N->mid k x=g x.
    case:(pselect (A x))=>hx.
    - exists 0%N=>k _.
      have hRamp:=@current_sublevel_ramp_on R k r (u (set_val x)) hx.
      by rewrite /mid /g /F hRamp (characteristic_on_set hChi hx) scale1r mul1r.
    - have hOff:r<u (set_val x) by rewrite ltNge;apply/negP;exact:hx.
      have [N hN]:=@current_sublevel_ramp_eventually_off R r (u (set_val x)) hOff.
      exists N=>k hk.
      by rewrite /mid /g /F (hN k hk) (characteristic_off_set hChi hx)
        scale0r mul0r -pairing_rightE linear0.
  have hMidLimit:extended_order_limit (fun k=>(mid k x)%:E) (g x)%:E.
    have [N hN]:=hEventually;split.
    - by move=>c hc;exists N=>k hk;rewrite (hN k hk).
    - by move=>c hc;exists N=>k hk;rewrite (hN k hk).
  have hErrorLimit:extended_order_limit (fun k=>(f k x-mid k x)%:E) (0:R)%:E.
    apply:(@real_integral_error_comparison_limit R
      (fun k=>f k x-mid k x) (fun k=>(k.+1%:R)^-1) 0
      _ (@reciprocal_natural_order_limit R))=>k.
    by rewrite subr0;exact:hErrorBound.
  have hSum:extended_order_limit (fun k=>((f k x-mid k x)+mid k x)%:E)
      (0+g x)%:E:=
    @real_finite_order_limit_sum R (fun k=>f k x-mid k x) (fun k=>mid k x)
      0 (g x) hErrorLimit hMidLimit.
  have hRewrite:(fun k=>((f k x-mid k x)+mid k x)%:E)=(fun k=>(f k x)%:E).
    apply:funext=>k;by rewrite subrK.
  by rewrite hRewrite add0r in hSum.
have [a [ha hMassValue]]:=current_finite_mass_value hMass.
have hTotal:mu setT=a%:E.
  by rewrite -(@current_represented_mass_total R h2 n m U hU T hT) hMassValue.
have hAbsolute:is_measure_summable mu (real_total_integrand (fun x=>`|F x|)).
  apply:(@summable_real_absolute R UT mu hm F).
  exists (action T phi);exact:hOriginal.
have hOne:is_measure_summable mu (real_total_integrand (fun _:UT=>1:R)).
  exists (1*a)%R.
  apply:(@measure_integral_graph_equivalent R UT mu _ _ _ _
    (@finite_measure_constant_integral R UT mu hm a 1 hTotal))=>x y.
  exact:iff_sym (real_total_integrand_graph (fun _:UT=>1:R) x y).
have hDominator:=@summable_real_add R UT mu hm (fun x=>`|F x|) (fun _=>1)
  hAbsolute hOne.
exact:(@real_pointwise_dominated_known_integral_limit R UT mu hm f g H
  (fun k=>action T (P k)) (action RCut phi) hDominator hIntegrals hLimit
  hBound hPointwise).
Qed.

End CurrentSublevelRestrictionLimit.

Section NormalSublevelRestrictionLinear.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation DT:=(@current_test_space R h2 n U hU m).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variables T S:C.
Hypothesis hT:@is_normal_current R h2 n U hU m T.
Hypothesis hS:@is_normal_current R h2 n U hU m S.
Variable b:R.
Local Notation A:=(@current_slice_closed_sublevel R n U u).

(** Source for [current_sublevel_restriction_normal_linear]: for normal
    currents the restriction to {x: u(x)<=r} is linear in the current,
    whichever representation witnesses are used.  Federer uses this
    tacitly when he restricts T=(T-dS)+dS to {u<=r} in 4.2.1, p. 396; the
    restriction is that of 4.1.7, p. 356. *)
Theorem current_sublevel_restriction_normal_linear r
    (hTR:@is_integration_representable_current R h2 n m U hU T)
    (hSR:@is_integration_representable_current R h2 n m U hU S)
    (hSumR:@is_integration_representable_current R h2 n m U hU (b*:T+S)):
  @current_measurable_restriction R h2 n m U hU (b*:T+S) hSumR (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m
      (b*:T+S) hSumR r)=
  b*: @current_measurable_restriction R h2 n m U hU T hTR (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hTR r)+
  @current_measurable_restriction R h2 n m U hU S hSR (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m S hSR r).
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
have hSumNormal:=@normal_current_linear R h2 n U hU m b T S hT hS.
have hFiniteT:=@compact_represented_current_finite_mass R h2 n m U hU T hTR hT.2.
have hFiniteS:=@compact_represented_current_finite_mass R h2 n m U hU S hSR hS.2.
have hFiniteSum:=@compact_represented_current_finite_mass R h2 n m U hU
  (b*:T+S) hSumR hSumNormal.2.
have [P hP]:=@current_sublevel_test_approximation_exists R h2 n m U hU u hu r phi.
have hTP:=@current_sublevel_restriction_limit R h2 n m U hU u hu T hTR
  hFiniteT r phi P hP.
have hSP:=@current_sublevel_restriction_limit R h2 n m U hU u hu S hSR
  hFiniteS r phi P hP.
have hSumP:=@current_sublevel_restriction_limit R h2 n m U hU u hu
  (b*:T+S) hSumR hFiniteSum r phi P hP.
have hLinearLimit:=@real_finite_order_limit_linear R
  (fun k=>@current_value R h2 n U hU m T (P k))
  (fun k=>@current_value R h2 n U hU m S (P k))
  (@current_value R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hTR (A r)
      (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hTR r)) phi)
  (@current_value R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU S hSR (A r)
      (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m S hSR r)) phi)
  b hTP hSP.
have hPoint k:@current_value R h2 n U hU m (b*:T+S) (P k)=
    b*(@current_value R h2 n U hU m T (P k))+@current_value R h2 n U hU m S (P k).
  exact:(linearP (@current_point_evaluation R h2 n m U hU (P k)) b T S).
have hSequence:(fun k=>(@current_value R h2 n U hU m (b*:T+S) (P k))%:E)=
    (fun k=>(b*(@current_value R h2 n U hU m T (P k))+
      @current_value R h2 n U hU m S (P k))%:E).
  apply:funext=>k;by rewrite hPoint.
rewrite hSequence in hSumP.
have hEqual:=EFin_inj (extended_order_limit_unique hSumP hLinearLimit).
rewrite hEqual.
exact:esym (linearP (@current_point_evaluation R h2 n m U hU phi)
  b (@current_measurable_restriction R h2 n m U hU T hTR (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hTR r))
  (@current_measurable_restriction R h2 n m U hU S hSR (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m S hSR r))).
Qed.

End NormalSublevelRestrictionLinear.

Section MeasurableRestrictionCongruence.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Variable A:set UT.

(** Source for [current_measurable_restriction_congruence]: the
    restriction "T L A" of Federer 4.1.7, p. 356, depends on T and A only;
    equal currents have equal restrictions, whichever witnesses are used.
    Auxiliary for the restriction of T=(T-dS)+dS in 4.2.1, p. 396. *)
Lemma current_measurable_restriction_congruence (T S:C)
    (hT:@is_integration_representable_current R h2 n m U hU T)
    (hS:@is_integration_representable_current R h2 n m U hU S)
    (hAT:measure_measurable (@NormalisedCurrent.measure R h2 n m U hU T hT) A)
    (hAS:measure_measurable (@NormalisedCurrent.measure R h2 n m U hU S hS) A):
  T=S->@current_measurable_restriction R h2 n m U hU T hT A hAT=
    @current_measurable_restriction R h2 n m U hU S hS A hAS.
Proof.
move=>hEqual;subst S.
have hProofT:hT=hS:=Prop_irrelevance _ _.
subst hS.
have hProofA:hAT=hAS:=Prop_irrelevance _ _.
by rewrite hProofA.
Qed.

End MeasurableRestrictionCongruence.

Section ExtendedCurrentNormFacts.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation M:=(@CurrentMass.value R h2 n m U hU).

(** Source for [current_mass_negate]: M(-T)=M(T), also when the mass is
    infinite; the mass is that of Federer 4.1.7, p. 358.  It is used for
    the term -<S,u,r+> in the proof of the two integral inequalities of
    4.2.1, p. 396. *)
Lemma current_mass_negate (T:C):M (-T)=M T.
Proof.
case:(ltP (M T) (+oo)%E)=>hFinite;first exact:current_finite_mass_negation.
case:(ltP (M (-T)) (+oo)%E)=>hNegFinite.
- have hNegNeg:M (- -T)=M (-T):=current_finite_mass_negation hNegFinite.
  have hBack:(M T< +oo)%E by rewrite -[T]opprK hNegNeg.
  by have:=lt_le_trans hBack hFinite;rewrite ltxx.
- have hInf:M T=+oo%E by apply/eqP;rewrite eq_le hFinite leey.
  have hNegInf:M (-T)=+oo%E by apply/eqP;rewrite eq_le hNegFinite leey.
  by rewrite hInf hNegInf.
Qed.

Variable K:smooth_compact_set hNX U.
Local Notation F:=(@current_flat_norm R h2 n m U hU K).
Local Notation action:=(@current_value R h2 n U hU m).

(** Source for [current_flat_norm_triangle]: the triangle inequality for
    the flat seminorm F_K of Federer 4.1.12, p. 367, also for infinite
    values.  It is used to bound F_K of the three-term decomposition of
    T restricted to {u<=r} in 4.2.1, p. 396. *)
Lemma current_flat_norm_triangle (S T:C):(F ((S+T)%R)<=F S+F T)%E.
Proof.
have hNS:(0<=F S)%E:=@current_flat_dual_nonnegative R h2 n m U hU K (action S).
have hNT:(0<=F T)%E:=@current_flat_dual_nonnegative R h2 n m U hU K (action T).
case:(ltP (F S) (+oo)%E)=>hFiniteS;last first.
  apply:(le_trans (leey _));apply:(le_trans hFiniteS);exact:leeDl hNT.
case:(ltP (F T) (+oo)%E)=>hFiniteT;first exact:current_flat_finite_triangle.
apply:(le_trans (leey _));apply:(le_trans hFiniteT);exact:leeDr hNS.
Qed.

End ExtendedCurrentNormFacts.

Section CurrentSublevelRestrictionMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(@current_space R h2 n U hU m).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:C.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.

(** Source for [current_sublevel_restriction_mass_le]: the bound
    M(T L {x: u(x)<=r}) <= M(T), from M(T L A)=||T||(A), Federer 4.1.7,
    p. 358.  It bounds the first two terms in the proof of the second
    integral inequality of 4.2.1, p. 396. *)
Theorem current_sublevel_restriction_mass_le r:
  (@CurrentMass.value R h2 n m U hU
    (@current_measurable_restriction R h2 n m U hU T hT
      (@current_slice_closed_sublevel R n U u r)
      (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hT r))<=
  @CurrentMass.value R h2 n m U hU T)%E.
Proof.
rewrite (@current_measurable_restriction_mass R h2 n m U hU T hT
  (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m T hT r)).
rewrite (@current_represented_mass_total R h2 n m U hU T hT).
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n m U hU T hT)).
exact:(@measure_mono R (current_domain R n U) _ hm _ _ (@subsetT _ _)).
Qed.

End CurrentSublevelRestrictionMass.

Section CurrentSlicePlusCongruence.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(@current_space R h2 n U hU m.+1).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable r:R.

(** Source for [current_slice_plus_congruence]: the slice <T,u,r+> of
    Federer 4.2.1, p. 395, depends on T, u and r only; equal currents have
    equal slices, whichever representation witnesses are used.  Auxiliary
    for the slice of T=(T-dS)+dS on p. 396. *)
Lemma current_slice_plus_congruence (T S:C)
    (hT:@is_integration_representable_current R h2 n m.+1 U hU T)
    (hBT:@is_integration_representable_current R h2 n m U hU
      (@current_boundary R h2 n m U hU T))
    (hS:@is_integration_representable_current R h2 n m.+1 U hU S)
    (hBS:@is_integration_representable_current R h2 n m U hU
      (@current_boundary R h2 n m U hU S)):
  T=S->@current_slice_plus R h2 n m U hU u hu T hT hBT r=
    @current_slice_plus R h2 n m U hU u hu S hS hBS r.
Proof.
move=>hEqual;subst S.
have hProofT:hT=hS:=Prop_irrelevance _ _.
have hProofB:hBT=hBS:=Prop_irrelevance _ _.
by rewrite hProofT hProofB.
Qed.

End CurrentSlicePlusCongruence.

Section NormalCurrentSliceLinear.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(@current_space R h2 n U hU m.+1).
Local Notation bd:=(@current_boundary R h2 n m U hU).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variables T S:C.
Hypothesis hT:@is_normal_current R h2 n U hU m.+1 T.
Hypothesis hS:@is_normal_current R h2 n U hU m.+1 S.
Variable b:R.
Local Notation A:=(@current_slice_closed_sublevel R n U u).

(** Source for [current_slice_plus_normal_linear]: for normal currents the
    slice <T,u,r+> of Federer 4.2.1, p. 395, is linear in T, whichever
    representation witnesses are used.  Federer uses this tacitly in the
    identity "<T,u,r+> = <T-dS,u,r+> - d<S,u,r+>" of p. 396. *)
Theorem current_slice_plus_normal_linear r
    (hTR:@is_integration_representable_current R h2 n m.+1 U hU T)
    (hBTR:@is_integration_representable_current R h2 n m U hU (bd T))
    (hSR:@is_integration_representable_current R h2 n m.+1 U hU S)
    (hBSR:@is_integration_representable_current R h2 n m U hU (bd S))
    (hSumR:@is_integration_representable_current R h2 n m.+1 U hU (b*:T+S))
    (hBSumR:@is_integration_representable_current R h2 n m U hU
      (bd (b*:T+S))):
  @current_slice_plus R h2 n m U hU u hu (b*:T+S) hSumR hBSumR r=
  b*: @current_slice_plus R h2 n m U hU u hu T hTR hBTR r+
  @current_slice_plus R h2 n m U hU u hu S hSR hBSR r.
Proof.
have hBT:=@normal_current_boundary R h2 n U hU m T hT.
have hBS:=@normal_current_boundary R h2 n U hU m S hS.
have hBC:@is_integration_representable_current R h2 n m U hU (b*:bd T+bd S):=
  (@normal_current_linear R h2 n U hU m b (bd T) (bd S) hBT hBS).1.1.
have hFirst:=@current_sublevel_restriction_normal_linear R h2 n m.+1 U hU u hu
  T S hT hS b r hTR hSR hSumR.
have hSecond:=@current_sublevel_restriction_normal_linear R h2 n m U hU u hu
  (bd T) (bd S) hBT hBS b r hBTR hBSR hBC.
have hBoundaryEq:bd (b*:T+S)=b*:bd T+bd S by rewrite linearP.
have hRename:=@current_measurable_restriction_congruence R h2 n m U hU (A r)
  (bd (b*:T+S)) (b*:bd T+bd S) hBSumR hBC
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m
    (bd (b*:T+S)) hBSumR r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m
    (b*:bd T+bd S) hBC r) hBoundaryEq.
rewrite !current_slice_plus_closed_sublevel_form hFirst hRename hSecond linearP.
exact:current_slice_linear_difference.
Qed.

End NormalCurrentSliceLinear.

Section NormalCurrentSliceDecomposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variables T Q:C m.+1.
Variable S:C m.+2.
Hypothesis hT:@is_normal_current R h2 n U hU m.+1 T.
Hypothesis hQ:@is_normal_current R h2 n U hU m.+1 Q.
Hypothesis hS:@is_normal_current R h2 n U hU m.+2 S.
Hypothesis hDecomposition:T=Q+@current_boundary R h2 n m.+1 U hU S.
Local Notation A:=(@current_slice_closed_sublevel R n U u).

(** Source for [normal_current_slice_boundary_decomposition]: Federer
    4.2.1, p. 396, first displayed identity after the two integral
    inequalities: "<T,u,r+> = <T-dS,u,r+> - d<S,u,r+>" for all S in
    N_{m+1,K}(R^n) and r in R.  Here Q stands for T-dS; the degree of T is
    m.+1 and that of S is m.+2. *)
Theorem normal_current_slice_boundary_decomposition r:
  @current_slice_plus R h2 n m U hU u hu T hT.1.1 hT.1.2 r=
  @current_slice_plus R h2 n m U hU u hu Q hQ.1.1 hQ.1.2 r-
  @current_boundary R h2 n m U hU
    (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1 hS.1.2 r).
Proof.
have hBS:=@normal_current_boundary R h2 n U hU m.+1 S hS.
have hSum:=@normal_current_linear R h2 n U hU m.+1 1 Q
  (@current_boundary R h2 n m.+1 U hU S) hQ hBS.
have hNormalized:T = 1 *: Q+@current_boundary R h2 n m.+1 U hU S by rewrite scale1r.
have hLinear:=@current_slice_plus_normal_linear R h2 n m U hU u hu Q
  (@current_boundary R h2 n m.+1 U hU S) hQ hBS 1 r
  hQ.1.1 hQ.1.2 hS.1.2 hBS.1.2 hSum.1.1 hSum.1.2.
have hFirst:=@current_slice_plus_congruence R h2 n m U hU u hu r T
  (1*:Q+@current_boundary R h2 n m.+1 U hU S)
  hT.1.1 hT.1.2 hSum.1.1 hSum.1.2 hNormalized.
have hBoundarySlice:=@current_boundary_slice_plus R h2 n m U hU u hu
  S hS.1.1 hS.1.2 r.
rewrite hFirst hLinear scale1r hBoundarySlice opprK.
congr (_+_).
exact:(@current_slice_plus_congruence R h2 n m U hU u hu r _ _ _ _ _ _ erefl).
Qed.

(** Source for [normal_current_sublevel_boundary_decomposition]: Federer
    4.2.1, p. 396, second displayed identity after the two integral
    inequalities: "T L {x: u(x)<=r} = (T-dS) L {x: u(x)<=r} +
    d[S L {x: u(x)<=r}] - <S,u,r+>".  Here Q stands for T-dS. *)
Theorem normal_current_sublevel_boundary_decomposition r:
  @current_measurable_restriction R h2 n m.+1 U hU T hT.1.1 (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 T hT.1.1 r)=
  @current_measurable_restriction R h2 n m.+1 U hU Q hQ.1.1 (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 Q hQ.1.1 r)+
  @current_boundary R h2 n m.+1 U hU
    (@current_measurable_restriction R h2 n m.+2 U hU S hS.1.1 (A r)
      (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+2 S hS.1.1 r))-
  @current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1 hS.1.2 r.
Proof.
have hBS:=@normal_current_boundary R h2 n U hU m.+1 S hS.
have hSum:=@normal_current_linear R h2 n U hU m.+1 1 Q
  (@current_boundary R h2 n m.+1 U hU S) hQ hBS.
have hNormalized:T = 1 *: Q+@current_boundary R h2 n m.+1 U hU S by rewrite scale1r.
have hLinear:=@current_sublevel_restriction_normal_linear R h2 n m.+1 U hU u hu
  Q (@current_boundary R h2 n m.+1 U hU S) hQ hBS 1 r hQ.1.1 hS.1.2 hSum.1.1.
have hRename:=@current_measurable_restriction_congruence R h2 n m.+1 U hU (A r)
  T (1*:Q+@current_boundary R h2 n m.+1 U hU S) hT.1.1 hSum.1.1
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 T hT.1.1 r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1
    (1*:Q+@current_boundary R h2 n m.+1 U hU S) hSum.1.1 r) hNormalized.
rewrite hRename hLinear scale1r current_slice_plus_closed_sublevel_form.
exact:esym (current_slice_add_sub_cancel _ _ _).
Qed.

End NormalCurrentSliceDecomposition.


Section NormalCurrentSliceFlatBounds.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Local Notation M:=(fun k=>@CurrentMass.value R h2 n k U hU).
Variable K:smooth_compact_set hNX U.
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variables T Q:C m.+1.
Variable S:C m.+2.
Hypothesis hT:@normal_currents_supported_in R h2 n U hU m.+1 K T.
Hypothesis hQ:@normal_currents_supported_in R h2 n U hU m.+1 K Q.
Hypothesis hS:@normal_currents_supported_in R h2 n U hU m.+2 K S.
Hypothesis hDecomposition:T=Q+@current_boundary R h2 n m.+1 U hU S.
Local Notation hBT:=(@normal_current_boundary R h2 n U hU m T hT.1).
Local Notation hBQ:=(@normal_current_boundary R h2 n U hU m Q hQ.1).
Local Notation hBS:=(@normal_current_boundary R h2 n U hU m.+1 S hS.1).
Local Notation A:=(@current_slice_closed_sublevel R n U u).

Theorem normal_current_plus_slice_flat_bound r:
  (@current_flat_norm R h2 n m U hU (current_slice_compact_level K hu r)
    (@current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hBT.1.1 r)<=
  M m (@current_slice_plus R h2 n m U hU u hu Q hQ.1.1.1 hBQ.1.1 r)+
  M m.+1 (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r))%E.
Proof.
pose hSupportT:=@current_slice_plus_compact_level_support R h2 n m U hU K u hu
  T hT.1.1.1 hBT.1.1 hT.2 r.
pose hSupportS:=@current_slice_plus_compact_level_support R h2 n m.+1 U hU K u hu
  S hS.1.1.1 hBS.1.1 hS.2 r.
have hSupportNeg:@current_support R h2 n U hU m.+1
    (-@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r) `<=`
    smooth_compact_carrier (current_slice_compact_level K hu r).
  by rewrite current_support_negate.
pose hCost:=@current_flat_decomposition_lower_bound R h2 n m U hU
  (current_slice_compact_level K hu r)
  (@current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hBT.1.1 r)
  (-@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r)
  hSupportT hSupportNeg.
have hFormula:=@normal_current_slice_boundary_decomposition R h2 n m U hU u hu
  T Q S hT.1 hQ.1 hS.1 hDecomposition r.
have hResidual:
  @current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hBT.1.1 r-
  @current_boundary R h2 n m U hU
    (-@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r)=
  @current_slice_plus R h2 n m U hU u hu Q hQ.1.1.1 hBQ.1.1 r.
  have hBoundaryT:hBT.1.1=hT.1.1.2:=Prop_irrelevance _ _.
  have hBoundaryQ:hBQ.1.1=hQ.1.1.2:=Prop_irrelevance _ _.
  have hBoundaryS:hBS.1.1=hS.1.1.2:=Prop_irrelevance _ _.
  rewrite -hBoundaryT -hBoundaryQ -hBoundaryS in hFormula.
  rewrite linearN opprK hFormula subrK;by [].
have hNegation:=@current_mass_negate R h2 n m.+1 U hU
  (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r).
have hCostEquality:
  @CurrentMass.value R h2 n m U hU
    (@current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hBT.1.1 r-
      @current_boundary R h2 n m U hU
        (-@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r))+
  @CurrentMass.value R h2 n m.+1 U hU
    (-@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r)=
  @CurrentMass.value R h2 n m U hU
    (@current_slice_plus R h2 n m U hU u hu Q hQ.1.1.1 hBQ.1.1 r)+
  @CurrentMass.value R h2 n m.+1 U hU
    (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r).
  by rewrite hResidual hNegation.
rewrite -hCostEquality;exact:hCost.
Qed.

Theorem normal_current_sublevel_slice_flat_bound r:
  (@current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
    (@current_measurable_restriction R h2 n m.+1 U hU T hT.1.1.1 (A r)
      (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 T hT.1.1.1 r))<=
  M m.+1 Q+M m.+2 S+
  M m.+1 (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r))%E.
Proof.
pose hQS:=@current_sublevel_restriction_compact_support R h2 n m.+1 U hU K u hu
  Q hQ.1.1.1 hQ.2 r.
pose hSS:=@current_sublevel_restriction_compact_support R h2 n m.+2 U hU K u hu
  S hS.1.1.1 hS.2 r.
pose QE:=@current_measurable_restriction R h2 n m.+1 U hU Q hQ.1.1.1 (A r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 Q hQ.1.1.1 r).
pose SE:=@current_measurable_restriction R h2 n m.+2 U hU S hS.1.1.1 (A r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+2 S hS.1.1.1 r).
have hBoundarySupport:@current_support R h2 n U hU m.+1
    (@current_boundary R h2 n m.+1 U hU SE) `<=`
    smooth_compact_carrier (current_slice_compact_sublevel K hu r).
  move=>x hx;exact:hSS x (@current_boundary_support_subset R h2 n m.+1 U hU SE x hx).
have hZSupport:@current_support R h2 n U hU m.+1
    (QE+@current_boundary R h2 n m.+1 U hU SE) `<=`
    smooth_compact_carrier (current_slice_compact_sublevel K hu r).
  have h:=@current_support_linear_subset R h2 n m.+1 U hU
    (current_slice_compact_sublevel K hu r) 1 QE
    (@current_boundary R h2 n m.+1 U hU SE) hQS hBoundarySupport.
  by rewrite scale1r in h.
pose hCostZ:=@current_flat_decomposition_lower_bound R h2 n m.+1 U hU
  (current_slice_compact_sublevel K hu r) (QE+@current_boundary R h2 n m.+1 U hU SE)
  SE hZSupport hSS.
have hResidualZ:QE+@current_boundary R h2 n m.+1 U hU SE-
    @current_boundary R h2 n m.+1 U hU SE=QE.
  by rewrite addrK.
have hCostZ':
  ((@current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
    (QE+@current_boundary R h2 n m.+1 U hU SE)) <=
  (M m.+1 QE + M m.+2 SE))%E.
  have hCostZE:M m.+1 (QE+@current_boundary R h2 n m.+1 U hU SE-
    @current_boundary R h2 n m.+1 U hU SE)=M m.+1 QE.
  by rewrite hResidualZ.
  rewrite -hCostZE;exact:hCostZ.
pose SliceS:=@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hBS.1.1 r.
have hSliceLevel:=@current_slice_plus_compact_level_support R h2 n m.+1 U hU K u hu
  S hS.1.1.1 hBS.1.1 hS.2 r.
have hSliceSub:@current_support R h2 n U hU m.+1 SliceS `<=`
    smooth_compact_carrier (current_slice_compact_sublevel K hu r).
  move=>x hx;have h:=hSliceLevel x hx;split;first exact:h.1.
  change (u x<=r);move:(h.2)=>->;exact:lexx.
have hNegSupport:@current_support R h2 n U hU m.+1 (-SliceS) `<=`
    smooth_compact_carrier (current_slice_compact_sublevel K hu r).
  by rewrite current_support_negate.
have hCostNeg:=@current_flat_norm_le_mass R h2 n m.+1 U hU
  (current_slice_compact_sublevel K hu r) (-SliceS) hNegSupport.
have hCostNeg':
  ((@current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
    (-SliceS)) <= M m.+1 SliceS)%E.
  have hNegation:=@current_mass_negate R h2 n m.+1 U hU SliceS.
  rewrite -hNegation;exact:hCostNeg.
have hTriangle:=@current_flat_norm_triangle R h2 n m.+1 U hU
  (current_slice_compact_sublevel K hu r) (QE+@current_boundary R h2 n m.+1 U hU SE)
  (-SliceS).
have hFormula:=@normal_current_sublevel_boundary_decomposition R h2 n m U hU u hu
  T Q S hT.1 hQ.1 hS.1 hDecomposition r.
have hBoundaryS:hBS.1.1=hS.1.1.2:=Prop_irrelevance _ _.
rewrite -hBoundaryS in hFormula.
change (@current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
  (@current_measurable_restriction R h2 n m.+1 U hU T hT.1.1.1 (A r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 T hT.1.1.1 r))<=
  M m.+1 Q+M m.+2 S+M m.+1 SliceS)%E.
rewrite hFormula.
change (@current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
  ((QE+@current_boundary R h2 n m.+1 U hU SE)+(-SliceS))<=
  M m.+1 Q+M m.+2 S+M m.+1 SliceS)%E.
apply:le_trans;first exact:hTriangle.
apply:(le_trans (leeD hCostZ' hCostNeg')).
have hMassQ:=@current_sublevel_restriction_mass_le R h2 n m.+1 U hU u hu Q hQ.1.1.1 r.
have hMassS:=@current_sublevel_restriction_mass_le R h2 n m.+2 U hU u hu S hS.1.1.1 r.
exact:leeD (leeD hMassQ hMassS) (lexx _).
Qed.

End NormalCurrentSliceFlatBounds.

Section NormalCurrentMinimumSliceFlatBounds.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Local Notation M:=(fun k=>@CurrentMass.value R h2 n k U hU).
Variable K:smooth_compact_set hNX U.
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable T:C m.+1.
Hypothesis hT:@normal_currents_supported_in R h2 n U hU m.+1 K T.
Local Notation hBT:=(@normal_current_boundary R h2 n U hU m T hT.1).
Local Notation A:=(@current_slice_closed_sublevel R n U u).

Theorem normal_current_minimum_slice_flat_bounds:
  exists Q:C m.+1,exists S:C m.+2,
  exists hQ:@normal_currents_supported_in R h2 n U hU m.+1 K Q,
  exists hS:@normal_currents_supported_in R h2 n U hU m.+2 K S,
    T=Q+@current_boundary R h2 n m.+1 U hU S /\
    (M m.+1 Q+M m.+2 S=@current_flat_norm R h2 n m.+1 U hU K T)%E /\
    forall r,
      (@current_flat_norm R h2 n m U hU (current_slice_compact_level K hu r)
        (@current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hBT.1.1 r)<=
      M m (@current_slice_plus R h2 n m U hU u hu Q
        hQ.1.1.1
        (@normal_current_boundary R h2 n U hU m Q
          hQ.1).1.1 r)+
      M m.+1 (@current_slice_plus R h2 n m.+1 U hU u hu S
        hS.1.1.1
        (@normal_current_boundary R h2 n U hU m.+1 S
          hS.1).1.1 r))%E /\
      (@current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
        (@current_measurable_restriction R h2 n m.+1 U hU T hT.1.1.1 (A r)
          (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 T hT.1.1.1 r))<=
      M m.+1 Q+M m.+2 S+
      M m.+1 (@current_slice_plus R h2 n m.+1 U hU u hu S
        hS.1.1.1
        (@normal_current_boundary R h2 n U hU m.+1 S
          hS.1).1.1 r))%E.
Proof.
have [Q [S [hQ [hS [hDecomposition hCost]]]]]:=
  @normal_current_flat_minimum_pair R h2 n m.+1 U hU K T hT.
exists Q,S,hQ,hS;split;first exact:hDecomposition;split;first exact:hCost.
move=>r;pose hBQ:=@normal_current_boundary R h2 n U hU m Q hQ.1.
pose hBS:=@normal_current_boundary R h2 n U hU m.+1 S hS.1.
split.
- exact:(@normal_current_plus_slice_flat_bound R h2 n m U hU K u hu T Q S
    hT hQ hS hDecomposition r).
- exact:(@normal_current_sublevel_slice_flat_bound R h2 n m U hU K u hu T Q S
    hT hQ hS hDecomposition r).
Qed.


End NormalCurrentMinimumSliceFlatBounds.

Section LebesgueUpperIntegralAssembly.
Variable R:realType.
Local Open Scope ereal_scope.
Local Notation L1:=(@lebesgue_scalar_measure R).

(** Source for [current_slice_lebesgue_upper_pair_bound]: a pointwise bound
    by a sum and upper bounds for its two summands give the same bound for
    the sum.  Opposite infinities are excluded by the two finite hypotheses. *)
Lemma current_slice_lebesgue_upper_pair_bound
    (D:set R) (F G H:R->\bar R) (g : \bar R) (h : \bar R):
  (forall r:R,(F r<=G r+H r)%E)->
  (forall r:R,(0<=G r)%E)->(forall r:R,(0<=H r)%E)->
  (measure_subset_upper_integral L1 D (partial_function_total G)<=g)%E->
  (measure_subset_upper_integral L1 D (partial_function_total H)<=h)%E->
  (g < +oo)%E -> (h < +oo)%E ->
  (measure_subset_upper_integral L1 D (partial_function_total F)<=g+h)%E.
Proof.
move=>hPoint hGNonneg hHNonneg hGB hHB hGFin hHFin.
pose F0:=partial_function_zero_extension (0:extended_real_line R) D
  (partial_function_total F).
pose G0:=partial_function_zero_extension (0:extended_real_line R) D
  (partial_function_total G).
pose H0:=partial_function_zero_extension (0:extended_real_line R) D
  (partial_function_total H).
have hL:=lebesgue_scalar_is_measure R.
have hGU:(measure_upper_integral L1 G0< +oo)%E:=le_lt_trans hGB hGFin.
have hHU:(measure_upper_integral L1 H0< +oo)%E:=le_lt_trans hHB hHFin.
have hDefined:extended_add (measure_upper_integral L1 G0)
  (measure_upper_integral L1 H0)=
  Some (measure_upper_integral L1 G0+measure_upper_integral L1 H0).
  by rewrite /extended_add ltpinfty_adde_def.
have hFiniteSum:(measure_upper_integral L1 G0+
  measure_upper_integral L1 H0< +oo)%E:=lte_add_pinfty hGU hHU.
have hSub:=@measure_upper_integral_subadditive R (real_line_metric R) L1 hL
  G0 H0 _ hDefined hFiniteSum.
have hMono:(measure_upper_integral L1 F0<=
  measure_upper_integral L1 (partial_extended_function_add G0 H0))%E.
  apply:(@measure_upper_integral_monotone R (real_line_metric R) L1 hL
    F0 (partial_extended_function_add G0 H0)).
  apply:(@measure_almost_everywhere_mono R (real_line_metric R) L1 hL setT
    _ _ (measure_almost_everywhere_true hL))=>r _.
  case:(pselect (D r))=>hr.
  - exists (F r),(G r+H r);split.
    + apply/partial_function_zero_extension_graph;left;by split.
    + split;last exact:hPoint r.
      apply/partial_extended_function_add_graph;exists (G r),(H r).
      split.
      * apply/partial_function_zero_extension_graph;left;by split.
      * split.
        -- apply/partial_function_zero_extension_graph;left;by split.
        -- by rewrite /extended_add (ge0_adde_def (hGNonneg r) (hHNonneg r)).
  - exists 0,0;split.
    + apply/partial_function_zero_extension_graph;right;by split.
    + split;last exact:lexx.
      apply/partial_extended_function_add_graph;exists 0,0.
      split.
      * apply/partial_function_zero_extension_graph;right;by split.
      * split.
        -- apply/partial_function_zero_extension_graph;right;by split.
        -- rewrite /extended_add adde0.
           have hz : (0 : \bar R) +? 0 := ge0_adde_def (lexx 0) (lexx 0).
           by rewrite hz.
apply:le_trans;first exact:hMono.
apply:le_trans;first exact:hSub.
by apply:leeD;[exact:hGB|exact:hHB].
Qed.

(** Source for [current_slice_lebesgue_upper_constant]: the upper integral of
    a nonnegative constant is the constant times the measure of its domain. *)
Lemma current_slice_lebesgue_upper_constant (D:set R) (c : \bar R):
  measure_measurable L1 D->(0<=c)%E->
  measure_subset_upper_integral L1 D
    (partial_function_total (fun _ : R=>c))=c*L1 D.
Proof.
move=>hD hc.
have hL:=lebesgue_scalar_is_measure R.
have hInt:=@measure_nonnegative_constant_subset_integral R (real_line_metric R)
  L1 D c hL hD hc.
exact:measure_upper_integral_unique
  (measure_upper_integral_specification L1 _) hInt.2.1.
Qed.

End LebesgueUpperIntegralAssembly.

Section CurrentSliceFlatIntegralBounds.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable K:smooth_compact_set hNX U.
Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable T:C m.+1.
Hypothesis hT:@normal_currents_supported_in R h2 n U hU m.+1 K T.
Local Notation M:=(fun k=>@CurrentMass.value R h2 n k U hU).
Local Notation L:=(metric_lipschitz_constant hLip).
Local Notation L1:=(@lebesgue_scalar_measure R).

Let hu:continuous (u:XT->real_line_metric R):=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).

(** Source for [current_slice_plus_restricted_flat_upper_integral]: the first
    improper upper-integral estimate on p.396 of Federer 4.2.1.  The compact
    index is literally K intersect the level set at every real level. *)
Theorem current_slice_plus_restricted_flat_upper_integral:
  (measure_subset_upper_integral L1 setT
    (partial_function_total (fun r:R=>
      @current_flat_norm R h2 n m U hU (current_slice_compact_level K hu r)
        (@current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hT.1.1.2 r)))<=
  L%:E*@current_flat_norm R h2 n m.+1 U hU K T)%E.
Proof.
have [Q [S [hQ [hS [hDecomposition [hCost hBounds]]]]]]:=
  @normal_current_minimum_slice_flat_bounds R h2 n m U hU K u hu T hT.
pose hBQ:=@normal_current_boundary R h2 n U hU m Q hQ.1.
pose hBS:=@normal_current_boundary R h2 n U hU m.+1 S hS.1.
pose hBT:=@normal_current_boundary R h2 n U hU m T hT.1.
have hPQ:hBQ.1.1=hQ.1.1.2:=Prop_irrelevance _ _.
have hPS:hBS.1.1=hS.1.1.2:=Prop_irrelevance _ _.
have hPT:hBT.1.1=hT.1.1.2:=Prop_irrelevance _ _.
rewrite hPQ hPS hPT in hBounds.
pose muQ:=@NormalisedCurrent.measure R h2 n m.+1 U hU Q hQ.1.1.1.
pose muS:=@NormalisedCurrent.measure R h2 n m.+2 U hU S hS.1.1.1.
pose F:=fun r:R=>@current_flat_norm R h2 n m U hU
  (current_slice_compact_level K hu r)
  (@current_slice_plus R h2 n m U hU u hu T hT.1.1.1 hT.1.1.2 r).
pose G:=fun r:R=>M m
  (@current_slice_plus R h2 n m U hU u hu Q hQ.1.1.1 hQ.1.1.2 r).
pose H:=fun r:R=>M m.+1
  (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hS.1.1.2 r).
have hWholeI:current_slice_monotone_extended_interval (-oo)%E (+oo)%E=[set: R].
  apply/seteqP;split=>r _;first by [].
  by rewrite /current_slice_monotone_extended_interval /= ltNyr ltry.
have hWholeB:current_slice_monotone_extended_band
  (fun x:UT=>u (set_val x)) (-oo)%E (+oo)%E=[set: UT].
  apply/seteqP;split=>x _;first by [].
  by rewrite /current_slice_monotone_extended_band /= ltNyr ltry.
have hQMass:=@current_slice_plus_extended_interval_upper_integral
  R h2 n m U hU u hLip Q hQ.1 (-oo) (+oo).
have hSMass:=@current_slice_plus_extended_interval_upper_integral
  R h2 n m.+1 U hU u hLip S hS.1 (-oo) (+oo).
rewrite hWholeI hWholeB in hQMass hSMass.
change (is_true (measure_subset_upper_integral L1 setT (partial_function_total G)<=
  L%:E*muQ setT)%E) in hQMass.
change (is_true (measure_subset_upper_integral L1 setT (partial_function_total H)<=
  L%:E*muS setT)%E) in hSMass.
pose hmQ:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU Q hQ.1.1.1)).
pose hmS:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+2 U hU S hS.1.1.1)).
have hTotalQ:(muQ setT< +oo)%E.
  have hMass:=@compact_represented_current_finite_mass
    R h2 n m.+1 U hU Q hQ.1.1.1 hQ.1.2.
  by rewrite /muQ -(@current_represented_mass_total R h2 n m.+1 U hU Q hQ.1.1.1).
have hTotalS:(muS setT< +oo)%E.
  have hMass:=@compact_represented_current_finite_mass
    R h2 n m.+2 U hU S hS.1.1.1 hS.1.2.
  by rewrite /muS -(@current_represented_mass_total R h2 n m.+2 U hU S hS.1.1.1).
have hQNum:muQ setT \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hmQ setT)).
have hSNum:muS setT \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hmS setT)).
have hGFin:(L%:E*muQ setT< +oo)%E.
  by rewrite -(fineK hQNum) -EFinM;exact:ltry.
have hHFin:(L%:E*muS setT< +oo)%E.
  by rewrite -(fineK hSNum) -EFinM;exact:ltry.
have hPoint r:(F r<=G r+H r)%E:=(hBounds r).1.
have hGNonneg r:(0<=G r)%E:=current_mass_nonnegative _.
have hHNonneg r:(0<=H r)%E:=current_mass_nonnegative _.
have hBound:=@current_slice_lebesgue_upper_pair_bound R setT F G H
  (L%:E*muQ setT) (L%:E*muS setT) hPoint hGNonneg hHNonneg hQMass hSMass
  hGFin hHFin.
rewrite /muQ /muS -(@current_represented_mass_total R h2 n m.+1 U hU Q hQ.1.1.1)
  -(@current_represented_mass_total R h2 n m.+2 U hU S hS.1.1.1) in hBound.
by rewrite -(ge0_muleDr _ (@current_mass_nonnegative R h2 n m.+1 U hU Q)
  (@current_mass_nonnegative R h2 n m.+2 U hU S)) hCost in hBound.
Qed.

(** Source for [current_sublevel_restricted_flat_upper_integral]: the second
    strict finite-interval upper-integral estimate on p.396 of Federer 4.2.1.
    The compact index is literally K intersect the closed sublevel. *)
Theorem current_sublevel_restricted_flat_upper_integral a b:(a<b)%R->
  (measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (fun r:R=>
      @current_flat_norm R h2 n m.+1 U hU (current_slice_compact_sublevel K hu r)
        (@current_measurable_restriction R h2 n m.+1 U hU T hT.1.1.1
          (@current_slice_closed_sublevel R n U u r)
          (@current_slice_closed_sublevel_measurable R h2 n U hU u hu
            m.+1 T hT.1.1.1 r))))<=
  (b-a+L)%:E*@current_flat_norm R h2 n m.+1 U hU K T)%E.
Proof.
move=>hab.
have [Q [S [hQ [hS [hDecomposition [hCost hBounds]]]]]]:=
  @normal_current_minimum_slice_flat_bounds R h2 n m U hU K u hu T hT.
pose hBS:=@normal_current_boundary R h2 n U hU m.+1 S hS.1.
have hPS:hBS.1.1=hS.1.1.2:=Prop_irrelevance _ _.
rewrite hPS in hBounds.
pose muS:=@NormalisedCurrent.measure R h2 n m.+2 U hU S hS.1.1.1.
pose F:=fun r:R=>@current_flat_norm R h2 n m.+1 U hU
  (current_slice_compact_sublevel K hu r)
  (@current_measurable_restriction R h2 n m.+1 U hU T hT.1.1.1
    (@current_slice_closed_sublevel R n U u r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 T hT.1.1.1 r)).
pose H:=fun r:R=>M m.+1
  (@current_slice_plus R h2 n m.+1 U hU u hu S hS.1.1.1 hS.1.1.2 r).
have hSMass:=@current_slice_plus_open_interval_upper_integral
  R h2 n m.+1 U hU u hLip S hS.1 a b.
change (is_true (measure_subset_upper_integral L1 `]a,b[ (partial_function_total H)<=
  L%:E*muS (current_slice_monotone_between
    (fun x:UT=>u (set_val x)) a b))%E) in hSMass.
pose hmS:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+2 U hU S hS.1.1.1)).
have hTotalS:(muS setT< +oo)%E.
  have hMass:=@compact_represented_current_finite_mass
    R h2 n m.+2 U hU S hS.1.1.1 hS.1.2.
  by rewrite /muS -(@current_represented_mass_total R h2 n m.+2 U hU S hS.1.1.1).
have hMassQ:(M m.+1 Q< +oo)%E:=@compact_represented_current_finite_mass
  R h2 n m.+1 U hU Q hQ.1.1.1 hQ.1.2.
have hMassS:(M m.+2 S< +oo)%E:=@compact_represented_current_finite_mass
  R h2 n m.+2 U hU S hS.1.1.1 hS.1.2.
have hCF:(M m.+1 Q+M m.+2 S< +oo)%E:=lte_add_pinfty hMassQ hMassS.
have hCNum:M m.+1 Q+M m.+2 S \is a fin_num.
  by rewrite (ge0_fin_numE (adde_ge0 (current_mass_nonnegative _)
    (current_mass_nonnegative _))).
have hGFin:((M m.+1 Q+M m.+2 S)*(b-a)%:E< +oo)%E.
  by rewrite -(fineK hCNum) -EFinM;exact:ltry.
have hBandLe:(muS (current_slice_monotone_between
  (fun x:UT=>u (set_val x)) a b)<=muS setT)%E.
  exact:(measure_mono hmS (subsetT _)).
have hBandFin:(muS (current_slice_monotone_between
  (fun x:UT=>u (set_val x)) a b)< +oo)%E:=le_lt_trans hBandLe hTotalS.
have hBandNum:muS (current_slice_monotone_between
  (fun x:UT=>u (set_val x)) a b) \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hmS _)).
have hHFin:(L%:E*muS (current_slice_monotone_between
  (fun x:UT=>u (set_val x)) a b)< +oo)%E.
  by rewrite -(fineK hBandNum) -EFinM;exact:ltry.
have hCNonnegative:(0<=M m.+1 Q+M m.+2 S)%E.
  exact:adde_ge0 (current_mass_nonnegative _) (current_mass_nonnegative _).
have hInterval:=lebesgue_open_interval_measurable a b.
have hConstant:=@current_slice_lebesgue_upper_constant R `]a,b[
  (M m.+1 Q+M m.+2 S) hInterval hCNonnegative.
have hConstantLe:(measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (fun _ : R=>(M m.+1 Q+M m.+2 S)%E))<=
  (M m.+1 Q+M m.+2 S)*L1 `]a,b[)%E by rewrite hConstant.
have hLength:=lebesgue_open_interval_length (ltW hab).
have hGFinL:((M m.+1 Q+M m.+2 S)*L1 `]a,b[< +oo)%E by rewrite hLength.
have hPoint r:(F r<=(M m.+1 Q+M m.+2 S)+H r)%E:=(hBounds r).2.
have hBound:=@current_slice_lebesgue_upper_pair_bound R `]a,b[ F
  (fun _ : R=>(M m.+1 Q+M m.+2 S)%E) H
  ((M m.+1 Q+M m.+2 S)*L1 `]a,b[)
  (L%:E*muS (current_slice_monotone_between (fun x:UT=>u (set_val x)) a b))
  hPoint (fun _ : R=>hCNonnegative) (fun _ : R=>current_mass_nonnegative _)
  hConstantLe hSMass hGFinL hHFin.
rewrite hLength in hBound.
have hLengthE:(0<=(b-a)%:E)%E by rewrite lee_fin;lra.
have hLE:(0<=L%:E)%E by rewrite lee_fin;exact:metric_lipschitz_constant_nonnegative hLip.
have hMuLe:(muS (current_slice_monotone_between
  (fun x:UT=>u (set_val x)) a b)<=M m.+2 S)%E.
  by rewrite (@current_represented_mass_total R h2 n m.+2 U hU S hS.1.1.1).
have hMul:=lee_wpmul2l hLE hMuLe.
apply:(le_trans hBound).
apply:(le_trans (leeD (lexx _) hMul)).
rewrite -hCost EFinD (ge0_muleDl _ hLengthE hLE).
rewrite [((M m.+1 Q+M m.+2 S)*(b-a)%:E)%E]muleC.
apply:(leeD (lexx _)).
apply:(lee_wpmul2l hLE).
exact:(leeDr _ (@current_mass_nonnegative R h2 n m.+1 U hU Q)).
Qed.

End CurrentSliceFlatIntegralBounds.
