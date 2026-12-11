(** Federer (1969), 4.2.26, p. 424: "Applying the method of 4.2.1 in
    conjunction with 4.2.16 and 4.1.28 one readily verifies that
      int*_a^b F^nu_(C(r))[T restricted {x: u(x) <= r}] dL^1 r
        <= [b - a + Lip(u)] F^nu_K(T)
    whenever T in I_(m,K)(U), u: U -> R is Lipschitzian,
    -oo < a < b < oo and C(r) is a compact subset of U with
      K cap {x: u(x) <= r} c Int C(r) for a < r < b."
    The proof follows 4.2.1, p. 396.  Choose T = A + dS + nu Q with
    A in R_(m,K)(U), S in R_(m+1,K)(U), Q in I_(m,K)(U) and M(A) + M(S)
    close to F^nu_K(T) (FlatChainsModNuSize.v); then S is integral.  For
    every r with M<S,u,r+> < oo,
      T restricted {u <= r} = [A restricted {u <= r} - <S,u,r+>]
        + d[S restricted {u <= r}] + nu [Q restricted {u <= r}],
    and the three currents lie in R_(m,C(r)), R_(m+1,C(r)) and
    F_(m,C(r)), by 4.1.28 (restriction to open sets and the interior
    index) and 4.2.16(2) (d[S restricted {u <= r}] is rectifiable).
    Hence the integrand is at most M(A) + M(S) + M<S,u,r+>, and 4.2.1
    bounds the upper integral of M<S,u,r+> by Lip(u) M(S).
    The function u is Lipschitzian on R^n (a Lipschitzian function on U
    extends with the same constant, 2.10.44); Lip(u) is
    [metric_lipschitz_constant]. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module ereal ring lra.
From Federer Require Import Hom Bilinear ModuleQuotient RealMetricBackground
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingZero ScalarCoefficients CurrentCoefficientNorms
  CurrentScalarProductNorm CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentIntegrationCriterion CurrentMassSealed
  CurrentMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableMultiplierUP CharacteristicRadonLocalIntegral
  CurrentSlicesUP CurrentSliceRelations CurrentSliceFlatError
  CurrentCharacteristicContraction MeasureVectorCharacteristicIntegral
  MeasureLpMembershipUP PartialFunctionUP PartialFunctionBasic
  FlatCurrentMeasurableContraction FlatCurrentsUP FlatCurrentFinite
  FlatCurrentClosure FlatCurrentBoundary FlatCurrentSpaces
  LinearSubspaceRepresentationUP SmoothCompactSet NormalCurrentsUP
  NormalCurrentBoundary NormalCurrentLinear NormalCurrentFiniteMass
  CurrentNormalMass CompactRepresentedCurrentMass CurrentFlatCompactMonotone
  ExtendedRealBounds MeasureUP MeasureBasic MeasureFiniteAdditivity
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CharacteristicFunctionUP
  CharacteristicFunctionSealed.
From Federer Require Import AlternatingPairing PairingLinear
  CurrentCoefficientCompleteness CurrentEvaluation MultivectorDualSealed
  CurrentRepresentableLinear CurrentSupportGeometry CurrentSupportNegate
  CurrentFiniteMassNegation CurrentMassBasic
  CurrentMeasurableRestrictionVariation
  CurrentPointEvaluation CurrentTestOutside MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP PartialZeroExtension PartialExtendedArithmetic
  ExtendedRealPartial ExtendedRealOrderTopology ExtendedRealOrderLimit
  RealFiniteOrderLimitSum MeasureUpperIntegralMonotone
  MeasureUpperIntegralSubadditive MeasureSubsetConstantIntegral
  BorelRegularMeasureUP TopologicalBorel LebesgueScalarMeasure LipschitzUP
  LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  LebesgueIntervalCharacteristics MeasureSubsetIntegral
  CurrentSliceMonotoneIntegral CurrentSliceNormal CurrentSliceFlatLength
  CurrentFiniteMassRepresentation CurrentVariationSubadditive
  TopologicalGroupUP RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionGroups
  AdmissibleDeformationRectifiableIndex FlatChainLocalisationTransfer
  FlatChainsModNuSize.
From Federer Require Import CurveVariationUP CurveArcLength
  CurveJumpVariationLower CurrentSupportLinearUnion CurrentFlatNorm
  CurrentFlatMassComparison NormalCurrentFlatMinimumPair
  CurrentTestSupportValueZero CompactContinuousTestApproximation
  SmoothTestCompactContinuous CompactContinuousFieldMultiplier
  PartialDominatedConvergence ExtendedIncreasingLimitSupremum
  RealSubsetCharacteristicIntegral MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureBoundedConvergence MeasurableFunctionUP PartialExtendedOrderLoci
  PartialAbsolutePartsGraph SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm RealErrorOrderLimit RealScalarOrderLimits
  ReciprocalSequenceLimits CurrentFlatFiniteArithmetic
  CurrentFlatDualSeminormBasic CurrentDualNorm RealFunctionalNormUP
  IntervalBumpFunctions CurrentMassFiniteAlgebra CurrentBoundarySquared
  RectifiableCurrentWitnesses IntegralCurrentAlgebra IntegralFlatSizeUP
  IntegralFlatSizeSealed IntegralCurrentFlatDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatUpperPair.
Variable R:realType.
Local Open Scope ereal_scope.
Local Notation L1:=(@lebesgue_scalar_measure R).

(** Source for [nu_flat_upper_pair_bound]: supporting lemma for
    "int*_a^b F^nu_(C(r))[...] dL^1 r <= [b - a + Lip(u)] F^nu_K(T)",
    Federer 4.2.26, p. 424: a bound F(r) <= G(r) + H(r) for r in D and
    upper integral bounds for G and H on D give the sum bound for F; the
    integrand of 4.2.26 is defined only for a < r < b. *)
Lemma nu_flat_upper_pair_bound
    (D:set R) (F G H:R->\bar R) (g : \bar R) (h : \bar R):
  (forall r:R,D r->(F r<=G r+H r)%E)->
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
    + split;last exact:hPoint r hr.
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

End NuFlatUpperPair.

Section NuFlatSlice.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable K:smooth_compact_set hNX U.
Variable nu:nat.
Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
(** Source for [hu]: u is Lipschitzian, hence continuous, as needed for
    the slices of 4.2.1, p. 395.  Local abbreviation. *)
Let hu:continuous (u:XT->real_line_metric R):=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Local Notation L:=(metric_lipschitz_constant hLip).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation C d:=(@current_space R h2 n U hU d).
Local Notation M d T:=(@CurrentMass.value R h2 n d U hU T).
Local Notation bd d T:=(@current_boundary R h2 n d U hU T).
Local Notation spt d T:=(@current_support R h2 n U hU d T).
Local Notation repr d T:=
  (@is_integration_representable_current R h2 n d U hU T).
Local Notation RectIn E d T:=
  (@is_rectifiable_current_supported_in R h2 n d U hU E T).
Local Notation Rect d T:=(@is_rectifiable_current R h2 n U hU d T).
Local Notation Lo r:=(@current_slice_closed_sublevel R n U u r).
Local Notation Hi r:=(@current_slice_strict_superlevel R n U u r).
Local Notation res d T hT r:=(@current_measurable_restriction R h2 n d U hU
  T hT (Lo r) (@current_slice_closed_sublevel_measurable R h2 n U hU u hu d
    T hT r)).
Local Notation sup d T hT r:=(@current_measurable_restriction R h2 n d U hU
  T hT (Hi r) (@current_slice_strict_superlevel_measurable R h2 n U hU u hu d
    T hT r)).

(** Source for [nu_flat_sublevel_linear]: supporting lemma for
    "T restricted {x: u(x) <= r}", Federer 4.2.26, p. 424: the
    restriction of 4.1.7, p. 356, to {u <= r} is linear on currents of
    finite mass, as used in 4.2.1, p. 396. *)
Lemma nu_flat_sublevel_linear d b (T S:C d) (hT:repr d T) (hS:repr d S)
    (hTS:repr d (b*:T+S)) r:
  (M d T< +oo)%E->(M d S< +oo)%E->(M d (b*:T+S)< +oo)%E->
  res d (b*:T+S) hTS r=b*:res d T hT r+res d S hS r.
Proof.
move=> hFT hFS hFTS.
apply: (@current_values_extensional R h2 n d U hU)=> phi.
have [P hP]:=
  @current_sublevel_test_approximation_exists R h2 n d U hU u hu r phi.
have hTP:=@current_sublevel_restriction_limit R h2 n d U hU u hu T hT hFT r
  phi P hP.
have hSP:=@current_sublevel_restriction_limit R h2 n d U hU u hu S hS hFS r
  phi P hP.
have hSumP:=@current_sublevel_restriction_limit R h2 n d U hU u hu
  (b*:T+S) hTS hFTS r phi P hP.
have hLin:=@real_finite_order_limit_linear R
  (fun k=>@current_value R h2 n U hU d T (P k))
  (fun k=>@current_value R h2 n U hU d S (P k))
  (@current_value R h2 n U hU d (res d T hT r) phi)
  (@current_value R h2 n U hU d (res d S hS r) phi) b hTP hSP.
have hPoint k:@current_value R h2 n U hU d (b*:T+S) (P k)=
    b*(@current_value R h2 n U hU d T (P k))+
    @current_value R h2 n U hU d S (P k).
  exact: (linearP (@current_point_evaluation R h2 n d U hU (P k)) b T S).
have hSeq:(fun k=>(@current_value R h2 n U hU d (b*:T+S) (P k))%:E)=
    (fun k=>(b*(@current_value R h2 n U hU d T (P k))+
      @current_value R h2 n U hU d S (P k))%:E).
  by apply: funext=> k; rewrite hPoint.
rewrite hSeq in hSumP.
rewrite (EFin_inj (extended_order_limit_unique hSumP hLin)).
exact: esym (linearP (@current_point_evaluation R h2 n d U hU phi) b
  (res d T hT r) (res d S hS r)).
Qed.

(** Source for [nu_flat_sublevel_congr]: supporting lemma for
    "T restricted {x: u(x) <= r}", Federer 4.2.26, p. 424: the
    restriction depends on the current only (4.1.7, p. 356). *)
Lemma nu_flat_sublevel_congr d (T S:C d) (hT:repr d T) (hS:repr d S) r:
  T=S->res d T hT r=res d S hS r.
Proof.
exact: (@current_measurable_restriction_congruence R h2 n d U hU (Lo r) T S
  hT hS).
Qed.

(** Source for [nu_flat_sublevel_add]: supporting lemma for
    "T restricted {x: u(x) <= r}", Federer 4.2.26, p. 424: additivity of
    the restriction on currents of finite mass. *)
Lemma nu_flat_sublevel_add d (T S:C d) (hT:repr d T) (hS:repr d S)
    (hTS:repr d (T+S)) r:
  (M d T< +oo)%E->(M d S< +oo)%E->(M d (T+S)< +oo)%E->
  res d (T+S) hTS r=res d T hT r+res d S hS r.
Proof.
move=> hFT hFS hFTS.
have e:T+S = 1*:T+S by rewrite scale1r.
have h1:repr d (1*:T+S) by rewrite scale1r.
rewrite (nu_flat_sublevel_congr hTS h1 r e).
rewrite (nu_flat_sublevel_linear hT hS h1 r hFT hFS) ?scale1r //.
Qed.

(** Source for [nu_flat_sublevel_zero]: supporting lemma for
    "T restricted {x: u(x) <= r}", Federer 4.2.26, p. 424: the
    restriction of the zero current is zero. *)
Lemma nu_flat_sublevel_zero d (h0:repr d 0) r:res d 0 h0 r=0.
Proof.
have hF:(M d (0:C d)< +oo)%E by rewrite current_mass_zero ltry.
have h00:repr d (0+0) by rewrite addr0.
have hF0:(M d (0+0:C d)< +oo)%E by rewrite addr0.
have e:=nu_flat_sublevel_add h0 h0 h00 r hF hF hF0.
rewrite (nu_flat_sublevel_congr h00 h0 r (addr0 0)) in e.
by apply: (@addrI _ (res d 0 h0 r)); rewrite addr0 -e.
Qed.

(** Source for [nu_flat_natmul_finite]: supporting lemma for
    "nu Q", Federer 4.2.26, p. 423: integral multiples of a current of
    finite mass have finite mass. *)
Lemma nu_flat_natmul_finite d (Q:C d) k:
  (M d Q< +oo)%E->(M d (Q*+k)< +oo)%E.
Proof.
move=> hF; apply: le_lt_trans (nu_flat_mass_natmul Q k) _.
have hN:M d Q\is a fin_num.
  by rewrite ge0_fin_numE ?current_mass_nonnegative.
by rewrite -(fineK hN) -EFinM ltry.
Qed.

(** Source for [nu_flat_sublevel_natmul]: supporting lemma for
    "(nu Q) restricted {x: u(x) <= r}", Federer 4.2.26, p. 424: the
    restriction commutes with integral multiples. *)
Lemma nu_flat_sublevel_natmul d (Q:C d) (hQ:repr d Q) k (hQk:repr d (Q*+k))
    r:
  (M d Q< +oo)%E->res d (Q*+k) hQk r=(res d Q hQ r)*+k.
Proof.
move=> hF; elim: k hQk=> [|k ih] hQk.
  have h0:repr d 0.
    by apply: current_finite_mass_representation; rewrite current_mass_zero
      ltry.
  by rewrite (nu_flat_sublevel_congr hQk h0 r (mulr0n Q))
    nu_flat_sublevel_zero mulr0n.
have hFk:=nu_flat_natmul_finite k hF.
have hk:=current_finite_mass_representation hFk.
have hFS:(M d (Q+Q*+k)< +oo)%E by rewrite -mulrS nu_flat_natmul_finite.
have hS:=current_finite_mass_representation hFS.
rewrite (nu_flat_sublevel_congr hQk hS r (mulrS Q k)).
by rewrite (nu_flat_sublevel_add hQ hk hS r hF hFk hFS) (ih hk) mulrS.
Qed.

(** Source for [nu_flat_sublevel_support]: supporting lemma for
    "K cap {x: u(x) <= r} c Int C(r)", Federer 4.2.26, p. 424: the
    restriction to {x: u(x) <= r} is supported in that set (4.1.7,
    p. 356). *)
Lemma nu_flat_sublevel_support d (T:C d) (hT:repr d T) r:
  spt d (res d T hT r) `<=` [set x|u x<=r].
Proof.
move=> x hx; rewrite /=; case: (leP (u x) r)=> // hlt.
exfalso; apply: hx.2.
exists [set y|r<u y]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
- move=> phi hPhi.
  apply: current_measurable_restriction_test_outside=> z hz.
  have hUpper:r<u (set_val z):=hPhi _ hz.
  move=> hle; have:=lt_le_trans hUpper hle; by rewrite ltxx.
Qed.

(** Source for [nu_flat_sublevel_pair]: supporting lemma for
    "T restricted {x: u(x) <= r}", Federer 4.2.26, p. 424:
    T = T restricted {u <= r} + T restricted {u > r} (4.1.7, p. 356, as
    in 4.2.1, p. 395). *)
Lemma nu_flat_sublevel_pair d (T:C d) (hT:repr d T) r:
  T=res d T hT r+sup d T hT r.
Proof.
apply: (@current_measurable_restriction_complement_pair R h2 n d U hU T hT
  (Lo r) (Hi r))=> z.
rewrite /current_slice_closed_sublevel /current_slice_strict_superlevel /=.
split; first by move=> hz hlt; move: hz; rewrite leNgt hlt.
by move=> hz; rewrite leNgt; apply/negP.
Qed.

(** Source for [nu_flat_global_rect_sub]: supporting lemma for 4.2.26,
    p. 424: R_m(U) is an additive group (4.1.24, p. 380). *)
Lemma nu_flat_global_rect_sub d (T S:C d):Rect d T->Rect d S->Rect d (T-S).
Proof.
move=> hT hS; have hG:=@rectifiable_current_union_subgroup R h2 n d U hU.
exact: (subgroup_mul hG hT (subgroup_inv hG hS)).
Qed.

(** Source for [nu_flat_sublevel_rect]: supporting lemma for "Applying
    the method of 4.2.1 in conjunction with ... 4.1.28", Federer 4.2.26,
    p. 424: the restriction of a rectifiable current to {x: u(x) <= r}
    is rectifiable, being the difference of the current and its
    restriction to the open set {x: u(x) > r} (4.1.28, p. 385). *)
Lemma nu_flat_sublevel_rect d (T:C d) (hT:repr d T) r:
  Rect d T->Rect d (res d T hT r).
Proof.
move=> hR.
have hO:@open XT [set x|r<u x].
  exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
have hOpen:=@rectifiable_current_open_restriction R h2 n U hU d T hT
  [set x|r<u x] hO
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu d T hT r) hR.
have e:res d T hT r=T-sup d T hT r.
  apply/eqP; rewrite eq_sym subr_eq; apply/eqP; exact: nu_flat_sublevel_pair.
by rewrite e; exact: nu_flat_global_rect_sub.
Qed.

(** Source for [nu_flat_sublevel_rect_in]: supporting lemma for
    "K cap {x: u(x) <= r} c Int C(r)", Federer 4.2.26, p. 424: the
    restriction of a member of R_(m,K)(U) to {x: u(x) <= r} belongs to
    R_(m,E)(U) whenever K cap {u <= r} c Int E (4.1.28(2), p. 384). *)
Lemma nu_flat_sublevel_rect_in (E:smooth_compact_set hNX U) d (T:C d)
    (hT:repr d T) r:
  RectIn K d T->
  (forall x,smooth_compact_carrier K x->u x<=r->
    norm_domain_interior NX (smooth_compact_carrier E) x)->
  RectIn E d (res d T hT r).
Proof.
move=> hTK hE.
apply: (@rectifiable_current_interior_index R h2 n U hU d E).
  by apply: nu_flat_sublevel_rect; exists K.
move=> x hx; apply: hE.
  apply: (rectifiable_current_support hTK).
  exact: current_measurable_restriction_support_subset hx.
exact: nu_flat_sublevel_support hx.
Qed.

(** Source for [nu_flat_sublevel_boundary]: supporting lemma for
    "Applying the method of 4.2.1", Federer 4.2.26, p. 424: by the
    definition <S,u,r+> = (dS) restricted {u > r} - d(S restricted
    {u > r}) of 4.2.1, p. 395,
      (dS) restricted {u <= r} = d(S restricted {u <= r}) - <S,u,r+>. *)
Lemma nu_flat_sublevel_boundary d (S:C d.+1) (hS:repr d.+1 S)
    (hB:repr d (bd d S)) r:
  res d (bd d S) hB r=
  bd d (res d.+1 S hS r)-@current_slice_plus R h2 n d U hU u hu S hS hB r.
Proof.
have e1:=nu_flat_sublevel_pair hB r.
have e3:=congr1 (fun Z=>bd d Z) (nu_flat_sublevel_pair hS r).
rewrite /= raddfD in e3.
rewrite /current_slice_plus.
apply: (addIr (sup d (bd d S) hB r)); rewrite -e1.
by rewrite opprB addrA subrK.
Qed.

(** Source for [nu_flat_slice_point]: supporting lemma for
    "int*_a^b F^nu_(C(r))[T restricted {x: u(x) <= r}] dL^1 r <=
    [b - a + Lip(u)] F^nu_K(T)", Federer 4.2.26, p. 424: the pointwise
    bound F^nu_E[T restricted {u <= r}] <= M(A) + M(S) + M<S,u,r+> for
    T = A + dS + nu Q, A, Q in R_(m,K)(U), S in I_(m+1,K)(U), whenever
    K cap {u <= r} c Int E.  If M<S,u,r+> < oo, then S restricted
    {u <= r} is normal and rectifiable, hence has rectifiable boundary
    by 4.2.16(2), p. 413. *)
Lemma nu_flat_slice_point m (T A Q:C m) (S:C m.+1) (hTR:repr m T)
    (hSN:@is_normal_current R h2 n U hU m.+1 S)
    (E:smooth_compact_set hNX U) r:
  RectIn K m A->RectIn K m.+1 S->RectIn K m (bd m S)->RectIn K m Q->
  T=A+bd m S+Q*+nu->
  (forall x,smooth_compact_carrier K x->u x<=r->
    norm_domain_interior NX (smooth_compact_carrier E) x)->
  (@nu_flat_size R h2 n U hU E nu m (res m T hTR r)<=
    M m A+M m.+1 S+
    M m (@current_slice_plus R h2 n m U hU u hu S hSN.1.1 hSN.1.2 r))%E.
Proof.
move=> hA hS hB hQ eT hE.
set sl:=@current_slice_plus R h2 n m U hU u hu S hSN.1.1 hSN.1.2 r.
have hc0:(0<=M m A+M m.+1 S)%E.
  by apply: adde_ge0; exact: current_mass_nonnegative.
case: (eqVneq (M m sl) +oo%E)=> [->|hne].
  rewrite addey ?leey //; rewrite gt_eqF //.
  exact: lt_le_trans ltNy0 hc0.
have hsl:(M m sl< +oo)%E by rewrite ltey.
have fm Z:RectIn K m Z->(M m Z< +oo)%E.
  exact: rectifiable_current_finite_mass.
have hAB:=rectifiable_current_add hA hB.
have hQn:=nu_flat_rect_natmul nu hQ.
have hABQ:=rectifiable_current_add hAB hQn.
have rp Z (hZ:RectIn K m Z):repr m Z:=current_finite_mass_representation
  (fm Z hZ).
pose hSR:=hSN.1.1.
pose hBR:repr m (bd m S):=hSN.1.2.
set rA:=res m A (rp _ hA) r.
set rB:=res m (bd m S) hBR r.
set rS:=res m.+1 S hSR r.
set rQ:=res m Q (rp _ hQ) r.
have eB:rB=bd m rS-sl:=nu_flat_sublevel_boundary hSR hBR r.
have eRes:res m T hTR r=rA-sl+bd m rS+rQ*+nu.
  rewrite (nu_flat_sublevel_congr hTR (rp _ hABQ) r eT).
  rewrite (nu_flat_sublevel_add (rp _ hAB) (rp _ hQn) (rp _ hABQ) r
    (fm _ hAB) (fm _ hQn) (fm _ hABQ)).
  rewrite (nu_flat_sublevel_add (rp _ hA) hBR (rp _ hAB) r
    (fm _ hA) (fm _ hB) (fm _ hAB)).
  rewrite (nu_flat_sublevel_natmul (rp _ hQ) (rp _ hQn) r (fm _ hQ)).
  rewrite -/rA -/rB -/rQ eB; congr (_+_).
  by rewrite addrA addrAC.
have hrA:RectIn E m rA:=nu_flat_sublevel_rect_in (rp _ hA) hA hE.
have hrB:RectIn E m rB:=nu_flat_sublevel_rect_in hBR hB hE.
have hrS:RectIn E m.+1 rS:=nu_flat_sublevel_rect_in hSR hS hE.
have hrQ:RectIn E m rQ:=nu_flat_sublevel_rect_in (rp _ hQ) hQ hE.
have hMB:(M m rB<=M m (bd m S))%E.
  exact: (@current_sublevel_restriction_mass_le R h2 n m U hU u hu
    (bd m S) hBR r).
have hbdF:(M m (bd m rS)< +oo)%E.
  have ->:bd m rS=rB+sl by rewrite eB subrK.
  apply: le_lt_trans (current_mass_subadditive _ _) _.
  exact: lte_add_pinfty (le_lt_trans hMB (fm _ hB)) hsl.
have hrSspt:spt m.+1 rS `<=` smooth_compact_carrier K.
  move=> x hx; apply: (rectifiable_current_support hS).
  exact: current_measurable_restriction_support_subset hx.
have hNrS:@is_normal_current R h2 n U hU m.+1 rS.
  split; last exact: (@current_support_compact_bound R h2 n m.+1 U hU K).
  split; first exact: current_measurable_restriction_representable.
  change (repr m (bd m rS)); exact: current_finite_mass_representation.
have hRrS:Rect m.+1 rS by apply: nu_flat_sublevel_rect; exists K.
have hbdS:RectIn E m (bd m rS).
  apply: (@rectifiable_current_interior_index R h2 n U hU m E).
    exact: (@flat_chain_localisation_open_boundary_rectifiable R h2 n U hU m
      rS hNrS hRrS).
  move=> x hx; have hx':=current_boundary_support_subset hx.
  apply: hE; first exact: hrSspt.
  exact: nu_flat_sublevel_support hx'.
have esl:sl=bd m rS-rB by rewrite eB opprB addrC subrK.
have hA':RectIn E m (rA-sl).
  rewrite esl; apply: rectifiable_current_add=> //.
  apply: rectifiable_current_negate; apply: rectifiable_current_add=> //.
  exact: rectifiable_current_negate.
have hD:nu_flat_decomposition E nu (res m T hTR r) (rA-sl) rS.
  split=> //; split=> //; exists rQ; split=> //.
  exact: rectifiable_current_is_integral_flat_supported.
apply: le_trans (nu_flat_size_lower hD) _.
have hMA:(M m rA<=M m A)%E.
  exact: (@current_sublevel_restriction_mass_le R h2 n m U hU u hu A
    (rp _ hA) r).
have hMS:(M m.+1 rS<=M m.+1 S)%E.
  exact: (@current_sublevel_restriction_mass_le R h2 n m.+1 U hU u hu S
    hSR r).
apply: (@le_trans _ _ (M m rA+M m sl+M m.+1 rS)%E).
  apply: leeD (lexx _).
  rewrite -(current_mass_negate sl); exact: current_mass_subadditive.
rewrite [X in (_<=X)%E]addeAC.
exact: leeD (leeD hMA (lexx _)) hMS.
Qed.

(** Source for [federer_4_2_26_slice_upper_integral]: Federer 4.2.26,
    p. 424, "int*_a^b F^nu_(C(r))[T restricted {x: u(x) <= r}] dL^1 r
    <= [b - a + Lip(u)] F^nu_K(T) whenever T in I_(m,K)(U), u: U -> R
    is Lipschitzian, -oo < a < b < oo and C(r) is a compact subset of U
    with K cap {x: u(x) <= r} c Int C(r) for a < r < b".  Direct
    formalisation, with u Lipschitzian on R^n, Lip(u) =
    [metric_lipschitz_constant hLip], and [hTR] any witness that T is
    representable by integration (needed for the restriction). *)
Theorem federer_4_2_26_slice_upper_integral m (T:C m)
    (hT:@is_integral_current_supported_in R h2 n U hU m K T) (hTR:repr m T)
    (Cr:R->smooth_compact_set hNX U) (a b:R):
  a<b->
  (forall r x,a<r<b->smooth_compact_carrier K x->u x<=r->
    norm_domain_interior NX (smooth_compact_carrier (Cr r)) x)->
  (measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (fun r:R=>
      @nu_flat_size R h2 n U hU (Cr r) nu m (res m T hTR r)))<=
   (b-a+L)%:E*@nu_flat_size R h2 n U hU K nu m T)%E.
Proof.
move=> hab hC.
have hIF:=rectifiable_current_is_integral_flat_supported
  (nu_flat_integral_rect hT).
have hFN:=@nu_flat_size_fin_num R h2 n U hU K nu m T hIF.
have hL0:0<=L:=metric_lipschitz_constant_nonnegative hLip.
have hpos:0<b-a+L by lra.
apply/lee_addgt0Pr=> e he.
pose e':=e/(b-a+L).
have he':0<e' by rewrite /e' divr_gt0.
have hee:(b-a+L)*e'=e by rewrite /e' mulrC divfK // gt_eqF.
have [A [S [Q [hA [hS [hQ [eT]]]]]]]:=
  @federer_4_2_26_integral_choice R h2 n U hU K nu m T hIF e' he'.
set c:=(M m A+M m.+1 S)%E=> hcost.
have [_ hSI]:=@federer_4_2_26_integral_terms R h2 n U hU K nu m T A Q S
  hT hA hS hQ eT.
have hSN:=(integral_current_normal_supported hSI).1.
pose H:=fun r=>
  M m (@current_slice_plus R h2 n m U hU u hu S hSN.1.1 hSN.1.2 r).
have hc0:(0<=c)%E by apply: adde_ge0; exact: current_mass_nonnegative.
have hPoint r:`]a,b[ r->
  (@nu_flat_size R h2 n U hU (Cr r) nu m (res m T hTR r)<=c+H r)%E.
  move=> hr; have hr':a<r<b by move: hr; rewrite /= in_itv.
  apply: (nu_flat_slice_point hTR hSN hA hS hSI.2 (nu_flat_integral_rect hQ)
    eT)=> x hx hux.
  exact: hC r x hr' hx hux.
have hMS:(M m.+1 S< +oo)%E:=rectifiable_current_finite_mass hS.
have hMA:(M m A< +oo)%E:=rectifiable_current_finite_mass hA.
have hcN:c\is a fin_num.
  by rewrite ge0_fin_numE // lte_add_pinfty.
have hSMass:=@current_slice_plus_open_interval_upper_integral R h2 n m U hU u
  hLip S hSN a b.
pose muS:=@NormalisedCurrent.measure R h2 n m.+1 U hU S hSN.1.1.
pose band:=current_slice_monotone_between (fun x:UT=>u (set_val x)) a b.
pose hmS:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU S hSN.1.1)).
have hMuLe:(muS band<=M m.+1 S)%E.
  rewrite (@current_represented_mass_total R h2 n m.+1 U hU S hSN.1.1).
  exact: (measure_mono hmS (subsetT _)).
have hMuN:muS band\is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative hmS) //.
  exact: le_lt_trans hMuLe hMS.
have hInterval:=lebesgue_open_interval_measurable a b.
have hConstant:=@current_slice_lebesgue_upper_constant R `]a,b[ c hInterval
  hc0.
have hLength:=lebesgue_open_interval_length (ltW hab).
have hConstantLe:(measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (fun _ : R=>c))<=c*(b-a)%:E)%E.
  by rewrite hConstant hLength.
have hHFin:(L%:E*muS band< +oo)%E by rewrite -(fineK hMuN) -EFinM ltry.
have hGFin:(c*(b-a)%:E< +oo)%E by rewrite -(fineK hcN) -EFinM ltry.
have hBound:=@nu_flat_upper_pair_bound R `]a,b[ _ (fun _ : R=>c) H
  (c*(b-a)%:E) (L%:E*muS band) hPoint (fun _ : R=>hc0)
  (fun _ : R=>current_mass_nonnegative _) hConstantLe hSMass hGFin hHFin.
apply: (le_trans hBound).
have hSc:(M m.+1 S<=c)%E by apply: leeDr; exact: current_mass_nonnegative.
have hmc:=le_trans hMuLe hSc.
rewrite -(fineK hcN) -(fineK hMuN) lee_fin in hmc.
rewrite -(fineK hcN) -(fineK hFN) -EFinD lte_fin in hcost.
rewrite -(fineK hcN) -(fineK hMuN) -(fineK hFN) -!EFinM -!EFinD lee_fin.
have h1:=ler_wpM2l hL0 hmc.
have h3:=ler_wpM2l (ltW hpos) (ltW hcost).
rewrite mulrDr hee in h3.
nra.
Qed.

End NuFlatSlice.
