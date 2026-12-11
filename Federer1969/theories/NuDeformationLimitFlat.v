(** Federer (1969), 4.2.26, pp. 424 and 431. Sequential
    completeness and estimates with the actual flat size modulo nu. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  ereal lra ring finmap.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CompleteMetricUP AdditiveSubgroupRepresentationUP
  CurrentDomain CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionSupport CurrentSlicesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone IntegralCurrentGroupSpaces
  AdmissibleDeformationRectifiableIndex FlatChainsModNuFactor
  FlatChainsModNuSize FlatChainsModNuGroup FlatChainsModNuSlice
  FlatChainsModNuCongruence FlatChainsModNuLocalisation
  FlatChainsModNuInterior FlatChainsModNuMass FlatChainsModNuMassApprox.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci ExtendedRealBoundsUP
  IncreasingUpperIntegralBound MeasureUpperIntegralPositivePart
  IntegralClosureAlmost MeasureIntegralUP MeasureIntegralBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationLimitFlat.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Variable K:Index.
Variable m:nat.

(** Source for [nu_deformation_cauchy]: the Cauchy property
    in the flat size of Federer 4.2.26, p. 424, used in the
    deformation on p. 431. *)
Definition nu_deformation_cauchy (Y : nat -> C m) :=
  forall e : R, 0 < e -> exists N : nat, forall i j,
    (N <= i)%N -> (N <= j)%N -> (Fnu K m (Y i - Y j) < e%:E)%E.

(** Source for [nu_deformation_flat_limit]: sequential
    convergence in the actual flat size of 4.2.26, p. 424,
    used to define the modular deformation on p. 431. *)
Definition nu_deformation_flat_limit (W : C m) (Y : nat -> C m) :=
  forall e : R, 0 < e -> exists N : nat, forall i,
    (N <= i)%N -> (Fnu K m (W - Y i) < e%:E)%E.

(** Source for [nu_deformation_flat_complete]: completeness
    in the flat size modulo nu, Federer 4.2.26, p. 424.
    Lift the metric limit from the fixed-compact factor as
    in the proof of the sublevel convergence on p. 427. *)
Lemma nu_deformation_flat_complete (Y : nat -> C m) :
  (forall i, IFIn K m (Y i)) -> nu_deformation_cauchy Y ->
  exists W, IFIn K m W /\ nu_deformation_flat_limit W Y.
Proof.
move=> hY hCauchy.
have hGrp:=@integral_flat_current_group_laws R h2 n m U hU K.
pose inc:=@integral_flat_current_inclusion R h2 n m U hU K.
have hz k:exists w,inc w=Y k.
  exact: (additive_subgroup_representation_full hGrp (hY k)).
have [z ez]:=choice hz.
pose v k:=@nu_flat_coset R h2 n U hU K nu m (z k).
have hC:forall e:R,0<e->exists N,forall i j,(N<=i)%N->(N<=j)%N->
    mdist (v i) (v j)<e.
  move=> e he; have [N hN]:=hCauchy e he; exists N=> i j hi hj.
  have eD:=@federer_4_2_26_factor_distance R h2 n U hU K nu m (z i) (z j).
  rewrite -/(v i) -/(v j) -/inc !ez in eD.
  by rewrite -lte_fin eD; exact: hN.
have hcomp:=@federer_4_2_26_factor_complete R h2 n U hU K nu m.
have [q0 hq0]:=nu_flat_complete_sequence hcomp hC.
have [z0 ez0]:exists w,@nu_flat_coset R h2 n U hU K nu m w=q0.
  by exists (repr q0); exact: pseudo_size_class_repr.
exists (inc z0); split.
  exact: additive_subgroup_representation_member hGrp z0.
move=> e he; have [N hN]:=hq0 e he; exists N=> i hi.
have eD:=@federer_4_2_26_factor_distance R h2 n U hU K nu m z0 (z i).
rewrite -/inc ez ez0 in eD.
by rewrite -eD lte_fin; exact: hN.
Qed.

(** Source for [nu_deformation_flat_limit_cauchy]: the
    ordinary metric estimate for the actual flat size of
    Federer 4.2.26, p. 424, applied to the limits on p. 431. *)
Lemma nu_deformation_flat_limit_cauchy (W : C m) (Y : nat -> C m) :
  nu_deformation_flat_limit W Y -> nu_deformation_cauchy Y.
Proof.
move=> hLim e he.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N hN] := hLim _ hHalf.
exists N=> i j hi hj.
have -> : Y i - Y j = (Y i - W) + (W - Y j) by rewrite addrA subrK.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
rewrite -opprB nu_flat_size_opp.
have hBound := lteD (hN i hi) (hN j hj).
by rewrite -EFinD -splitr in hBound.
Qed.

(** Source for [nu_deformation_cauchy_subtract]: differences
    preserve the Cauchy property for the flat size in
    Federer 4.2.26, pp. 423–424 and 431. *)
Lemma nu_deformation_cauchy_subtract (Y Z : nat -> C m) :
  nu_deformation_cauchy Y -> nu_deformation_cauchy Z ->
  nu_deformation_cauchy (fun i => Y i - Z i).
Proof.
move=> hY hZ e he.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N hN] := hY _ hHalf.
have [M hM] := hZ _ hHalf.
exists (maxn N M)=> i j hi hj.
have -> : Y i - Z i - (Y j - Z j) =
    (Y i - Y j) + (Z j - Z i).
  by rewrite opprB [Z j - Y j]addrC addrACA [- Z i + Z j]addrC.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
have hYij := hN i j (leq_trans (leq_maxl N M) hi)
  (leq_trans (leq_maxl N M) hj).
have hZji := hM j i (leq_trans (leq_maxr N M) hj)
  (leq_trans (leq_maxr N M) hi).
have hB := lteD hYij hZji.
by rewrite -EFinD -splitr in hB.
Qed.
End NuDeformationLimitFlat.
