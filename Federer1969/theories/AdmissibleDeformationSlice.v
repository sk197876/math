(** Federer (1969), 4.2.2, p. 398: the images of the slices
    <T,u,r+> of 4.2.1 under a u admissible map f.  For a current P of
    finite mass, a weight F bounded by c on spt P has
    ||P||(F) <= c M(P), since ||P|| is carried by spt P.  The slice
    <T,u,r+> of a normal current T is flat for every r, its support lies
    in {x : u(x) = r}, and for r > 0 with M<T,u,r+> < oo
      M[f#<T,u,r+>] <= r^(1-m) M<T,u,r+>,
    m the degree of T.  Federer writes spt<T,f,r+>; this is a misprint
    for spt<T,u,r+>. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentRadonSupport NormalCurrentsUP NormalCurrentBoundary FlatCurrentsUP
  FlatCurrentUnion FlatCurrentBoundary IntegralCurrentInclusions
  CurrentMeasurableRestriction CurrentSlicesUP CurrentSliceFlatLength
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureUpperIntegralMonotone
  FiniteMeasureBoundedNorm PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci ExtendedRealOrderTopology SummableRealFunctionUP
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationSuperlevel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleSupportWeightBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull p).
Local Notation M := (@CurrentMass.value R h2 n p Full hFull).

(** Source for [admissible_support_weight_bound]: if M(P) < oo and the
    weight F is at most c on spt P, then ||P||(F) <= c M(P), because
    ||P|| vanishes outside spt P (4.1.7, p. 358) and the integral of a
    constant is that constant times the total measure (2.4.4); the
    estimate ||(T,u,r+)||(u^(-m+1)) <= r^(1-m) M(T,u,r+) and its analogue
    for |g - f| u^(1-m) in Federer 4.2.2, p. 398. *)
Lemma admissible_support_weight_bound (P : C)
    (hP : @is_integration_representable_current R h2 n p Full hFull P)
    (F : X -> R) (c : R) :
  (M P < +oo)%E ->
  (forall x, @current_support R h2 n Full hFull p P x -> F x <= c) ->
  (measure_upper_integral (@NormalisedCurrent.measure R h2 n p Full hFull P hP)
    (real_total_integrand (fun z : UT => F (set_val z))) <= c%:E * M P)%E.
Proof.
move=> hFin hBound.
pose mu := @NormalisedCurrent.measure R h2 n p Full hFull P hP.
have hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hP)).
have hFinNum : M P \is a fin_num.
  by rewrite ge0_fin_numE ?current_mass_nonnegative.
have hTotal : mu setT = (fine (M P))%:E.
  by rewrite fineK // (current_represented_mass_total hP).
have hConstant := @finite_measure_constant_integral R UT mu hm _ c hTotal.
have hAlmost : measure_almost_everywhere mu
    (partial_extended_le_locus
      (real_total_integrand (fun z : UT => F (set_val z)))
      (partial_function_total (fun _ : UT => (c%:E : extended_real_line R)))).
  apply: (@measure_almost_everywhere_mono R UT mu hm
    [set z : UT | @current_support R h2 n Full hFull p P (set_val z)] _ _
    (@current_radon_outside_support_null R h2 n p Full hFull P hP)).
  move=> z hz; exists (F (set_val z))%:E, c%:E; split.
  - exact/real_total_integrand_graph.
  - by split; last by rewrite lee_fin; exact: hBound.
have hComparison := measure_upper_integral_monotone hm hAlmost.
have hValue := measure_upper_integral_unique
  (measure_upper_integral_specification mu _) hConstant.2.1.
rewrite hValue in hComparison.
by rewrite -[M P](fineK hFinNum) -EFinM.
Qed.
End AdmissibleSupportWeightBound.

Section AdmissibleSliceFlat.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable T : C j.+1.
Hypothesis hN : @is_normal_current R h2 n Full hFull j.+1 T.
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hc T hN.1.1 hN.1.2 r).

(** Source for [admissible_slice_flat]: the slice
    <T,u,r+> = (dT) restricted to U_r - d(T restricted to U_r) of a
    normal current T is a flat chain for every r, by 4.1.7 and 4.1.12;
    used for f#<T,u,r+> in Federer 4.2.2, p. 398. *)
Lemma admissible_slice_flat r :
  @is_flat_current R h2 n j Full hFull (slice r).
Proof.
pose B := @current_boundary R h2 n j Full hFull T.
have hNB : @is_normal_current R h2 n Full hFull j B.
  exact: normal_current_boundary hN.
have hBflat : @is_flat_current R h2 n j Full hFull
    (@current_measurable_restriction R h2 n j Full hFull B hN.1.2
      (current_slice_strict_superlevel u r)
      (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
        B hN.1.2 r)).
  have [[K hK] hMass] := normal_current_flat_finite_mass hNB.
  exists K.
  exact: (@flat_summable_measurable_restriction_supported R h2 n j Full hFull
    K B hN.1.2 hMass hK).
have [[K hK] _] := admissible_restriction_flat_mass (hN:=hN)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j.+1
    T hN.1.1 r).
have hDflat := flat_current_boundary_supported hK.
rewrite /current_slice_plus addrC -scaleN1r.
apply: flat_current_linear_combination=> //.
by exists K.
Qed.

(** Source for [admissible_slice_support_level]: spt<T,u,r+> is
    contained in {x : u(x) = r}, Federer 4.2.1, p. 395, as used in
    4.2.2, p. 398. *)
Lemma admissible_slice_support_level r x :
  @current_support R h2 n Full hFull j (slice r) x -> u x = r.
Proof. by case/current_slice_plus_support_subset. Qed.
End AdmissibleSliceFlat.

Section AdmissibleSliceImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k j : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation M := (fun p => @CurrentMass.value R h2 n p Full hFull).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Local Notation image := (@admissible_image R h2 n k u hu f hf).
Variable T : C j.+1.
Hypothesis hN : @is_normal_current R h2 n Full hFull j.+1 T.
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hc T hN.1.1 hN.1.2 r).

(** Source for [admissible_slice_domain]: for r > 0 the support of
    <T,u,r+> lies in the domain {u > 0} of f, Federer 4.2.2, p. 398. *)
Lemma admissible_slice_domain r : 0 < r ->
  @current_support R h2 n Full hFull j (slice r) `<=` W.
Proof.
by move=> hr x /admissible_slice_support_level hx; rewrite /W /= hx.
Qed.

(** Source for [admissible_slice_image_mass]: for r > 0 with
    M<T,u,r+> < oo,
      M[f#<T,u,r+>] <= r^(1-m) M<T,u,r+>,  m = j + 1,
    because spt<T,u,r+> lies in {x : u(x) = r}, Federer 4.2.2, p. 398. *)
Lemma admissible_slice_image_mass r : 0 < r ->
  (M j (slice r) < +oo)%E ->
  (MY j (image (slice r)) <= ((r^-1) ^+ j)%:E * M j (slice r))%E.
Proof.
move=> hr hFin.
have hPr := current_finite_mass_representation hFin.
have hS := admissible_slice_domain hr.
have hSflat := @admissible_restriction_flat R h2 n u hu j (slice r)
  (admissible_slice_flat hu hN r) hS.
rewrite (@admissible_image_value R h2 n k u hu f hf j _ hSflat).
apply: le_trans (admissible_image_mass_bound hf hPr hFin hS hSflat) _.
apply: admissible_support_weight_bound=> // x hx.
by rewrite /admissible_weight_power (admissible_slice_support_level hx).
Qed.
End AdmissibleSliceImage.
