(** Federer (1969), 4.2.9, p. 406: the choice of the translation a.
    "In case m > 0 we apply 4.2.7 to choose a in A so that
      int (u_m o tau_a)^-m d||T|| <= 2 (n m) M(T),
      int (u_(m-1) o tau_a)^(1-m) d||dT|| <= 2 (n m-1) M(dT)
    with 0^-m = oo, hence
      ||T||{x : u_m[tau_a(x)] = 0} = 0,
      ||dT||{x : u_(m-1)[tau_a(x)] = 0} = 0."
    In case m = 0 (p. 408) 4.2.7 gives ||T||{x : u_0[tau_a(x)] = 0} = 0.
    The exponent 1 - m in the second integral is a misprint for
    -(m - 1) = 1 - m: they agree; with u_(m-1) the printed bound is
    4.2.7(2) for m_2 = m - 1.
    Proved here: 4.2.7(2) (k = 2, rho_1 = ||T||, rho_2 = ||dT||,
    m_1 = m, m_2 = m - 1; k = 1 in case m = 0) applies to the variation
    measures ||T||, ||dT|| carried to R^n by the inclusion of the domain
    of the currents (2.4.18, 2.2.17); since the set of good a has
    positive L^n measure, a can moreover be chosen outside any given
    L^n null set.  The integrals of 4.2.7 bound the weighted masses
    ||T||((u_m o tau_a)^-m) of 4.2.2, and their finiteness gives the
    two null sets (2.4.3(4), since 0^-m = oo). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentMassRepresentation NormalCurrentsUP
  NormalCurrentBoundary IntegralCurrentInclusions
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP IsotropyGroupTopology ProperMapUP
  EuclideanFullDomainMeasure EuclideanDistributionMeasureContext
  EuclideanAdditiveGroup EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasurePushforward RadonMeasureUP
  RadonProperPushforward PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialExtendedOrderLoci MeasurableFunctionUP
  MeasurableGraphEquivalence MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureUpperIntegralMonotone MeasureFiniteUpperApproximant
  PushforwardIntegral SummableRealFunctionUP CubicalSkeleton
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionIntegralWeight
  CubicalRetractionIntegral AdmissibleDeformationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheoremTranslation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hR := (@NormalisedCurrent.measure R h2 n p Full hFull T
  hR).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation f := (@cubical_weight_power R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation total := partial_function_total.
Local Notation point := (@euclidean_full_domain_point R n).

(** Source for [deformation_variation]: the measure ||P|| over R^n of
    Federer 4.2.9, p. 406 (rho_1 = ||T||, rho_2 = ||dT|| in the
    application of 4.2.7), i.e. the variation measure of P (4.1.7,
    p. 358) carried to R^n, with the topology of 4.2.7, by the
    inclusion of the domain of the currents (2.1.2, p. 54); definition. *)
Definition deformation_variation p (P : C p) (hR : rep p P) :
    set E -> \bar R :=
  measure_pushforward (set_val : UT -> E) (mu p P hR).

(** Source for [deformation_domain_val_continuous]: the inclusion of
    the domain of the currents into R^n is continuous, supporting
    Federer 4.2.9, p. 406 (Radon measures over R^n, 2.2.5). *)
Lemma deformation_domain_val_continuous : continuous (set_val : UT -> E).
Proof.
move=> z; apply: (continuous_comp (@set_type_val_continuous XT Full z)).
exact: (@euclidean_distribution_norm_to_inner R n (set_val z)).
Qed.

(** Source for [deformation_variation_laws]: ||P|| is a Radon measure
    over R^n, as required for rho_i in 4.2.7(2), p. 404, used in
    Federer 4.2.9, p. 406: the image of a Radon measure under the
    proper continuous inclusion (2.2.17, p. 72). *)
Lemma deformation_variation_laws p (P : C p) (hR : rep p P) :
  is_measure (deformation_variation hR) /\
  is_radon_measure (deformation_variation hR).
Proof.
have hRep := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n p Full hFull P hR).
have hm := distribution_representation_measure hRep.
have hr := distribution_representation_radon hRep.
have hpt : continuous (fun x : E => (point x : UT)).
  apply: (@set_type_continuous_into XT Full E point).
  exact: (@euclidean_distribution_inner_to_norm R n).
have hProper : @is_proper_map UT E set_val.
  move=> K hK.
  have hCompact : compact (point @` K).
    by apply: continuous_compact hK; exact: continuous_subspaceT hpt.
  have hEqual : (point @` K) = (set_val @^-1` K : set UT).
    apply: funext=> x; apply: propext; split; first by move=> [y hy <-].
    move=> hx; exists (set_val x); first exact: hx.
    by apply: val_inj.
  by rewrite -hEqual.
split; first exact: measure_pushforward_is_measure hm.
exact: (@proper_continuous_radon_pushforward R UT E (mu p P hR) hm hr set_val
  (@metric_hausdorff R E) (@euclidean_locally_compact R n)
  deformation_domain_val_continuous hProper).
Qed.

(** Source for [deformation_variation_total]: ||P||(R^n) = M(P),
    Federer 4.1.7, p. 358; supporting the bounds of 4.2.9, p. 406. *)
Lemma deformation_variation_total p (P : C p) (hR : rep p P) :
  deformation_variation hR setT = M p P.
Proof.
by rewrite (current_represented_mass_total hR) /deformation_variation
  /measure_pushforward preimage_setT.
Qed.

(** Source for [deformation_translation_bound]: if
    int (u_l o tau_a)^-l d||P|| = v < oo (with 0^-l = oo), then
    ||P||{x : u_l(x + a) = 0} = 0 and ||P||((u_l o tau_a)^-l) <= v,
    the weighted mass of 4.2.2, p. 397: "with 0^-m = oo, hence
    ||T||{x : u_m[tau_a(x)] = 0} = 0", Federer 4.2.9, p. 406, by
    2.4.18, p. 90, and 2.4.3(4), p. 82. *)
Lemma deformation_translation_bound l a p (P : C p) (hR : rep p P)
    (v : \bar R) :
  is_measure_integral (deformation_variation hR)
    (total (fun w => f l (a + w))) v -> (v < +oo)%E ->
  mu p P hR [set z : UT | u l (set_val z + a) = 0] = 0 /\
  (admissible_weight_integral (fun x => u l (x + a)) hR l <= v)%E.
Proof.
move=> hv hfin.
have hRep := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n p Full hFull P hR).
have hm := distribution_representation_measure hRep.
have hr := distribution_representation_radon hRep.
pose phi := fun z : UT => euclidean_translation a (set_val z : E).
have hphi : continuous phi.
  move=> z; exact (continuous_comp (@deformation_domain_val_continuous z)
    (@euclidean_translation_continuous R n a (set_val z))).
have hmeas : is_measure_measurable_function (mu p P hR)
    (total (fun z => f l (phi z))).
  apply: (cubical_weight_power_measurable hm)=> // V hV.
  exact: radon_open_measurable hr V hV.
have hmeas' : is_measure_measurable_function (mu p P hR)
    (partial_function_precompose (set_val : UT -> E)
      (total (fun w => f l (a + w)))).
  by apply: (measurable_function_graph_equivalent _ hmeas).
have hvX := (measure_pushforward_integral_iff hm hmeas' v).2 hv.
have hvX' : is_measure_integral (mu p P hR) (total (fun z => f l (phi z))) v.
  by apply: (measure_integral_graph_equivalent _ hvX).
have hup : measure_upper_integral (mu p P hR)
    (total (fun z => f l (phi z))) = v.
  exact: measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hvX'.2.1.
have hae := finite_upper_integral_below_infinity_almost hm
  (eq_ind_r (fun w => (w < +oo)%E) hfin hup).
split.
  apply: (measure_null_subset hm _ hae)=> z /= hz hb.
  have [y [hy hyfin]] := hb.
  have hinf : f l (phi z) = +oo%E.
    rewrite /phi /euclidean_translation /cubical_weight_power addrC.
    by rewrite /= hz eqxx.
  by move: hyfin; rewrite -(hy : f l (phi z) = y) hinf ltxx.
rewrite -hup /admissible_weight_integral.
apply: (measure_upper_integral_monotone hm).
apply: (measure_null_subset hm _ (measure_empty hm))=> z hz; apply: hz.
exists (admissible_weight_power (fun x => u l (x + a)) l (set_val z))%:E.
exists (f l (phi z)); split; first exact/real_total_integrand_graph.
split=> //.
rewrite /phi /euclidean_translation /cubical_weight_power
  /admissible_weight_power [a + _]addrC.
case: eqP=> [_|_]; first exact: leey.
by rewrite exprVn.
Qed.

(** Source for [deformation_good_point]: a set of positive L^n measure
    is not contained in an L^n null set, supporting the choice of a in
    Federer 4.2.9, p. 406 (4.2.7(2): the good points of A have positive
    L^n measure). *)
Lemma deformation_good_point (G N : set X) :
  (0 < Leb G)%E -> Leb N = 0 -> exists a, G a /\ ~ N a.
Proof.
move=> hG hN; apply: contrapT=> hno.
have hsub : G `<=` N.
  by move=> a ha; apply: contrapT=> hna; apply: hno; exists a.
have := measure_mono (euclidean_lebesgue_is_measure R n) hsub.
by rewrite hN; move/(lt_le_trans hG); rewrite ltxx.
Qed.

(** Source for [deformation_translation_positive]: the choice of a in
    A in case m = j + 1 > 0, Federer 4.2.9, p. 406, by 4.2.7(2) with
    k = 2, rho_1 = ||T||, rho_2 = ||dT||, m_1 = m, m_2 = m - 1: T is
    (u_m o tau_a) admissible in degree m and dT is (u_(m-1) o tau_a)
    admissible in degree m - 1 (4.2.2, p. 397), with
    ||T||((u_m o tau_a)^-m) <= 2 (n m) M(T) and
    ||dT||((u_(m-1) o tau_a)^(1-m)) <= 2 (n m-1) M(dT); a can be taken
    outside a given L^n null set N. *)
Theorem deformation_translation_positive j (T : C j.+1) (N : set X) :
  (j < n)%N -> normal j.+1 T -> Leb N = 0 ->
  exists a, ~ N a /\ cubical_unit_cube a /\
    is_admissible_degree_current (fun x => u j.+1 (x + a)) T /\
    is_admissible_degree_current (fun x => u j (x + a)) (bd j T) /\
    (forall hR : rep j.+1 T,
      (admissible_weight_integral (fun x => u j.+1 (x + a)) hR j.+1 <=
        (2 * 'C(n, j.+1)%:R)%:E * M j.+1 T)%E) /\
    (forall hR : rep j (bd j T),
      (admissible_weight_integral (fun x => u j (x + a)) hR j <=
        (2 * 'C(n, j)%:R)%:E * M j (bd j T))%E).
Proof.
move=> hjn hT hN.
have hB := normal_current_boundary hT.
pose hR : rep j.+1 T := hT.1.1.
pose hRB : rep j (bd j T) := hB.1.1.
have hMT := (normal_current_flat_finite_mass hT).2.
have hMB := (normal_current_flat_finite_mass hB).2.
pose rho (i : 'I_2) := if val i == 0%N then deformation_variation hR
  else deformation_variation hRB.
pose m (i : 'I_2) := if val i == 0%N then j.+1 else j.
have hrho i : is_measure (rho i).
  by rewrite /rho; case: ifP=> _; exact: (deformation_variation_laws _).1.
have hrr i : is_radon_measure (rho i).
  by rewrite /rho; case: ifP=> _; exact: (deformation_variation_laws _).2.
have hmn i : (m i <= n)%N.
  by rewrite /m; case: ifP=> _; [exact: hjn|exact: ltnW].
have [a [[ha hgood] hNa]] := deformation_good_point
  (federer_4_2_7_2 hrho hrr hmn) hN.
have [v0 hv0 hb0] := hgood ord0.
have [v1 hv1 hb1] := hgood (lift ord0 ord0).
rewrite /rho /m /= deformation_variation_total in hv0 hb0.
rewrite /rho /m /= deformation_variation_total in hv1 hb1.
have hC k : ((2 * 'C(n, k))%:R%:E = (2 * 'C(n, k)%:R)%:E :> \bar R)%E.
  by rewrite natrM.
rewrite hC in hb0; rewrite hC in hb1.
have hfin0 : (v0 < +oo)%E.
  apply: le_lt_trans hb0 _; apply: lte_mul_pinfty=> //.
  by rewrite lee_fin mulr_ge0 ?ler0n.
have hfin1 : (v1 < +oo)%E.
  apply: le_lt_trans hb1 _; apply: lte_mul_pinfty=> //.
  by rewrite lee_fin mulr_ge0 ?ler0n.
have [h0T hIT] := deformation_translation_bound hv0 hfin0.
have [h0B hIB] := deformation_translation_bound hv1 hfin1.
exists a; split=> //; split=> //.
split.
  split=> // hR'; rewrite (Prop_irrelevance hR' hR); split=> //.
  exact: le_lt_trans hIT hfin0.
split.
  split=> // hR'; rewrite (Prop_irrelevance hR' hRB); split=> //.
  exact: le_lt_trans hIB hfin1.
split=> hR'.
  by rewrite (Prop_irrelevance hR' hR); exact: le_trans hIT hb0.
by rewrite (Prop_irrelevance hR' hRB); exact: le_trans hIB hb1.
Qed.

(** Source for [deformation_translation_zero]: the choice of a in A in
    case m = 0, Federer 4.2.9, p. 408: "we apply 4.2.7 to choose a in A
    so that ||T||{x : u_0[tau_a(x)] = 0} = 0" (4.2.7(2) with k = 1,
    m_1 = 0 and 0^-0 = oo); a can be taken outside a given L^n null
    set N. *)
Theorem deformation_translation_zero (T : C 0%N) (N : set X) :
  normal 0%N T -> Leb N = 0 ->
  exists a, ~ N a /\ cubical_unit_cube a /\
    is_admissible_degree_current (fun x => u 0 (x + a)) T.
Proof.
move=> hT hN.
pose hR : rep 0%N T := hT.1.1.
have hMT := (normal_current_flat_finite_mass hT).2.
pose rho (i : 'I_1) := deformation_variation hR.
have hrho i : is_measure (rho i) := (deformation_variation_laws _).1.
have hrr i : is_radon_measure (rho i) := (deformation_variation_laws _).2.
have hmn i : ((fun _ : 'I_1 => 0%N) i <= n)%N by [].
have [a [[ha hgood] hNa]] := deformation_good_point
  (federer_4_2_7_2 hrho hrr hmn) hN.
have [v0 hv0 hb0] := hgood ord0.
rewrite /rho deformation_variation_total in hb0.
have hfin0 : (v0 < +oo)%E.
  apply: le_lt_trans hb0 _; apply: lte_mul_pinfty=> //.
  by rewrite lee_fin ler0n.
have [h0T hIT] := deformation_translation_bound hv0 hfin0.
exists a; split=> //; split=> //; split=> // hR'.
rewrite (Prop_irrelevance hR' hR); split=> //.
exact: le_lt_trans hIT hfin0.
Qed.
End DeformationTheoremTranslation.
