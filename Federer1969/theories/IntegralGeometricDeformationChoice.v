(** Federer (1969), 4.2.13, p. 410: the choice of the translation a in
    the proof of Lemma 4.2.13.  Federer applies 4.2.7(2), p. 404, with
    k = 3 to the measures t#||T||, t#(||T|| restricted to R^n ~ E),
    t#||dT|| and m, m, m - 1, after the reduction to eps = 1 by mu_eps.
    Here the similarity phi(x) = eps^-1 g(x) (g orthogonal) is put into
    the measures: rho_i is the image of the variation measure of a
    current under phi, a Radon measure by 2.2.17, p. 72, since phi is a
    proper continuous map.  The integrals of 4.2.7(2) for rho_i are the
    integrals of (u_l o tau_a o phi)^-l over the variation measures
    (2.4.18, p. 90), and their finiteness gives the null sets
    {u_l o tau_a o phi = 0} (2.4.3(4), p. 82, with 0^-l = oo).  As in
    4.2.9 (DeformationTheoremTranslation.v) the point a can be taken
    outside a given L^n null set.  The weight v = (u_m o tau_a o phi)/n
    satisfies v^-p = n^p (u_m o tau_a o phi)^-p, and v^-p <= n^p
    (u_l o tau_a o phi)^-p where u_l o tau_a o phi > 0, for l <= m
    (u_l <= u_m, 4.2.6, p. 404). *)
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
  MeasureUpperIntegralMonotone MeasureUpperIntegralScale
  MeasureFiniteUpperApproximant PushforwardIntegral SummableRealFunctionUP
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity CubicalSkeleton
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionIntegralWeight
  CubicalRetractionIntegral AdmissibleDeformationUP DeformationTheoremWeight
  DeformationTheoremTranslation IntegralGeometricDeformationMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricDeformationChoice.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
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
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypothesis hgK : cancel g gi.
Hypothesis hgiK : cancel gi g.
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation Phi := (integral_geometric_chart g eps).
Local Notation Psi := (integral_geometric_unchart gi eps).

(** Source for [integral_geometric_chart_inner_lipschitz]: the map
    phi = eps^-1 t is Lipschitzian with Lip(phi) = 1/eps for the
    Euclidean metric; supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_chart_inner_lipschitz :
  @is_metric_lipschitz R E E setT (fun w : E => (Phi w : E)).
Proof.
exists eps^-1; split; first by rewrite invr_gt0.
split; first by rewrite invr_ge0; exact: ltW.
move=> x y _ _; rewrite !inner_metric_distanceE.
by rewrite -integral_geometric_hom_sub (integral_geometric_chart_norm hg heps).
Qed.

(** Source for [integral_geometric_unchart_inner_lipschitz]: the map
    phi^-1 = eps t^-1 is Lipschitzian with Lip(phi^-1) = eps;
    supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_unchart_inner_lipschitz :
  @is_metric_lipschitz R E E setT (fun w : E => (Psi w : E)).
Proof.
exists eps; split=> //; split; first exact: ltW.
move=> x y _ _; rewrite !inner_metric_distanceE.
rewrite -integral_geometric_hom_sub.
by rewrite (integral_geometric_unchart_norm hgi heps).
Qed.

(** Source for [integral_geometric_chart_continuous]: phi is continuous,
    supporting Federer 4.2.13, p. 410 (Radon images, 2.2.17, p. 72). *)
Lemma integral_geometric_chart_continuous :
  continuous (fun w : E => (Phi w : E)).
Proof.
apply: metric_local_lipschitz_continuous_whole.
exact: metric_lipschitz_is_local integral_geometric_chart_inner_lipschitz.
Qed.

(** Source for [integral_geometric_unchart_continuous]: phi^-1 is
    continuous, supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_unchart_continuous :
  continuous (fun w : E => (Psi w : E)).
Proof.
apply: metric_local_lipschitz_continuous_whole.
exact: metric_lipschitz_is_local integral_geometric_unchart_inner_lipschitz.
Qed.

(** Source for [integral_geometric_chart_proper]: phi is a proper map,
    phi^-1(K) = phi^-1[K] being compact for compact K; supporting
    Federer 4.2.13, p. 410 (2.2.17, p. 72). *)
Lemma integral_geometric_chart_proper :
  @is_proper_map E E (fun w : E => (Phi w : E)).
Proof.
move=> K hK.
have -> : (fun w : E => (Phi w : E)) @^-1` K =
    (fun w : E => (Psi w : E)) @` K.
  apply/seteqP; split=> [w hw|_ [w hw <-]].
    by exists (Phi w)=> //; rewrite (integral_geometric_chartK hgK heps).
  change (K (Phi (Psi w))).
  by rewrite (integral_geometric_unchartK hgiK heps).
apply: continuous_compact hK.
exact: continuous_subspaceT integral_geometric_unchart_continuous.
Qed.

(** Source for [integral_geometric_variation]: the measure
    t#||P|| over R^n used for rho_i in Federer 4.2.13, p. 410, after
    the reduction to eps = 1: the image of the variation measure ||P||
    (4.1.7, p. 358) under phi = mu_(1/eps) o t.  Definition. *)
Definition integral_geometric_variation p (P : C p) (hR : rep p P) :
    set E -> \bar R :=
  measure_pushforward (fun w : E => (Phi w : E)) (deformation_variation hR).

(** Source for [integral_geometric_variation_laws]: phi#||P|| is a Radon
    measure over R^n, as 4.2.7(2), p. 404, requires in Federer 4.2.13,
    p. 410: the image of a Radon measure under a proper continuous map
    (2.2.17, p. 72). *)
Lemma integral_geometric_variation_laws p (P : C p) (hR : rep p P) :
  is_measure (integral_geometric_variation hR) /\
  is_radon_measure (integral_geometric_variation hR).
Proof.
have [hm hr] := deformation_variation_laws hR.
split; first exact: measure_pushforward_is_measure hm.
exact: (@proper_continuous_radon_pushforward R E E
  (deformation_variation hR) hm hr (fun w : E => (Phi w : E))
  (@metric_hausdorff R E) (@euclidean_locally_compact R n)
  integral_geometric_chart_continuous integral_geometric_chart_proper).
Qed.

(** Source for [integral_geometric_variation_total]: phi#||P||(R^n) =
    ||P||(R^n) = M(P), Federer 4.1.7, p. 358; supporting 4.2.13,
    p. 410. *)
Lemma integral_geometric_variation_total p (P : C p) (hR : rep p P) :
  integral_geometric_variation hR setT = M p P.
Proof.
rewrite /integral_geometric_variation /measure_pushforward preimage_setT.
exact: deformation_variation_total.
Qed.

(** Source for [integral_geometric_translation_bound]: if
    int (u_l o tau_a) ^-l d phi#||P|| = v < oo (0^-l = oo), then
    ||P||{x : u_l(a + phi(x)) = 0} = 0 and ||P||((u_l o tau_a o phi)^-l)
    <= v, Federer 4.2.13, p. 410, by 2.4.18, p. 90, and 2.4.3(4),
    p. 82 (as in 4.2.9, p. 406). *)
Lemma integral_geometric_translation_bound l (a : X) p (P : C p)
    (hR : rep p P) (v : \bar R) :
  is_measure_integral (integral_geometric_variation hR)
    (total (fun w => f l (a + w))) v -> (v < +oo)%E ->
  mu p P hR [set z : UT | u l (a + Phi (set_val z)) = 0] = 0 /\
  (admissible_weight_integral (fun x => u l (a + Phi x)) hR l <= v)%E.
Proof.
move=> hv hfin.
have hRep := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n p Full hFull P hR).
have hm := distribution_representation_measure hRep.
have hr := distribution_representation_radon hRep.
pose phi := fun z : UT => euclidean_translation a (Phi (set_val z) : E).
have hphi : continuous phi.
  move=> z.
  exact (continuous_comp (continuous_comp
    (deformation_domain_val_continuous (x := z))
    (@integral_geometric_chart_continuous (set_val z : E)))
    (@euclidean_translation_continuous R n a (Phi (set_val z) : E))).
have hmeas : is_measure_measurable_function (mu p P hR)
    (total (fun z => f l (phi z))).
  apply: (cubical_weight_power_measurable hm)=> // V hV.
  exact: radon_open_measurable hr V hV.
have hmeas' : is_measure_measurable_function (mu p P hR)
    (partial_function_precompose (fun z : UT => (Phi (set_val z) : E))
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
  apply: (measure_null_subset hm _ hae)=> z hz hb.
  have hz' : u l (a + Phi (set_val z)) = 0 := hz.
  have [y [hy hyfin]] := hb.
  have hinf : f l (phi z) = +oo%E.
    by rewrite /phi /euclidean_translation /cubical_weight_power hz' eqxx.
  by move: hyfin; rewrite -(hy : f l (phi z) = y) hinf ltxx.
rewrite -hup /admissible_weight_integral.
apply: (measure_upper_integral_monotone hm).
apply: (measure_null_subset hm _ (measure_empty hm))=> z hz; apply: hz.
exists (admissible_weight_power (fun x => u l (a + Phi x)) l (set_val z))%:E.
exists (f l (phi z)); split; first exact/real_total_integrand_graph.
split=> //.
rewrite /phi /euclidean_translation /cubical_weight_power
  /admissible_weight_power.
case: eqP=> [_|_]; first exact: leey.
by rewrite exprVn.
Qed.

(** Source for [integral_geometric_weight_power]: v^-p = n^p
    (u_k o tau_a o phi)^-p for v = (u_k o tau_a o phi)/n, with
    0^-1 = 0 on both sides, Federer 4.2.13, p. 410 (the weight
    v = (u_m o tau_a)/n). *)
Lemma integral_geometric_weight_power k (a : X) p x :
  admissible_weight_power (integral_geometric_weight g eps a k) p x =
    n%:R ^+ p * admissible_weight_power (fun y => u k (a + Phi y)) p x.
Proof.
by rewrite /admissible_weight_power /integral_geometric_weight invfM invrK
  exprMn mulrC.
Qed.

(** Source for [integral_geometric_weight_power_le]: v^-p <= n^p
    (u_l o tau_a o phi)^-p wherever u_l o tau_a o phi > 0, for l <= k,
    since u_l <= u_k, Federer 4.2.6, p. 404, used in 4.2.13, p. 410
    (dT is v admissible). *)
Lemma integral_geometric_weight_power_le l k (a : X) p x : (l <= k)%N ->
  0 < u l (a + Phi x) ->
  admissible_weight_power (integral_geometric_weight g eps a k) p x <=
    n%:R ^+ p * admissible_weight_power (fun y => u l (a + Phi y)) p x.
Proof.
move=> hlk hl; rewrite integral_geometric_weight_power.
have hk : 0 < u k (a + Phi x).
  exact: lt_le_trans hl (cubical_retraction_weight_le _ hlk).
apply: ler_wpM2l; first by rewrite exprn_ge0 ?ler0n.
rewrite /admissible_weight_power; apply: lerXn2r.
- by rewrite nnegrE invr_ge0 ltW.
- by rewrite nnegrE invr_ge0 ltW.
by rewrite lef_pV2 ?posrE //; exact: cubical_retraction_weight_le.
Qed.

(** Source for [integral_geometric_weight_integral_le]: ||P||(v^-p) <=
    n^p ||P||((u_l o tau_a o phi)^-p) whenever l <= k and
    ||P||{u_l o tau_a o phi = 0} = 0 (n > 0), Federer 4.2.13, p. 410
    (the integrals in the estimates of M(S) and M(R)). *)
Lemma integral_geometric_weight_integral_le l k (a : X) p (P : C p) hR :
  (0 < n)%N -> (l <= k)%N ->
  mu p P hR [set z : UT | u l (a + Phi (set_val z)) = 0] = 0%E ->
  (admissible_weight_integral (integral_geometric_weight g eps a k) hR p <=
    (n%:R ^+ p)%:E *
      admissible_weight_integral (fun y => u l (a + Phi y)) hR p)%E.
Proof.
move=> hn hlk h0.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
rewrite /admissible_weight_integral -(measure_upper_integral_positive_scale
  hm); last by rewrite exprn_gt0 // ltr0n.
apply: (measure_upper_integral_monotone hm).
rewrite /measure_almost_everywhere; apply: (measure_null_subset hm _ h0).
move=> z hz; apply: contrapT=> hne; apply: hz.
have hpos : 0 < u l (a + Phi (set_val z)).
  rewrite lt0r; apply/andP; split; first by apply/eqP.
  by have /andP [] := federer_4_2_6_weight_bounds l (a + Phi (set_val z)).
exists (admissible_weight_power (integral_geometric_weight g eps a k) p
  (set_val z))%:E.
exists ((n%:R ^+ p)%:E *
  (admissible_weight_power (fun y => u l (a + Phi y)) p (set_val z))%:E)%E.
split; first exact/real_total_integrand_graph.
split.
  exists (admissible_weight_power (fun y => u l (a + Phi y)) p
    (set_val z))%:E.
  by split=> //; exact/real_total_integrand_graph.
by rewrite -EFinM lee_fin; exact: integral_geometric_weight_power_le.
Qed.

(** Source for [integral_geometric_degree_admissible]: if P in N_p(R^n)
    satisfies ||P||{u_l o tau_a o phi = 0} = 0 and
    ||P||((u_l o tau_a o phi)^-p) < oo, then P is v admissible in
    degree p for v = (u_k o tau_a o phi)/n whenever l <= k (n > 0),
    Federer 4.2.13, p. 410 ("T are v admissible"). *)
Lemma integral_geometric_degree_admissible l k (a : X) p (P : C p) :
  (0 < n)%N -> (l <= k)%N ->
  is_admissible_degree_current (fun y => u l (a + Phi y)) P ->
  is_admissible_degree_current (integral_geometric_weight g eps a k) P.
Proof.
move=> hn hlk [hN hP]; split=> // hR.
have [h0 hI] := hP hR.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
split.
  apply: (measure_null_subset hm _ h0)=> z /eqP.
  rewrite /integral_geometric_weight mulf_eq0 invr_eq0 pnatr_eq0.
  rewrite (negbTE (lt0n_neq0 hn)) orbF=> /eqP hk.
  apply: le_anti; apply/andP; split.
    by rewrite -hk; exact: cubical_retraction_weight_le.
  by have /andP [] := federer_4_2_6_weight_bounds l (a + Phi (set_val z)).
apply: le_lt_trans (integral_geometric_weight_integral_le hn hlk h0) _.
by apply: lte_mul_pinfty=> //; rewrite lee_fin exprn_ge0 ?ler0n.
Qed.

(** Source for [integral_geometric_translation_choice]: the choice of a
    in A, Federer 4.2.13, p. 410, by 4.2.7(2) with k = 3, rho_1 =
    phi#||T||, rho_2 = phi#||T2||, rho_3 = phi#||dT|| and m, m, m - 1,
    where T2 stands for T restricted to R^n ~ E: T is
    (u_m o tau_a o phi) admissible in degree m, dT is
    (u_(m-1) o tau_a o phi) admissible in degree m - 1 (4.2.2, p. 397),
    ||T2||{u_m o tau_a o phi = 0} = 0, and the three integrals are at
    most 3 (n m) M(T), 3 (n m) M(T2), 3 (n m-1) M(dT); a can be taken
    outside a given L^n null set N. *)
Theorem integral_geometric_translation_choice j (T T2 : C j.+1)
    (hR2 : rep j.+1 T2) (N : set X) :
  (j < n)%N -> normal j.+1 T -> (M j.+1 T2 < +oo)%E -> Leb N = 0 ->
  exists a, ~ N a /\ cubical_unit_cube a /\
    is_admissible_degree_current (fun x => u j.+1 (a + Phi x)) T /\
    is_admissible_degree_current (fun x => u j (a + Phi x)) (bd j T) /\
    (forall hR : rep j.+1 T,
      (admissible_weight_integral (fun x => u j.+1 (a + Phi x)) hR j.+1 <=
        (3 * 'C(n, j.+1)%:R)%:E * M j.+1 T)%E) /\
    (forall hR : rep j (bd j T),
      (admissible_weight_integral (fun x => u j (a + Phi x)) hR j <=
        (3 * 'C(n, j)%:R)%:E * M j (bd j T))%E) /\
    mu j.+1 T2 hR2 [set z : UT | u j.+1 (a + Phi (set_val z)) = 0] = 0 /\
    (admissible_weight_integral (fun x => u j.+1 (a + Phi x)) hR2 j.+1 <=
      (3 * 'C(n, j.+1)%:R)%:E * M j.+1 T2)%E.
Proof.
move=> hjn hT hMT2 hN.
have hB := normal_current_boundary hT.
pose hR : rep j.+1 T := hT.1.1.
pose hRB : rep j (bd j T) := hB.1.1.
have hMT := (normal_current_flat_finite_mass hT).2.
have hMB := (normal_current_flat_finite_mass hB).2.
pose rho (i : 'I_3) := if val i == 0%N then integral_geometric_variation hR
  else if val i == 1%N then integral_geometric_variation hR2
  else integral_geometric_variation hRB.
pose m (i : 'I_3) := if val i == 2%N then j else j.+1.
have hrho i : is_measure (rho i).
  rewrite /rho; case: ifP=> _; first exact: (integral_geometric_variation_laws
    _).1.
  by case: ifP=> _; exact: (integral_geometric_variation_laws _).1.
have hrr i : is_radon_measure (rho i).
  rewrite /rho; case: ifP=> _; first exact: (integral_geometric_variation_laws
    _).2.
  by case: ifP=> _; exact: (integral_geometric_variation_laws _).2.
have hmn i : (m i <= n)%N.
  by rewrite /m; case: ifP=> _; [exact: ltnW|exact: hjn].
have [a [[ha hgood] hNa]] := deformation_good_point
  (federer_4_2_7_2 hrho hrr hmn) hN.
have [v0 hv0 hb0] := hgood ord0.
have [v1 hv1 hb1] := hgood (lift ord0 ord0).
have [v2 hv2 hb2] := hgood (lift ord0 (lift ord0 ord0)).
rewrite /rho /m /= integral_geometric_variation_total in hv0 hb0.
rewrite /rho /m /= integral_geometric_variation_total in hv1 hb1.
rewrite /rho /m /= integral_geometric_variation_total in hv2 hb2.
have hC k : ((3 * 'C(n, k))%:R%:E = (3 * 'C(n, k)%:R)%:E :> \bar R)%E.
  by rewrite natrM.
rewrite hC in hb0; rewrite hC in hb1; rewrite hC in hb2.
have hfin (w c : \bar R) (k : nat) : (c < +oo)%E ->
    (w <= (3 * 'C(n, k)%:R)%:E * c)%E -> (w < +oo)%E.
  move=> hc hw; apply: le_lt_trans hw _; apply: lte_mul_pinfty=> //.
  by rewrite lee_fin mulr_ge0 ?ler0n.
have [h0T hIT] := integral_geometric_translation_bound hv0 (hfin _ _ _ hMT hb0).
have [h0T2 hIT2] := integral_geometric_translation_bound hv1
  (hfin _ _ _ hMT2 hb1).
have [h0B hIB] := integral_geometric_translation_bound hv2
  (hfin _ _ _ hMB hb2).
exists a; split=> //; split=> //.
split.
  split=> // hR'; rewrite (Prop_irrelevance hR' hR); split=> //.
  exact: le_lt_trans hIT (hfin _ _ _ hMT hb0).
split.
  split=> // hR'; rewrite (Prop_irrelevance hR' hRB); split=> //.
  exact: le_lt_trans hIB (hfin _ _ _ hMB hb2).
split.
  by move=> hR'; rewrite (Prop_irrelevance hR' hR); exact: le_trans hIT hb0.
split.
  by move=> hR'; rewrite (Prop_irrelevance hR' hRB); exact: le_trans hIB hb2.
by split=> //; exact: le_trans hIT2 hb1.
Qed.
End IntegralGeometricDeformationChoice.
