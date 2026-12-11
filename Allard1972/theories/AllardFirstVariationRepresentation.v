(** Allard (1972), 4.3(1)–(2), printed p. 435, for M = U = R^n; blueprint
    al:4.3. If ‖δV‖ is a Radon measure, there is a field η with |η| ≤ 1,
    |η(x)| = 1 for ‖δV‖ almost all x, whose scalar components are ‖δV‖
    measurable, and δV(g) = ∫ g(x) • η(x) d‖δV‖ x for every test field g
    ([allard_4_3_2]); clause (1), η(V; x) ∈ Tan(M, x), is void for M = R^n.
    The proof passes through Federer 4.1.5, p. 350: test fields are the
    values of the members of Federer's space D(R^n, R^n)
    ([test_space_field], [test_field_lift]), δV is a linear function on that
    space ([first_variation_distribution]) of finite variation when ‖δV‖ is
    finite on compact sets ([first_variation_distribution_finite]), and the
    Radon measure of Federer's representation is ‖δV‖
    ([representation_measure_eq]). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology
  normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates Hom NormDifferentialUP NormClassOneUP
  NormMetric HilbertFormCompactness MeasureUP CompactSupportFunctionUP
  EuclideanClosedSupportTubeNorm EuclideanCellBoxApproximation SmoothCompactSet
  NormOpenDomainLaws Distributions SmoothFunctionSpaceUP SmoothFunctionSupport
  SmoothTestSubspaces SmoothTestSpaces SmoothGlobalFirstDifferential
  LinearSubspaceRepresentationUP ModuleQuotient DistributionVariationUP
  DistributionVariationSealed DistributionVariationDomain
  DistributionFiniteVariationUP ExtendedSupremumUP CompactSupportUniformBound
  MetricClosedBalls EuclideanClosedBallCompact ContinuousDualSealed
  WeakEvaluationTopologySealed EuclideanOwnNormSeparable
  EuclideanOwnNormCompleteness NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP FiniteDistributionRadonRepresentation
  RadonMeasureUP RadonBorelRegularity LocalizedCompactCutoffUP CompactCutoffUP
  CompactCutoffPlateau IsotropyGroupTopology FiniteNormEquivalence
  InnerNormTopologyAdapters MeasureBasic RealMetricBackground ContinuousPolarity
  DifferentialGradientUP MeasurePushforward PushforwardIntegral
  PushforwardMeasurableFunctions WeakDualScalarEvaluation
  MeasurableGraphEquivalence MeasureIntegralGraphEquivalence MeasureIntegralUP
  MeasurableFunctionUP MeasureAlmostUP PartialFunctionUP
  PartialFunctionPrecomposition SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardRectifiabilityCriterion AllardCountableDense AllardImageVarifoldMaps
  AllardFirstVariation AllardFirstVariationFunctional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Bridge.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation hNX := (inner_norm_real_norm hBn).
Local Notation RM := (real_norm_metric_space hNX).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GB := (grassmann_bundle R n k).
Local Notation TU := (setT : set Rn).
Local Notation spt g := (closure [set y : RnM | g y <> (0 : Rn)]).

(** Source for [test_domain_interior]: R^n is open in R^n. Supporting
    lemma. *)
Lemma test_domain_interior (x : Rn) : TU x -> norm_domain_interior NX TU x.
Proof. by move=> _; exact: norm_full_domain_interior. Qed.

Local Notation hU := test_domain_interior.
Local Notation E := (distribution_smooth_space hNX hNX hU).
Local Notation ev := (@distribution_smooth_value R Rn Rn NX NX hNX hNX TU hU).
Local Notation hE := (distribution_smooth_laws hNX hNX hU).
Local Notation Dm := (distribution_smooth_derivatives hNX hNX hU).
Local Notation hDm := (distribution_smooth_derivative_laws hNX hNX hU).
Local Notation DT := (smooth_test_space hE).
Local Notation tv := (smooth_test_value hE).
Local Notation inc := (smooth_test_inclusion hE).

(** Source for [test_space_differential]: Federer 4.1.1, p. 346: the
    differential of the value of a member of D(R^n, R^n). Definition. *)
Definition test_space_differential (psi : DT) (x : Rn) : Hom Rn Rn :=
  smooth_global_first_differential Dm (inc psi) x.

(** Source for [test_space_field]: Federer 4.1.1, p. 344, and Allard 2.5,
    p. 423: the value of a member of D(R^n, R^n) is a test field.
    Supporting lemma. *)
Lemma test_space_field (psi : DT) :
  is_first_variation_test_field setT (tv psi) (test_space_differential psi).
Proof.
apply: (test_field_intro (K := spt (tv psi))).
- exact: (smooth_test_value_smooth hE psi).
- move=> x.
  have h := smooth_global_first_differential_class_one hE hDm (inc psi).
  exact: (norm_class_one_differential h I).
- have hc := smooth_test_support_compact hE psi.
  apply/(inner_norm_compact_topology_iff hBn).
  rewrite -(@euclidean_inner_norm_closure R n).
  have e : [set x : RM | @smooth_function_support R Rn Rn NX hNX TU DT tv psi x]
      = @closure RM [set y : RM | tv psi y <> (0 : Rn)].
    by apply/seteqP; split=> y; [case|split].
  by rewrite e in hc.
- by move=> x; exact: test_field_zero_off_support.
Qed.

(** Source for [test_field_lift]: Federer 4.1.1, p. 344: every test
    field is the value of a member of D(R^n, R^n). Supporting lemma. *)
Lemma test_field_lift (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg -> exists psi : DT, tv psi = g.
Proof.
move=> hg.
have [f hf] := smooth_function_evaluation_surjective hE
  (first_variation_test_smooth hg).
have hc := first_variation_test_compact hg.
pose C : set Rn := @closure RM [set y : RM | g y <> (0 : Rn)].
have e : [set x : RM | first_variation_support setT g x] = C.
  by apply/seteqP; split=> y; [case|split].
rewrite e in hc.
pose K := @Build_smooth_compact_set R Rn NX hNX TU C (fun _ _ => I) hc.
have hS : smooth_compact_support_subspace hE f.
  exists K; apply/(smooth_function_compact_support_iff hE K f)=> x hx.
  rewrite (hf x I); apply: contrapT=> hn; apply: hx.
  exact: (@subset_closure RM _ x hn).
have [psi hpsi] := subspace_representation_full (smooth_test_space_laws hE) hS.
exists psi; apply: funext=> x.
by rewrite /smooth_test_value hpsi; exact: hf.
Qed.

(** Source for [test_space_value_linear]: Federer 4.1.1, p. 345: the
    vector operations of D(R^n, R^n) are pointwise. Supporting lemma. *)
Lemma test_space_value_linear (a : R) (psi phi : DT) :
  tv (a *: psi + phi) = (fun x => a *: tv psi x + tv phi x).
Proof. by rewrite (smooth_test_values_linear hE a psi phi). Qed.

(** Source for [first_variation_distribution_fun]: Allard 4.2, p. 434,
    with blueprint al:4.2:lem: the value of δV on a member of D(R^n, R^n).
    Definition. *)
Definition first_variation_distribution_fun (V : set GB -> \bar R)
    (psi : DT) : R :=
  first_variation V (test_space_differential psi).

(** Source for [first_variation_distribution_linear]: Allard 4.2, p. 434:
    δV is linear on D(R^n, R^n). Supporting lemma. *)
Lemma first_variation_distribution_linear (V : set GB -> \bar R) :
  is_varifold V -> linear (first_variation_distribution_fun V : DT -> R^o).
Proof.
move=> hV a psi phi; rewrite /first_variation_distribution_fun.
have hs := test_field_scale a (test_space_field psi).
have h1 := test_space_field (a *: psi + phi).
have h2 := test_field_add hs (test_space_field phi).
rewrite (test_space_value_linear a psi phi) in h1.
rewrite (test_field_differential_unique h1 h2).
rewrite (first_variation_add hV hs (test_space_field phi)).
by rewrite (first_variation_scale a hV (test_space_field psi)).
Qed.

(** Source for [first_variation_distribution]: blueprint al:4.2:lem: δV as
    a linear function on D(R^n, R^n), the form in which Federer 4.1.5
    applies. Definition. *)
Definition first_variation_distribution (V : set GB -> \bar R)
    (hV : is_varifold V) : Hom DT R^o :=
  HomMap (asboolT (first_variation_distribution_linear hV)).

(** Source for [first_variation_distributionE]: the value of the linear
    function. Supporting lemma. *)
Lemma first_variation_distributionE (V : set GB -> \bar R)
    (hV : is_varifold V) (psi : DT) :
  first_variation_distribution hV psi =
    first_variation V (test_space_differential psi).
Proof. by []. Qed.

(** Source for [first_variation_distribution_field]: the linear function
    takes the value δV(g) at a member of D(R^n, R^n) with value g.
    Supporting lemma. *)
Lemma first_variation_distribution_field (V : set GB -> \bar R)
    (hV : is_varifold V) (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) (psi : DT) :
  is_first_variation_test_field setT g Dg -> tv psi = g ->
  first_variation_distribution hV psi = first_variation V Dg.
Proof.
move=> hg hpsi; rewrite first_variation_distributionE.
have h := test_space_field psi; rewrite hpsi in h.
by rewrite (test_field_differential_unique h hg).
Qed.

Local Notation UT := (set_type (TU : set RM)).
Local Notation values := (smooth_test_values_hom hE).
Local Notation dvalues := (@distribution_domain_values R RM TU Rn DT values).

(** Source for [test_domain_point]: a point of R^n as a member of the
    subtype on which Federer 4.1.5 places its measures. Definition. *)
Definition test_domain_point (x : Rn) : UT := exist _ x (mem_set I).

(** Source for [test_domain_pointE]: the test values on the subtype are
    the values on R^n. Supporting lemma. *)
Lemma test_domain_pointE (psi : DT) (x : Rn) :
  dvalues psi (test_domain_point x) = tv psi x.
Proof. by []. Qed.

(** Source for [first_variation_distribution_finite]: Federer 4.1.5,
    p. 349: if ‖δV‖ is finite on compact sets, then
    sup {δV(φ) : |φ| ≤ f} < ∞ for 0 ≤ f ∈ K(R^n). The supports of such φ lie
    in spt f, hence in an open ball G, and |δV(φ)| ≤ sup f ‖δV‖(G)
    ([first_variation_bound]). Supporting lemma. *)
Lemma first_variation_distribution_finite (V : set GB -> \bar R)
    (hV : is_varifold V) :
  (forall K : set RnM, compact K -> (total_first_variation V K < +oo)%E) ->
  @is_finite_distribution_variation R RM TU Rn NX DT values
    (first_variation_distribution hV).
Proof.
move=> hfin.
apply/(@finite_distribution_variation_gauge_iff R RM TU Rn NX hNX DT values
  (first_variation_distribution hV))=> f hf.
have hl := @DistributionVariation.laws R UT Rn NX hNX DT dvalues
  (first_variation_distribution hV) f hf.2.
have [M [hM0 hM]] := compact_support_uniform_bound hf.1.
have hval : continuous (set_val : UT -> RM) by exact: initial_continuous.
pose K0 : set Rn := set_val @` (real_function_support f).
have hK0r : compact (K0 : set RM).
  apply: continuous_compact; last exact: hf.1.2.
  by apply: continuous_subspaceT=> x; exact: hval.
have hK0 : compact (K0 : set RnM) :=
  (inner_norm_compact_topology_iff hBn K0).2 hK0r.
have hK0c : closed (K0 : set RnM) :=
  compact_closed (@metric_hausdorff R RnM) hK0.
have [j hj] := allard_compact_origin_ball hK0.
pose G : set RnM := [set y | mdist (0 : RnM) y < j%:R + 1].
have hGo : open G := metric_open_ball_open _ _.
have hK0G : K0 `<=` G.
  move=> x hx; have := hj x hx; rewrite /metric_closed_ball /G /= => h.
  by apply: le_lt_trans h _; rewrite ltrDl.
have hGfin : (first_variation_open_mass V G < +oo)%E.
  rewrite -(total_first_variation_open V hGo).
  apply: le_lt_trans (hfin _
    (@euclidean_closed_metric_ball_compact R n (0 : RnM) (j%:R + 1))).
  apply: total_first_variation_mono=> y /= h.
  by rewrite /metric_closed_ball /=; exact: ltW.
have hG0 := first_variation_open_mass_ge0 G hV.
have hGf : first_variation_open_mass V G \is a fin_num by rewrite ge0_fin_numE.
pose b : R := (M + 1) * fine (first_variation_open_mass V G).
apply: le_lt_trans (extended_supremum_least hl (d := b%:E) _) (ltry _).
move=> a [phi [hphi <-]].
have htf := test_space_field phi.
have hA : [set y : RnM | tv phi y <> (0 : Rn)] `<=` (K0 : set RnM).
  move=> x /= hx.
  exists (test_domain_point x)=> //; apply: subset_closure=> /= h0.
  have hle := hphi (test_domain_point x).
  rewrite test_domain_pointE h0 in hle.
  apply: hx; apply/eqP; rewrite -(inner_norm_eq0 hBn).
  by rewrite eq_le hle inner_norm_nonnegative.
have hsup : spt (tv phi) `<=` G.
  have hcl := @closureS RnM _ _ hA.
  rewrite -((closure_id (K0 : set RnM)).1 hK0c) in hcl.
  exact: subset_trans hcl hK0G.
have hbnd x : NX (tv phi x) <= M + 1.
  have hle := hphi (test_domain_point x).
  rewrite test_domain_pointE in hle.
  apply: le_trans hle _; apply: le_trans (ler_norm _) _.
  by apply: le_trans (hM _) _; rewrite lerDl.
have hM1 : 0 < M + 1 by rewrite ltr_wpDl.
have := first_variation_bound hV htf hsup hM1 hbnd.
rewrite -(first_variation_distributionE hV phi).
rewrite -[first_variation_open_mass V G]fineK // -EFinM !lee_fin=> h.
exact: le_trans (ler_norm _) h.
Qed.

Local Notation YD := (@ContinuousDual.space R Rn NX hNX).
Local Notation ed := (@ContinuousDual.evaluation R Rn NX hNX).
Local Notation DN := (@ContinuousDual.norm R Rn NX hNX).
Local Notation hD := (@ContinuousDual.laws R Rn NX hNX).
Local Notation OD := (@WeakEvaluationTopology.opens R Rn YD
  (fun a y => ed a y)).
Local Notation hO := (@WeakEvaluationTopology.laws R Rn YD
  (fun a y => ed a y)).

(** Source for [first_variation_distribution_representation]: Federer
    4.1.5, p. 350: a Radon measure ρ and a ρ measurable field k of unit
    dual vectors with δV(φ) = ∫ ⟨φ, k⟩ dρ. Supporting lemma. *)
Lemma first_variation_distribution_representation (V : set GB -> \bar R)
    (hV : is_varifold V) :
  (forall K : set RnM, compact K -> (total_first_variation V K < +oo)%E) ->
  exists (rho : set UT -> \bar R) (kk : UT -> YD),
    is_normalised_distribution_representation hD hO dvalues
      (first_variation_distribution hV) rho kk.
Proof.
move=> hfin.
exact: (finite_distribution_radon_representation
  (@euclidean_own_norm_complete R n) (@euclidean_own_norm_separable R n)
  hU hD hO (first_variation_distribution_finite hV hfin)).
Qed.

Local Notation KU := (@compactly_supported_continuous_functions R UT).
Local Notation KX := (@compactly_supported_continuous_functions R RnM).

(** Source for [test_domain_val_continuous]: the inclusion of the subtype
    into R^n with its inner metric is continuous. Supporting lemma. *)
Lemma test_domain_val_continuous :
  continuous (fun x : UT => (set_val x : RnM)).
Proof.
have hval : continuous (set_val : UT -> RM) by exact: initial_continuous.
move=> x A hA; apply: hval.
exact: ((inner_real_norm_same_nbhs hBn (set_val x) A).1 hA).
Qed.

(** Source for [test_field_norm_K]: |g| ∈ K(R^n) for a test field g.
    Supporting lemma. *)
Lemma test_field_norm_K (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg -> KX (fun x : RnM => NX (g x)).
Proof.
move=> hg; have hF := first_variation_test_differential hg.
split.
- have e : (fun x : RnM => NX (g x)) =
      (fun x : RnM => mdist (0 : RnM) (g x : RnM)).
    by apply: funext=> x; rewrite inner_metric_distanceE sub0r inner_normN.
  have hgc : continuous (fun x : RnM => (g x : RnM)) :=
    class_one_continuous hF.
  have hmc : continuous (fun y : RnM => (mdist (0 : RnM) y : R)) :=
    @mdist_continuous R RnM (0 : RnM).
  rewrite e=> x.
  exact (continuous_comp (hgc x) (hmc (g x))).
- apply: (real_function_compact_support_in_closed_set (K := spt g)).
  + exact: test_field_support_compact hg.
  + exact: closed_closure.
  + move=> x hx; rewrite (test_field_zero_off_support hx).
    exact: (inner_norm0 hBn).
Qed.

(** Source for [test_space_support_bound]: if |φ| ≤ f, then
    {x : φ(x) ≠ 0} ⊆ spt f. Supporting lemma. *)
Lemma test_space_support_bound (phi : DT) (f : UT -> R) :
  (forall x : UT, NX (dvalues phi x) <= f x) ->
  [set y : RnM | tv phi y <> (0 : Rn)] `<=`
    ((set_val @` (real_function_support f)) : set RnM).
Proof.
move=> hphi x /= hx.
exists (test_domain_point x)=> //; apply: subset_closure=> /= h0.
have hle := hphi (test_domain_point x).
rewrite test_domain_pointE h0 in hle.
apply: hx; apply/eqP; rewrite -(inner_norm_eq0 hBn).
by rewrite eq_le hle inner_norm_nonnegative.
Qed.

Local Notation Bn := (@euclidean_inner_product R n).

(** Source for [test_domain_point_val]: the two passages between R^n and
    the subtype are inverse to each other. Supporting lemma. *)
Lemma test_domain_point_val (x : UT) : test_domain_point (set_val x) = x.
Proof. exact: val_inj. Qed.

(** Source for [dual_vector_exists]: Federer 1.7.1, p. 27, and 3.1.1,
    p. 209: every member d of the dual of R^n is [v ↦ v • u] for a vector u
    with |u| equal to the dual norm of d. Supporting lemma. *)
Lemma dual_vector_exists (d : YD) :
  exists u : Rn, (forall v, ed d v = Bn v u) /\ DN d = NX u.
Proof.
have hgrad : differential_gradient_space hBn.
  by left; exists n, (@coordinate_basis R n); exact: hbn.
have [_ [hsurj hnorm]] := continuous_polarity_isomorphism hD hgrad.
have [u hu] := hsurj d; exists u; split.
- by move=> v; rewrite -hu continuous_polarity_pairing.
- by rewrite -hu hnorm.
Qed.

(** Source for [dual_vector]: the vector representing a member of the
    dual of R^n through the inner product. Definition. *)
Definition dual_vector (d : YD) : Rn := projT1 (cid (dual_vector_exists d)).

(** Source for [dual_vectorP]: the characteristic property of the
    representing vector. Supporting lemma. *)
Lemma dual_vectorP (d : YD) :
  (forall v, ed d v = Bn v (dual_vector d)) /\ DN d = NX (dual_vector d).
Proof. exact: projT2 (cid (dual_vector_exists d)). Qed.

Section Identification.
Variable V : set GB -> \bar R.
Hypothesis hV : is_varifold V.
Variable rho : set UT -> \bar R.
Variable kk : UT -> YD.
Hypothesis hrep : is_normalised_distribution_representation hD hO dvalues
  (first_variation_distribution hV) rho kk.

Let hbase := normalised_distribution_representation_laws hrep.
Let hm : is_measure rho := distribution_representation_measure hbase.
Let hr : is_radon_measure rho := distribution_representation_radon hbase.
Local Notation SV := (first_variation_distribution hV).

(** Source for [representation_gauge]: Federer 4.1.5, p. 350:
    ∫ f dρ = sup {δV(φ) : |φ| ≤ f} for 0 ≤ f ∈ K(R^n). Supporting lemma. *)
Lemma representation_gauge (f : UT -> R) : KU f -> (forall x, 0 <= f x) ->
  is_extended_supremum (distribution_variation_values NX dvalues SV f)
    (radon_value rho f)%:E.
Proof.
move=> hf hf0.
have [b [hb hi]] := normalised_distribution_original_gauge hrep (conj hf hf0).
by rewrite (radon_valueP hi).
Qed.

(** Source for [representation_open_le]: ρ(G) ≤ sup {δV(g) : spt g ⊆ G,
    |g| ≤ 1} for open G: a compact subset C of G has a cut-off function
    f ∈ K(R^n) with f = 1 on C, 0 ≤ f ≤ 1 and spt f ⊆ G (Federer 2.5.14),
    and ρ(C) ≤ ∫ f dρ. Supporting lemma. *)
Lemma representation_open_le (G : set RnM) : open G ->
  (rho ((fun x : UT => (set_val x : RnM)) @^-1` G) <=
    first_variation_open_mass V G)%E.
Proof.
move=> hG.
set G' := (fun x : UT => (set_val x : RnM)) @^-1` G.
have hG' : open G'.
  by apply: open_comp=> // x _; exact: test_domain_val_continuous.
apply: (radon_inner_least hr hG')=> C hC hCG.
have [f [O [hloc _]]] := @localized_compact_cutoff_plateau R UT C G'
  (radon_hausdorff hr) (radon_locally_compact hr) hC hG' hCG.
have hcut := localized_compact_cutoff_laws hloc.
have hsupp := localized_compact_cutoff_support hloc.
have hfK := compact_cutoff_function hcut.
have hf01 := compact_cutoff_range hcut.
have hf1 := compact_cutoff_on_set hcut.
have hf0 x : 0 <= f x by case/andP: (hf01 x).
have hge := radon_value_ge_measure hm hr hfK
  (radon_compact_measurable hm hr hC) ler01
  (fun x hx => ltac:(by rewrite (hf1 x hx))) hf0.
rewrite mul1e in hge; apply: le_trans hge _.
apply: (extended_supremum_least (representation_gauge hfK hf0)).
move=> a [phi [hphi <-]].
rewrite first_variation_distributionE; apply: ereal_sup_ubound.
exists (tv phi), (test_space_differential phi); split=> //; split.
- exact: test_space_field.
- pose K1 : set Rn := set_val @` (real_function_support f).
  have hK1r : compact (K1 : set RM).
    apply: continuous_compact; last exact: hfK.2.
    by apply: continuous_subspaceT=> x; exact: initial_continuous.
  have hK1 : compact (K1 : set RnM) :=
    (inner_norm_compact_topology_iff hBn K1).2 hK1r.
  have hK1c : closed (K1 : set RnM) :=
    compact_closed (@metric_hausdorff R RnM) hK1.
  have hcl := @closureS RnM _ _ (test_space_support_bound hphi).
  rewrite -((closure_id (K1 : set RnM)).1 hK1c) in hcl.
  apply: subset_trans hcl _=> x [x' hx' <-].
  exact: (hsupp x' hx').
- move=> x; have h := hphi (test_domain_point x).
  rewrite test_domain_pointE in h; apply: le_trans h _.
  by case/andP: (hf01 (test_domain_point x)).
Qed.

(** Source for [representation_open_ge]: sup {δV(g) : spt g ⊆ G,
    |g| ≤ 1} ≤ ρ(G) for open G: δV(g) ≤ ∫ |g| dρ ≤ ρ(G). Supporting
    lemma. *)
Lemma representation_open_ge (G : set RnM) : open G ->
  (first_variation_open_mass V G <=
    rho ((fun x : UT => (set_val x : RnM)) @^-1` G))%E.
Proof.
move=> hG; apply: ge_ereal_sup=> _ [g [Dg [[hg hs hb] ->]]].
set G' := (fun x : UT => (set_val x : RnM)) @^-1` G.
have hG' : open G'.
  by apply: open_comp=> // x _; exact: test_domain_val_continuous.
have [psi hpsi] := test_field_lift hg.
rewrite -(first_variation_distribution_field hV hg hpsi).
pose f (x : UT) : R := NX (g (set_val x)).
have hf0 x : 0 <= f x := inner_norm_nonnegative hBn _.
have hgK := test_field_norm_K hg.
have hfK : KU f.
  split.
  - move=> x.
    have hvc : continuous (fun x : UT => (set_val x : RnM)) :=
      test_domain_val_continuous.
    have h1 := hvc x.
    have h2 : {for (set_val x : RnM), continuous
        ((fun y : RnM => NX (g y)) : RnM -> real_line_metric R)} :=
      hgK.1 (set_val x).
    exact (continuous_comp h1 h2).
  - apply: (real_function_compact_support_in_closed_set
      (K := (fun x : UT => (set_val x : RnM)) @^-1` (spt g))).
    + have hc : compact ((spt g) : set RM) :=
        (inner_norm_compact_topology_iff hBn (spt g)).1
          (test_field_support_compact hg).
      exact: (set_type_compact_preimage hc (fun _ _ => I)).
    + apply: (@preimage_closed _ _ (fun x : UT => (set_val x : RnM))
        (spt g)); last exact: closed_closure.
      by move=> x _; exact: test_domain_val_continuous.
    + move=> x hx; rewrite /f (test_field_zero_off_support hx).
      exact: (inner_norm0 hBn).
apply: le_trans (extended_supremum_upper (representation_gauge hfK hf0)
  (x := SV psi) _) _.
  exists psi; split=> // x.
  by change (NX (tv psi (set_val x)) <= f x); rewrite hpsi.
have hle := radon_value_le_measure hm hr hfK (radon_open_measurable hr hG')
  ler01 (fun x => hb (set_val x))
  (fun x hx => ltac:(by rewrite /f (test_field_zero_off_support
    (fun h => hx (hs _ h))) (inner_norm0 hBn))).
by rewrite mul1e in hle.
Qed.

(** Source for [representation_measure_eq]: blueprint al:4.2:lem,
    "‖δV‖ is the variation measure of Federer 4.1.5": the Radon measure ρ
    of the representation equals ‖δV‖ on all sets. The two agree on open
    sets, and both are the infima of their values on open supersets.
    Direct formalisation. *)
Theorem representation_measure_eq (A : set RnM) :
  rho ((fun x : UT => (set_val x : RnM)) @^-1` A) = total_first_variation V A.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: le_ereal_inf_tmp=> _ [G [hG hAG ->]].
  apply: le_trans (representation_open_le hG).
  by apply: (measure_mono hm)=> x; exact: hAG.
- apply: (radon_outer_greatest hr)=> W hW hAW.
  have [O hO hOW] : exists2 O : set RM, open O & set_val @^-1` O = W := hW.
  have hOn : @open RnM O by apply/(inner_norm_openP hBn O).
  have hAO : A `<=` O.
    move=> x hx; have : W (test_domain_point x) by apply: hAW.
    by rewrite -hOW.
  apply: le_trans (total_first_variation_mono V hAO) _.
  rewrite (total_first_variation_open V hOn) -hOW.
  exact: representation_open_ge.
Qed.

Local Notation jv := (fun x : UT => (set_val x : RnM)).

(** Source for [representation_field]: Allard 4.3, p. 435: the field
    η(V; ·), obtained from the dual valued density of Federer 4.1.5 through
    the inner product. Definition. *)
Definition representation_field (y : Rn) : Rn :=
  dual_vector (kk (test_domain_point y)).

(** Source for [representation_pushforward]: ‖δV‖ is the image of ρ
    under the inclusion of the subtype. Supporting lemma. *)
Lemma representation_pushforward :
  total_first_variation V = measure_pushforward jv rho.
Proof.
by apply: funext=> A; rewrite /measure_pushforward representation_measure_eq.
Qed.

(** Source for [representation_field_bound]: |η| ≤ 1 everywhere.
    Supporting lemma. *)
Lemma representation_field_bound (y : Rn) : NX (representation_field y) <= 1.
Proof.
rewrite /representation_field -(dual_vectorP _).2.
exact: (normalised_distribution_density_unit_bound hrep).
Qed.

(** Source for [representation_field_unit]: Allard 4.3, p. 435: η has
    values in S^{n-1} at ‖δV‖ almost all points. Direct formalisation. *)
Lemma representation_field_unit :
  measure_almost_everywhere (total_first_variation V)
    [set y : RnM | NX (representation_field y) = 1].
Proof.
have h := normalised_distribution_density_unit_norm hrep.
rewrite /measure_almost_everywhere representation_pushforward
  /measure_pushforward.
suff -> : jv @^-1` (~` [set y : RnM | NX (representation_field y) = 1]) =
    ~` [set x : UT | DN (kk x) = 1] by [].
apply/seteqP; split=> x /=.
- by rewrite /representation_field test_domain_point_val -(dual_vectorP _).2.
- by rewrite /representation_field test_domain_point_val -(dual_vectorP _).2.
Qed.

(** Source for [representation_field_measurable]: Allard 4.3, p. 435: η
    is ‖δV‖ measurable, in the form: [x ↦ v • η(x)] is ‖δV‖ measurable for
    every v ∈ R^n. Direct formalisation. *)
Lemma representation_field_measurable (v : Rn) :
  is_measure_measurable_function (total_first_variation V)
    (real_total_integrand (fun y : RnM => Bn v (representation_field y))).
Proof.
rewrite representation_pushforward.
apply: pushforward_function_measurable_from_composition.
have hk := distribution_representation_weak_measurable hbase.
have h := @weak_dual_scalar_evaluation_measurable R UT Rn YD ed kk OD hO rho
  hm hk v.
apply: (measurable_function_graph_equivalent _ h)=> x y.
change (partial_function_graph
    (real_total_integrand (fun x : UT => ed (kk x) v)) x y <->
  partial_function_graph (real_total_integrand
    (fun y : RnM => Bn v (representation_field y))) (jv x) y).
rewrite !real_total_integrand_graph.
by rewrite /representation_field test_domain_point_val (dual_vectorP _).1.
Qed.

(** Source for [representation_integral]: Allard 4.3(2), p. 435:
    δV(g) = ∫ g(x) • η(x) d‖δV‖ x for g ∈ X(R^n). Direct formalisation. *)
Theorem representation_integral (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  is_measure_integral (total_first_variation V)
    (real_total_integrand (fun y : RnM => Bn (g y) (representation_field y)))
    (first_variation V Dg)%:E.
Proof.
move=> hg; have [psi hpsi] := test_field_lift hg.
have hact := distribution_representation_action hbase psi.
rewrite (first_variation_distribution_field hV hg hpsi) in hact.
rewrite representation_pushforward.
have hgraph x y : partial_function_graph (real_total_integrand
      (fun x : UT => ed (kk x) (dvalues psi x))) x y <->
    partial_function_graph (partial_function_precompose jv
      (real_total_integrand
        (fun y : RnM => Bn (g y) (representation_field y)))) x y.
  change (partial_function_graph (real_total_integrand
      (fun x : UT => ed (kk x) (dvalues psi x))) x y <->
    partial_function_graph (real_total_integrand
      (fun y : RnM => Bn (g y) (representation_field y))) (jv x) y).
  rewrite !real_total_integrand_graph.
  rewrite /representation_field test_domain_point_val (dual_vectorP _).1.
  by rewrite -hpsi.
have hint := measure_integral_graph_equivalent hgraph hact.
exact: ((measure_pushforward_integral_iff hm hint.1 _).1 hint).
Qed.

End Identification.

(** Source for [allard_4_3_2]: Allard 4.3(1)–(2), p. 435, for
    M = U = R^n: if ‖δV‖ is a Radon measure, there is a ‖δV‖ measurable
    field η with |η| ≤ 1, |η(x)| = 1 for ‖δV‖ almost all x, and
    δV(g) = ∫ g(x) • η(x) d‖δV‖ x for g ∈ X(R^n). Clause (1) is void since
    Tan(R^n, x) = R^n. Direct formalisation. *)
Theorem allard_4_3_2 (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  exists eta : Rn -> Rn,
    [/\ forall x, NX (eta x) <= 1,
      measure_almost_everywhere (total_first_variation V)
        [set x : RnM | NX (eta x) = 1],
      forall v : Rn, is_measure_measurable_function (total_first_variation V)
        (real_total_integrand (fun x : RnM => Bn v (eta x))) &
      forall g Dg, is_first_variation_test_field setT g Dg ->
        is_measure_integral (total_first_variation V)
          (real_total_integrand (fun x : RnM => Bn (g x) (eta x)))
          (first_variation V Dg)%:E].
Proof.
move=> hV hr.
have hfin (K : set RnM) (hK : compact K) := radon_compact_finite hr hK.
have [rho [kk hrep]] := first_variation_distribution_representation hV hfin.
exists (representation_field kk); split.
- exact: representation_field_bound hrep.
- exact: representation_field_unit hrep.
- exact: representation_field_measurable hrep.
- exact: representation_integral hrep.
Qed.

End Bridge.
