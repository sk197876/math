(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.1 (mr:stress) and 3.3 (def:push), the functional μ_ρ:

      μ_ρ(f) = ∫_{U(0,ρ)} f(u(x)) |Du(x)|^n dL^n x    for f ∈ K(R^{n+1}),

    and the first sentences of 3.4 (mr:push:measure): the integrand is a
    Borel function, μ_ρ is linear and monotone, hence a monotone Daniell
    integral by Federer 2.5.13, p. 106.

    The standing hypotheses of 3.1 enter through the record
    [hsys_push_hypotheses]: u : R^n -> R^{n+1} and Du : R^n -> Hom(R^n,
    R^{n+1}) are Borel maps (the representatives fixed in 3.1) and |Du|^n
    is L^n ⌞ U(0, ρ) summable. The last condition holds for a weak
    solution in the sense of 2.4, since u ∈ W^{1,n}(U, R^{n+1}) and
    U(0, ρ) ⊆ U; see [hsys_push_hypotheses_of_weak_solution] in
    HsysPushSummable.v. The value μ_ρ(f) is the upper
    integral of Federer 2.4.2, p. 81 ([measure_upper_integral]), which
    equals the integral since the integrand is summable
    ([hsys_mu_value_integral]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  HilbertFormCompactness InnerMetric HomInner FiniteNormEquivalence
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci PartialAbsolutePartsGraph MeasureUP MeasureBasic
  MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasureStepIntegralIdentification MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence
  MeasureIntegralBounds MeasureIntegralComparison MeasureAbsoluteSummability
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds
  BorelRegularMeasureUP BorelRegularRestriction TopologicalBorel
  MetricClosedBalls
  BorelFunctionUP BorelFunctionBasic BVCurveMeasurable FunctionLatticeUP
  FunctionLatticeLaws
  FunctionLatticeSeminormUP LatticeAdditiveFunctional CompactSupportFunctionUP
  CompactSupportFunctionLattice MonotoneDaniellIntegralUP
  MonotoneCompactSupportFunctional.
From DPGPR Require Import DgprMainVariation DgprMainMeasure DgprMichaelSimon.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UpperIntegralValue.
Variable R : realType.
Variable T : choiceType.

(** Source for [hsys_upper_integral_value]: Federer 2.4.2, p. 81: if
    ∫ F dμ = a ∈ R, then the upper integral of F is a; hence the real
    number [fine (measure_upper_integral μ F)] is the integral of a
    summable F. *)
Lemma hsys_upper_integral_value (mu : set T -> \bar R)
    (F : partial_function T (extended_real_line R)) (a : R) :
  is_measure_integral mu F a%:E -> fine (measure_upper_integral mu F) = a.
Proof.
move=> ha.
by rewrite (measure_upper_integral_unique (measure_upper_integral_specification
  mu F) ha.2.1).
Qed.

End UpperIntegralValue.

Section CompactBound.
Variable R : realType.
Variable T : topologicalType.

(** Source for [hsys_compact_function_abs_bounded]: Federer 2.5.13,
    p. 106: a continuous function f with compact support is bounded,
    since |f| ∈ K(T)^+ attains its maximum ([dgpr_compact_function_bounded]). *)
Lemma hsys_compact_function_abs_bounded (f : T -> R) :
  compactly_supported_continuous_functions f ->
  exists c : R, forall z, `|f z| <= c.
Proof.
move=> hf.
have hL := @compactly_supported_continuous_functions_lattice R T.
have hpq := function_lattice_add hL (function_lattice_positive_part hL hf)
  (function_lattice_negative_part hL hf).
have habs : (fun z => Order.max (f z) 0 + Order.max (- f z) 0) =
    (fun z => `|f z|).
  apply: funext => z /=; case: (leP 0 (f z)) => hz.
    by rewrite max_r ?addr0 ?ger0_norm // oppr_le0.
  by rewrite max_l ?add0r ?ltr0_norm // oppr_ge0 ltW.
have hp : positive_function_lattice
    (@compactly_supported_continuous_functions R T) (fun z => `|f z|).
  by split; [rewrite -habs | move=> z; exact: normr_ge0].
exact: dgpr_compact_function_bounded hp.
Qed.

End CompactBound.

Section PushSetting.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation KZ := (@compactly_supported_continuous_functions R NTZ).

(** Source for [hsys_hom_norm_ge0]: Kolasiński (2026), 2.1: the norm
    |A| = (A • A)^{1/2} is nonnegative. *)
Lemma hsys_hom_norm_ge0 (A : Hom X Z) : 0 <= hsys_hom_norm A.
Proof. exact: inner_norm_nonnegative. Qed.

(** Source for [hsys_push_hypotheses]: Kolasiński (2026), 3.1: u and Du
    are Borel maps representing the solution and its weak derivative,
    and |Du|^n is L^n ⌞ U(0, ρ) summable (u ∈ W^{1,n}(U, R^{n+1}) by 2.4
    and U(0, ρ) ⊆ U). *)
Record hsys_push_hypotheses (u : X -> Z) (Du : X -> Hom X Z) (rho : R) :
    Prop := {
  (** Source for [hsys_push_u_borel]: Kolasiński (2026), 3.1, u is a
      Borel map. *)
  hsys_push_u_borel : is_borel_function (u : T -> TZ);
  (** Source for [hsys_push_Du_borel]: Kolasiński (2026), 3.1, Du is a
      Borel map. *)
  hsys_push_Du_borel : is_borel_function (Du : T -> HXZ);
  (** Source for [hsys_push_summable]: Kolasiński (2026), 3.4, |Du|^n is
      L^n ⌞ U(0, ρ) summable. *)
  hsys_push_summable : summable_real_functions
    (measure_restrict Leb (hsys_ball 0 rho))
    (fun x => hsys_hom_norm (Du x) ^+ n)
}.

(** Source for [hsys_mu_value]: Kolasiński (2026), 3.3,
    μ_ρ(f) = ∫_{U(0,ρ)} f(u(x)) |Du(x)|^n dL^n x, as the upper integral of
    Federer 2.4.2, p. 81. *)
Definition hsys_mu_value (u : X -> Z) (Du : X -> Hom X Z) (rho : R)
    (f : Z -> R) : R :=
  fine (measure_upper_integral (measure_restrict Leb (hsys_ball 0 rho))
    (real_total_integrand (fun x => f (u x) * hsys_hom_norm (Du x) ^+ n))).

Variables (u : X -> Z) (Du : X -> Hom X Z) (rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Local Notation lam := (measure_restrict Leb (hsys_ball 0 rho)).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hlam : is_measure lam := measure_restrict_is_measure hLm _.

(** Source for [hsys_ball_borel]: Federer 2.8.1 and 2.2.1: the open ball
    U(0, ρ) of R^n is open, hence a Borel set. *)
Lemma hsys_ball_borel : borel_set (hsys_ball 0 rho : set T).
Proof.
apply: open_borel_set.
have -> : (hsys_ball 0 rho : set T) = [set y : T | mdist (0 : T) y < rho].
  by apply/seteqP; split=> y /=;
    rewrite inner_metric_distanceE -opprB inner_normN.
exact: metric_open_ball_open.
Qed.

(** Source for [hsys_lam_borel_regular]: Federer 2.6.5, p. 120, and
    2.2.3, p. 62: L^n ⌞ U(0, ρ) is Borel regular. *)
Lemma hsys_lam_borel_regular : is_borel_regular_measure lam.
Proof.
exact: (borel_regular_restrict_borel hLm (euclidean_lebesgue_borel_regular R n)
  hsys_ball_borel).
Qed.

(** Source for [hsys_compose_measurable]: Kolasiński (2026), 3.4,
    "since u and Du are Borel maps, the integrands in 3.3 are Borel
    functions": f ∘ u is L^n ⌞ U(0, ρ) measurable for continuous
    f : R^{n+1} -> R (Federer 2.3.2 and 2.2.3). *)
Lemma hsys_compose_measurable (f : Z -> R) :
  continuous (f : NTZ -> real_line_metric R) ->
  is_measure_measurable_function lam (real_total_integrand (fun x => f (u x))).
Proof.
move=> hf; apply: (measurable_partial_real_embedding hlam).
apply: (borel_map_measure_measurable hlam hsys_lam_borel_regular).
apply: (borel_function_composition (hsys_push_u_borel hP)).
apply: continuous_borel_function => z.
exact: continuous_comp (@euclidean_distribution_inner_to_norm R n.+1 z) (hf z).
Qed.

(** Source for [hsys_mu_integrand_summable]: Kolasiński (2026), 3.4:
    for f ∈ K(R^{n+1}) the integrand f(u(x)) |Du(x)|^n is L^n ⌞ U(0, ρ)
    summable, since |f| <= c and |Du|^n is summable (Federer 2.4.9). *)
Lemma hsys_mu_integrand_summable (f : Z -> R) :
  KZ f -> summable_real_functions lam
    (fun x => f (u x) * hsys_hom_norm (Du x) ^+ n).
Proof.
move=> hf; have [c hc] := hsys_compact_function_abs_bounded hf.
have [a ha] := hsys_push_summable hP.
have hm := dgpr_real_total_multiply_measurable hlam
  (hsys_compose_measurable hf.1) ha.1.
have hdom : measure_almost_everywhere lam (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand
      (fun x => f (u x) * hsys_hom_norm (Du x) ^+ n)))
    (real_total_integrand (fun x => c * hsys_hom_norm (Du x) ^+ n))).
  apply: (measure_almost_everywhere_mono hlam _
    (measure_almost_everywhere_true hlam)) => x _.
  exists (`|f (u x) * hsys_hom_norm (Du x) ^+ n|)%:E,
    (c * hsys_hom_norm (Du x) ^+ n)%:E; split.
    exists (f (u x) * hsys_hom_norm (Du x) ^+ n)%:E.
    by split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin normrM (ger0_norm (exprn_ge0 _ (hsys_hom_norm_ge0 _))).
  by apply: ler_wpM2r; [exact: exprn_ge0 (hsys_hom_norm_ge0 _) | exact: hc].
have [hs _] := measure_dominated_summable hlam hm
  (summable_real_scale hlam c (ex_intro _ a ha)) hdom.
exact: hs.
Qed.

(** Source for [hsys_mu_value_integral]: Kolasiński (2026), 3.3: for
    f ∈ K(R^{n+1}), μ_ρ(f) is the integral
    ∫_{U(0,ρ)} f(u(x)) |Du(x)|^n dL^n x. *)
Lemma hsys_mu_value_integral (f : Z -> R) : KZ f ->
  is_measure_integral lam
    (real_total_integrand (fun x => f (u x) * hsys_hom_norm (Du x) ^+ n))
    (hsys_mu_value u Du rho f)%:E.
Proof.
move=> hf; have [a ha] := hsys_mu_integrand_summable hf.
by rewrite /hsys_mu_value (hsys_upper_integral_value ha).
Qed.

(** Source for [hsys_mu_daniell]: Kolasiński (2026), 3.4: μ_ρ is linear
    and μ_ρ(f) >= 0 for f ∈ K(R^{n+1})^+; hence μ_ρ is monotone, and
    Federer 2.5.13, p. 106 ([monotone_compact_support_linear_daniell]),
    shows that it is a monotone Daniell integral in the sense of 2.5.6. *)
Lemma hsys_mu_daniell :
  is_monotone_daniell_integral KZ (hsys_mu_value u Du rho).
Proof.
have hLC := @finite_norm_locally_compact R Z n.+1 (@coordinate_basis R n.+1)
  (@coordinate_basisP R n.+1) NZ hNZ.
apply: (monotone_compact_support_linear_daniell (@metric_hausdorff R NTZ) hLC).
  split.
    move=> f g hf hg.
    have hfg : KZ (fun z => f z + g z).
      exact: (function_lattice_add
        (@compactly_supported_continuous_functions_lattice R NTZ) hf hg).
    have hi := real_total_integral_add hlam (hsys_mu_value_integral hf)
      (hsys_mu_value_integral hg).
    apply: hsys_upper_integral_value.
    apply: (measure_integral_graph_equivalent _ hi) => x z.
    by rewrite !real_total_integrand_graph mulrDl.
  move=> c f hf.
  have hi := real_total_integral_scale hlam c (hsys_mu_value_integral hf).
  apply: hsys_upper_integral_value.
  apply: (measure_integral_graph_equivalent _ hi) => x z.
  by rewrite !real_total_integrand_graph mulrA.
move=> f g hf hg hfg.
rewrite -lee_fin.
apply: (measure_integral_monotone hlam (hsys_mu_value_integral hf)
  (hsys_mu_value_integral hg)).
apply: (measure_almost_everywhere_mono hlam _
  (measure_almost_everywhere_true hlam)) => x _.
exists (f (u x) * hsys_hom_norm (Du x) ^+ n)%:E,
  (g (u x) * hsys_hom_norm (Du x) ^+ n)%:E.
split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
rewrite lee_fin; apply: ler_wpM2r; last exact: hfg.
by rewrite exprn_ge0 // hsys_hom_norm_ge0.
Qed.

End PushSetting.
