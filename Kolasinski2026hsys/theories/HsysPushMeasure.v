(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.4 (mr:push:measure): the Radon measure μ_ρ over R^{n+1} associated
    with the monotone Daniell integral μ_ρ of 3.3, and 3.4(1):

      μ_ρ(E) = ∫_{U(0,ρ) ∩ u^{-1}[E]} |Du|^n dL^n
      for every Borel set E ⊆ R^{n+1}.

    Sources: Federer 2.1.2, p. 54 (image measures), 2.2.2(1), p. 60,
    2.4.10, p. 85, 2.4.18, p. 90, 2.5.3, p. 94, and 2.5.14, pp. 107–108.

    The proof follows the manuscript: for open sets V the functions φ_j
    of 3.4 (HsysPushCutoffs.v) and Federer 2.4.7, p. 84, applied to both
    sides of ∫ φ_j dμ_ρ = ∫_{U(0,ρ)} φ_j(u(x)) |Du(x)|^n dL^n x; then
    closed sets, then Borel sets by 2.2.2(1). The right-hand side of
    3.4(1), as a function of E, is the image measure
    u_#(L^n ⌞ U(0, ρ) ⌞ |Du|^n) ([hsys_push_image]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  HilbertFormCompactness InnerMetric HomInner FiniteNormEquivalence
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanNormCountableBase CountableOpenBaseUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialFunctionExtensionality
  PartialDensityProduct PartialZeroExtension PartialZeroExtensionLaws
  PartialExtendedOrderLoci MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral MeasureDensityUP MeasureDensity MeasureChangeOfDensity
  DensityCharacteristicIntegral MeasurePushforward PushforwardIntegral
  PushforwardMeasurableSets SummableRealFunctionUP
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity TopologicalBorel
  BorelFunctionUP BorelFunctionBasic ClosedApproximationUP
  BorelClosedApproximation FunctionLatticeUP FunctionLatticeLevelFamilies
  CompactSupportFunctionUP CompactSupportFunctionLattice
  RealIntegralFunctionalUP MonotoneDaniellIntegralUP
  CharacteristicFunctionUP MeasureCharacteristicIntegral ExtendedRealOrderLimit
  RealNonnegativeIntegralValueLimit RealIncreasingIntegralLimit.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysDaniellRadonUP HsysDaniellRadon HsysPushCutoffs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OpenAgreement.
Local Open Scope ereal_scope.
Variable R : realType.
Variable T : metricType R.

(** Source for [hsys_closed_agreement]: Kolasiński (2026), 3.4, "both
    sides of (1) are finite and additive on Borel sets; hence (1) also
    holds for closed sets": if two measures over T agree on open sets,
    are finite and measure all Borel sets, they agree on closed sets
    (Federer 2.1.3(3), p. 55). *)
Lemma hsys_closed_agreement (mu nu : set T -> \bar R) : is_measure nu ->
  (forall B, borel_set B -> measure_measurable mu B) ->
  (forall B, borel_set B -> measure_measurable nu B) ->
  nu setT < +oo -> (forall V, open V -> mu V = nu V) ->
  forall C, closed C -> mu C = nu C.
Proof.
move=> hn hmB hnB hfin heq C hC.
have hCB : borel_set C := closed_borel_set hC.
have hCo : open (~` C) := closed_openC hC.
have hmu := hmB C hCB setT.
have hnu := hnB C hCB setT.
rewrite setTI setTD in hmu hnu.
have hfC : nu (~` C) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hn _)).
  exact: le_lt_trans (measure_mono hn (@subsetT _ _)) hfin.
move: hnu hmu; rewrite (heq _ openT) (heq _ hCo) => hnu hmu.
by rewrite -(addeK (mu C) hfC) -hmu hnu addeK.
Qed.

(** Source for [hsys_borel_le]: Kolasiński (2026), 3.4: "By 2.2.2(1),
    μ_ρ(E) is the supremum of the numbers μ_ρ(C) corresponding to closed
    sets C ⊆ E. Hence μ_ρ(E) does not exceed the right-hand side";
    Federer 2.2.2(1), p. 60 ([metric_borel_closed_approximation]). *)
Lemma hsys_borel_le (mu nu : set T -> \bar R) :
  is_measure mu -> is_measure nu ->
  (forall B, borel_set B -> measure_measurable mu B) -> mu setT < +oo ->
  (forall C, closed C -> mu C = nu C) ->
  forall B, borel_set B -> mu B <= nu B.
Proof.
move=> hm hn hmB hfin heq B hB.
have ho U : open U -> measure_measurable mu U.
  by move=> hU; apply: hmB; exact: open_borel_set.
have hBf : mu B < +oo := le_lt_trans (measure_mono hm (@subsetT _ B)) hfin.
have happ := metric_borel_closed_approximation hm ho hB hBf.
apply/lee_addgt0Pr => e he.
have [C [hC [hCB hCe]]] := happ e he.
have hBC : B `&` C = C.
  by apply/seteqP; split=> x; [case | move=> hx; split => //; exact: hCB].
rewrite (hmB C (closed_borel_set hC) B) hBC (heq C hC).
have hCBn := measure_mono hn hCB.
apply: leeD; first exact: hCBn.
exact: ltW.
Qed.

(** Source for [hsys_open_agreement_borel]: Kolasiński (2026), 3.4:
    two measures over a metric space measuring all Borel sets, finite,
    and agreeing on open sets, agree on Borel sets; the closed sets by
    [hsys_closed_agreement], then [hsys_borel_le] for both orders, as
    in the last paragraph of the proof of (1) in 3.4. *)
Theorem hsys_open_agreement_borel (mu nu : set T -> \bar R) :
  is_measure mu -> is_measure nu ->
  (forall B, borel_set B -> measure_measurable mu B) ->
  (forall B, borel_set B -> measure_measurable nu B) ->
  nu setT < +oo -> (forall V, open V -> mu V = nu V) ->
  forall B, borel_set B -> mu B = nu B.
Proof.
move=> hm hn hmB hnB hfin heq B hB.
have hmfin : mu setT < +oo by rewrite (heq _ openT).
have hC := hsys_closed_agreement hn hmB hnB hfin heq.
apply/eqP; rewrite eq_le (hsys_borel_le hm hn hmB hmfin hC hB) /=.
apply: (hsys_borel_le hn hm hnB hfin _ hB) => C hCc.
exact: esym (hC C hCc).
Qed.

End OpenAgreement.

Section PushMeasure.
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
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation KZ := (@compactly_supported_continuous_functions R NTZ).

(** Source for [hsys_mu_measure]: Kolasiński (2026), 3.4: the Radon
    measure μ_ρ over R^{n+1} associated with the monotone Daniell
    integral μ_ρ of 3.3 ([hsys_mu_daniell]), Federer 2.5.14, p. 107. *)
Definition hsys_mu_measure (u : X -> Z) (Du : X -> Hom X Z) (rho : R)
    (hP : hsys_push_hypotheses u Du rho) : set NTZ -> \bar R :=
  hsys_daniell_radon (hsys_mu_daniell hP).

(** Source for [hsys_push_density]: Kolasiński (2026), 3.4, the density
    |Du|^n of the measure L^n ⌞ U(0, ρ) ⌞ |Du|^n (Federer 2.4.10,
    p. 85). *)
Definition hsys_push_density (Du : X -> Hom X Z) :=
  real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n).

(** Source for [hsys_push_image]: the image measure
    u_#(L^n ⌞ U(0, ρ) ⌞ |Du|^n) over R^{n+1}, Federer 2.1.2, p. 54, and
    2.4.10, p. 85; by 3.4(1) it agrees with μ_ρ on Borel sets. *)
Definition hsys_push_image (u : X -> Z) (Du : X -> Hom X Z) (rho : R) :
    set NTZ -> \bar R :=
  measure_pushforward (u : T -> NTZ) (measure_with_density
    (measure_restrict Leb (hsys_ball 0 rho)) (hsys_push_density Du)).

Variables (u : X -> Z) (Du : X -> Hom X Z) (rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Local Notation lam := (measure_restrict Leb (hsys_ball 0 rho)).
Local Notation theta := (hsys_push_density Du).
Local Notation lamt := (measure_with_density lam theta).
Local Notation mu := (hsys_mu_measure hP).
Local Notation nu := (hsys_push_image u Du rho).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hlam : is_measure lam := measure_restrict_is_measure hLm _.

(** Source for [hsys_push_density_nonnegative]: |Du|^n >= 0, as
    required in Federer 2.4.10, p. 85. *)
Lemma hsys_push_density_nonnegative :
  measure_almost_everywhere lam (partial_extended_nonnegative_locus theta).
Proof.
apply: (measure_almost_everywhere_mono hlam _
  (measure_almost_everywhere_true hlam)) => x _.
exists (hsys_hom_norm (Du x) ^+ n)%:E; split.
  exact/real_total_integrand_graph.
by rewrite lee_fin exprn_ge0 // hsys_hom_norm_ge0.
Qed.

(** Source for [hsys_push_density_measurable]: |Du|^n is L^n ⌞ U(0, ρ)
    measurable, being summable by 3.4. *)
Lemma hsys_push_density_measurable : is_measure_measurable_function lam theta.
Proof. by have [a ha] := hsys_push_summable hP; exact: ha.1. Qed.

Let hlamt : is_measure lamt :=
  measure_with_density_is_measure hlam hsys_push_density_nonnegative.
Let hnu : is_measure nu := measure_pushforward_is_measure _ hlamt.

(** Source for [hsys_push_image_borel_measurable]: Kolasiński (2026),
    3.4: u^{-1}[E] is a Borel set for Borel E since u is a Borel map;
    hence it is L^n ⌞ U(0, ρ) measurable (Federer 2.2.3, p. 62), and
    measurable for the density measure (2.4.10, p. 85); thus E is
    measurable for the image measure (2.1.2, p. 54). *)
Lemma hsys_push_preimage_measurable (E : set NTZ) :
  borel_set E -> measure_measurable lam ((u : T -> NTZ) @^-1` E).
Proof.
move=> hE.
have hE' : borel_set (E : set TZ).
  exact: borel_function_preimage (continuous_borel_function
    (@euclidean_distribution_inner_to_norm R n.+1)) _ hE.
have hr := borel_regular_borel_measurable hlam (hsys_lam_borel_regular n rho).
apply: hr.
exact: borel_function_preimage (hsys_push_u_borel hP) _ hE'.
Qed.

(** Source for [hsys_push_image_borel_measurable]: Federer 2.1.2,
    p. 54, and 2.4.10, p. 85: every Borel set is measurable for
    u_#(L^n ⌞ U(0, ρ) ⌞ |Du|^n). *)
Lemma hsys_push_image_borel_measurable (E : set NTZ) :
  borel_set E -> measure_measurable nu E.
Proof.
move=> hE; apply: pushforward_measurable_from_preimage.
apply: (measure_with_density_measurable hlam hsys_push_density_nonnegative).
exact: hsys_push_preimage_measurable.
Qed.

(** Source for [hsys_push_image_subset_integral]: Federer 2.4.10,
    p. 85: for Borel E,
    u_#(L^n ⌞ U(0,ρ) ⌞ |Du|^n)(E) = ∫_{U(0,ρ) ∩ u^{-1}[E]} |Du|^n dL^n. *)
Lemma hsys_push_image_subset_integral (E : set NTZ) : borel_set E ->
  is_measure_subset_integral lam ((u : T -> NTZ) @^-1` E) theta (nu E).
Proof.
move=> hE.
exact: (measurable_density_subset_integral hlam (measure_with_density_laws _ _)
  hsys_push_density_nonnegative hsys_push_density_measurable
  (hsys_push_preimage_measurable hE)).
Qed.

(** Source for [hsys_push_image_finite]: Kolasiński (2026), 3.4: the
    total mass ∫_{U(0,ρ)} |Du|^n dL^n of the image measure is finite. *)
Lemma hsys_push_image_finite : (nu setT < +oo)%E.
Proof.
have [a ha] := hsys_push_summable hP.
have hs := hsys_push_image_subset_integral (open_borel_set openT).
have hext : partial_function_zero_extension (0 : extended_real_line R)
    ((u : T -> NTZ) @^-1` setT) theta = theta.
  apply: partial_function_graph_extensionality => x z.
  rewrite preimage_setT; exact: partial_zero_extension_whole_graph.
rewrite /is_measure_subset_integral hext in hs.
by rewrite (measure_integral_unique hs ha) ltry.
Qed.

(** Source for [hsys_open_cut_eventually]: Kolasiński (2026), 3.4: the
    functions φ_j of 3.4 increase to the characteristic function of an
    open set V; for each z, φ_j(z) equals its value for all large j. *)
Lemma hsys_open_cut_eventually (V : set NTZ) (z : Z) : open V ->
  exists k, forall j, (k <= j)%N ->
    hsys_open_cut V j z = if pselect (V z) then 1 else 0.
Proof.
move=> hV; case: pselect => hz; first exact: hsys_open_cut_on.
by exists 0%N => j _; exact: hsys_open_cut_off.
Qed.

(** Source for [hsys_3_4_open_integral]: Kolasiński (2026), 3.4(1) for
    open sets V: μ_ρ(V) = ∫_{U(0,ρ) ∩ u^{-1}[V]} |Du|^n dL^n. The
    functions φ_j ∈ K(R^{n+1})^+ of 3.4 ([hsys_open_cut]) increase to the
    characteristic function χ_V of V. We put f = φ_j in
    ∫ f dμ_ρ = ∫_{U(0,ρ)} f(u(x)) |Du(x)|^n dL^n x and apply Federer
    2.4.7, p. 84, to both sides: the left side tends to
    ∫ χ_V dμ_ρ = μ_ρ(V) ([real_nonnegative_integral_value_limit]), hence
    ∫_{U(0,ρ)} χ_V(u(x)) |Du(x)|^n dL^n x = μ_ρ(V)
    ([real_nonnegative_increasing_integral_limit]). *)
Theorem hsys_3_4_open_integral (V : set NTZ) : open V ->
  is_measure_subset_integral lam ((u : T -> NTZ) @^-1` V) theta (mu V).
Proof.
move=> hV.
have hmu := hsys_daniell_radon_is_measure (hsys_mu_daniell hP).
pose chi (z : Z) : R := if pselect (V z) then 1 else 0.
have hs : is_characteristic_function V (chi : NTZ -> real_line_metric R).
  by split=> z hz; rewrite /chi; case: pselect.
have hVm : measure_measurable mu V.
  apply: (borel_regular_borel_measurable hmu); last exact: open_borel_set.
  exact: radon_borel_regular hmu (hsys_daniell_radon_radon _).
have hchi : is_measure_integral mu (real_total_integrand chi) (mu V).
  have h := measure_characteristic_integral hmu hs hVm; exact: h.
have hc z := hsys_open_cut_eventually z hV.
have hlim : extended_order_limit
    (fun j => (hsys_mu_value u Du rho (hsys_open_cut V j))%:E) (mu V).
  apply: (@real_nonnegative_integral_value_limit R NTZ mu hmu
    (fun j => hsys_open_cut V j) chi) => //.
  - by move=> j z; exact: hsys_open_cut_ge0.
  - by move=> j z; exact: hsys_open_cut_mono.
  - by move=> z; exact: hsys_eventually_limit (hc z).
  - move=> j; exact: hsys_daniell_radon_integral (hsys_mu_daniell hP) _
      (hsys_open_cut_KP V j).1.
have hR : is_measure_integral lam
    (real_total_integrand (fun x => chi (u x) * hsys_hom_norm (Du x) ^+ n))
    (mu V).
  apply: (@real_nonnegative_increasing_integral_limit R T lam hlam
    (fun j x => hsys_open_cut V j (u x) * hsys_hom_norm (Du x) ^+ n)
    (fun x => chi (u x) * hsys_hom_norm (Du x) ^+ n)
    (fun j => (hsys_mu_value u Du rho (hsys_open_cut V j))%:E)) => //.
  - move=> j x; rewrite mulr_ge0 ?hsys_open_cut_ge0 //.
    by rewrite exprn_ge0 ?hsys_hom_norm_ge0.
  - move=> j x; apply: ler_wpM2r; last exact: hsys_open_cut_mono.
    by rewrite exprn_ge0 ?hsys_hom_norm_ge0.
  - move=> x; apply: hsys_eventually_limit.
    have [k hk] := hc (u x); exists k => j hj; by rewrite hk.
  - move=> j; have h := hsys_mu_value_integral hP (hsys_open_cut_KP V j).1.
    exact: h.
apply: (measure_integral_graph_equivalent _ hR) => x z.
rewrite real_total_integrand_graph /chi; case: pselect => hv.
  have hv' : ((u : T -> NTZ) @^-1` V) x := hv.
  rewrite partial_function_zero_extension_on // mul1r.
  by rewrite /hsys_push_density real_total_integrand_graph.
have hv' : ~ ((u : T -> NTZ) @^-1` V) x := hv.
by rewrite partial_function_zero_extension_off // mul0r.
Qed.

(** Source for [hsys_3_4_open]: Kolasiński (2026), 3.4(1) for open
    sets V, written with the image measure:
    μ_ρ(V) = u_#(L^n ⌞ U(0,ρ) ⌞ |Du|^n)(V), since both sides equal
    ∫_{U(0,ρ) ∩ u^{-1}[V]} |Du|^n dL^n ([hsys_3_4_open_integral],
    [hsys_push_image_subset_integral]). *)
Theorem hsys_3_4_open (V : set NTZ) : open V -> mu V = nu V.
Proof.
move=> hV; apply: (measure_integral_unique (hsys_3_4_open_integral hV)).
exact: hsys_push_image_subset_integral (open_borel_set hV).
Qed.

(** Source for [hsys_3_4_image]: Kolasiński (2026), 3.4(1):
    μ_ρ(E) = u_#(L^n ⌞ U(0,ρ) ⌞ |Du|^n)(E) for every Borel set
    E ⊆ R^{n+1} ([hsys_open_agreement_borel]). *)
Theorem hsys_3_4_image (E : set NTZ) : borel_set E -> mu E = nu E.
Proof.
apply: (hsys_open_agreement_borel
  (hsys_daniell_radon_is_measure (hsys_mu_daniell hP)) hnu _
  hsys_push_image_borel_measurable hsys_push_image_finite hsys_3_4_open).
move=> B hB; apply: (borel_regular_borel_measurable
  (hsys_daniell_radon_is_measure (hsys_mu_daniell hP))) => //.
exact: radon_borel_regular (hsys_daniell_radon_is_measure _)
  (hsys_daniell_radon_radon _).
Qed.

(** Source for [hsys_3_4_1]: Kolasiński (2026), 3.4(1):
    μ_ρ(E) = ∫_{U(0,ρ) ∩ u^{-1}[E]} |Du|^n dL^n for every Borel set
    E ⊆ R^{n+1}; the integral over U(0, ρ) ∩ u^{-1}[E] is that of
    Federer 2.4.6, p. 84, with respect to L^n ⌞ U(0, ρ). *)
Theorem hsys_3_4_1 (E : set NTZ) : borel_set E ->
  is_measure_subset_integral (measure_restrict Leb (hsys_ball 0 rho))
    ((u : T -> NTZ) @^-1` E)
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n))
    (hsys_mu_measure hP E).
Proof.
move=> hE; rewrite (hsys_3_4_image hE).
exact: hsys_push_image_subset_integral.
Qed.

(** Source for [hsys_3_4_integral]: Kolasiński (2026), 3.4:
    μ_ρ(f) = ∫ f dμ_ρ for f ∈ K(R^{n+1}), Federer 2.5.14, p. 107. *)
Lemma hsys_3_4_integral (f : Z -> R) : KZ f ->
  is_measure_integral mu (real_total_integrand f) (hsys_mu_value u Du rho f)%:E.
Proof. exact: hsys_daniell_radon_integral. Qed.

(** Source for [hsys_mu_measure_finite]: Kolasiński (2026), 3.4:
    μ_ρ(R^{n+1}) = ∫_{U(0,ρ)} |Du|^n dL^n < ∞. *)
Lemma hsys_mu_measure_finite : (mu setT < +oo)%E.
Proof.
rewrite (hsys_3_4_image (open_borel_set openT)).
exact: hsys_push_image_finite.
Qed.

End PushMeasure.
