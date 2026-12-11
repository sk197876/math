(** Federer (1969), 4.2.26, p. 430. The all-set representative
    bound is equivalent to the corresponding bound on the actual
    metric density in positive degree. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness InnerOwnNormTopology
  ExteriorGrading CurrentSpaces CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentMassSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation
  RectifiableCurrentBasic RectifiableIntegerTangentEquivalence
  AdmissibleDeformationRectifiableRestriction
  IntegerTangentAmbientMetricGeometry
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureRestrictionSupport
  MeasureDensityUP MeasureDensity MeasureDensityNullSets
  MeasureDensityMeasurable
  PartialExtendedOrderLoci
  MeasureDensityTransfer DensitySupportedRestriction MeasureNullModification
  BorelRegularMeasureUP RadonBorelRegularity
  HausdorffMeasure HausdorffClosedCoverAgreement HausdorffSphericalComparison
  SphericalMetricDensityTheorems MetricDensities
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  TotalScalarCutoff IntegralCurrentClassesUP
  NuRepresentativeDefinition NuRepresentativeDensityBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_rectifiable_positive_integer_amplitude]: the
    natural multiplicity of the actual variation in Federer 4.1.28,
    pp. 385–386, as used in 4.2.26, pp. 430–431. The density
    off the finite carrier is zero by 2.10.19(4), p. 181. *)
Theorem nu_rectifiable_positive_integer_amplitude (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hm : (0 < m)%N)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) m in
  let G := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
  @is_rectifiable_current R h2 n U hU m T ->
  exists B : set (R_n R n), exists k : R_n R n -> nat,
    (H B < +oo)%E /\ B `<=` U /\ (forall x, ~ B x -> k x = 0%N) /\
    G = measure_with_density H (real_total_integrand (fun x => (k x)%:R)) /\
    measure_almost_everywhere H [set x |
      partial_function_graph (@metric_density R XT m G) x ((k x)%:R)%:E].
Proof.
move=> XT H G hRect.
pose X := R_n R n.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose HN := @hausdorff_measure R XT m.
have hH := @hausdorff_measure_is_measure R IT m.
have hHN : HN = H.
  apply: funext => A.
  exact: @inner_own_norm_hausdorff R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m A.
have hComp := rectifiable_current_compact_support hRect.
have hChar := (@rectifiable_integer_tangent_equivalence R h2 n m
  U hU T hm hComp).1 hRect.
have [B [g [hB [hBR [hSpt [_ [_ [_ [hVariation [_ hGeometry]]]]]]]]]] :=
  @integer_tangent_ambient_metric_geometry R h2 n m U hU T hComp hT hChar.
have hBU : B `<=` U by move=> x hx; exact: (hSpt x hx).1.
pose mu := measure_restrict H B.
have hMu := measure_restrict_is_measure hH B.
pose k x := @current_vector_mass R h2 n m (g x).
pose f := total_scalar_cutoff B k.
have hK0 x : 0 <= k x :=
  real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (g x).
have hG : is_measure G :=
  @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hRegG := radon_borel_regular hG
  (@current_compact_open_ambient_variation_radon R h2 n m U hU T hT hComp).
have hD : is_measure_density mu (real_total_integrand k) G.
  rewrite /G hVariation; exact: measure_with_density_laws.
have hG0 : G (~` B) = 0%E.
  apply: (@measure_density_null_set R X mu G hMu _ _ hD).
  change (H (B `&` ~` B) = 0%E); rewrite setICr.
  exact: measure_empty hH.
have hGRestr : measure_restrict G B = G.
  apply: funext => A; rewrite /measure_restrict.
  apply: (@measure_null_modification_value R X G hG _ _ (~` B) hG0) => x hx.
  have hb : B x by apply: contrapT.
  split; [by move=> [_ hxa]|by move=> hxa; split].
have hGFinite : (G setT < +oo)%E.
  have [K hK] := hRect.
  rewrite /G current_open_ambient_variation_total.
  exact: rectifiable_current_finite_mass hK.
have hGBmeas : measure_measurable G B.
  apply: (@measure_density_preserves_measurable_sets R X mu G hMu _ B hD).
  - apply: (measure_almost_everywhere_mono hMu _
      (measure_almost_everywhere_true hMu)).
    move=> x _; exists (k x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite lee_fin.
  exact: measure_restrict_support_measurable hH B.
have hDensityOff := @federer_2_10_19_4 R XT m G B hG hRegG hGBmeas
  (le_lt_trans (measure_mono hG (subsetT B)) hGFinite).
rewrite hGRestr in hDensityOff.
pose P := [set x | partial_function_graph (@metric_density R XT m G) x 0%E].
have hOff : measure_almost_everywhere_on H (~` B) P.
  change (H ((~` B) `\` P) = 0%E).
  have hCmp := @hausdorff_measure_le_spherical_measure R XT m ((~` B) `\` P).
  change (is_true (HN ((~` B) `\` P) <=
      @spherical_measure R XT m ((~` B) `\` P))%E) in hCmp.
  change (@spherical_measure R XT m ((~` B) `\` P) = 0%E) in hDensityOff.
  rewrite hHN hDensityOff in hCmp.
  apply/eqP; by rewrite eq_le hCmp (measure_nonnegative hH).
pose Pk := [set x | exists q : nat, k x = q%:R /\
  partial_function_graph (@metric_density R XT m G) x (q%:R)%:E].
have hOn : measure_almost_everywhere_on H B Pk.
  change (measure_almost_everywhere mu Pk).
  apply: (measure_almost_everywhere_mono hMu _ hGeometry)
    => x [q [_ [_ [hq [hDAt _]]]]].
  exists q; by split.
have hActual : measure_almost_everywhere H [set x | exists q : nat,
    f x = q%:R /\ partial_function_graph (@metric_density R XT m G) x
      (q%:R)%:E].
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH
      ((measure_almost_everywhere_on_implication H B _).1 hOn)
      ((measure_almost_everywhere_on_implication H (~` B) P).1 hOff)))
    => x [hOnX hOffX].
  have [hx|hx] := pselect (B x).
  - have [q [hq hAt]] := hOnX hx; exists q; split; last exact hAt.
    by rewrite /f (total_scalar_cutoff_on k hx).
  exists 0%N; split; last exact: hOffX hx.
  by rewrite /f (total_scalar_cutoff_off k hx).
pose rho := measure_with_density H (real_total_integrand f).
have hRho : is_measure_density H (real_total_integrand f) rho.
  exact: measure_with_density_laws.
have hRhoB : is_measure_density mu (real_total_integrand f) rho.
  apply: (@supported_density_restricted_reference R X H rho hH _ B hRho hB)
    => x hx; apply/real_total_integrand_graph.
  by rewrite /f (total_scalar_cutoff_off k hx).
have hEqDensity : measure_almost_equal mu (real_total_integrand k)
    (real_total_integrand f).
  apply: (measure_almost_everywhere_mono hMu _
    (measure_restrict_almost_everywhere_set hH B)) => x hx.
  exists (k x)%:E; split; first exact/real_total_integrand_graph.
  by rewrite real_total_integrand_graph /f (total_scalar_cutoff_on k hx).
have hEq : G = rho.
  apply: funext; exact: measure_density_unique
    (measure_density_almost_equal hMu hD hEqDensity) hRhoB.
pose a x := if pselect (B x) is left _ then
  xget 0%N [set q : nat | f x = q%:R] else 0%N.
have hAOff x : ~ B x -> a x = 0%N.
  move=> hx; rewrite /a; case: pselect => [hIn|_]; last reflexivity.
  exact: False_rect _ (hx hIn).
have hAGood : measure_almost_everywhere H [set x | f x = (a x)%:R /\
    partial_function_graph (@metric_density R XT m G) x ((a x)%:R)%:E].
  apply: (measure_almost_everywhere_mono hH _ hActual)
    => x [q [hq hAt]].
  have e : f x = (a x)%:R.
    rewrite /a; case: pselect => hx.
    - have hExists : exists j : nat, [set j | f x = j%:R] j by exists q.
      exact (@xgetPex _ 0%N [set q : nat | f x = q%:R] hExists).
    by rewrite /f (total_scalar_cutoff_off k hx).
  split; first exact e.
  have e' : ((a x)%:R : R) = q%:R := eq_trans (esym e) hq.
  by rewrite e'.
have hAF : measure_almost_equal H (real_total_integrand f)
    (real_total_integrand (fun x => (a x)%:R)).
  apply: (measure_almost_everywhere_mono hH _ hAGood) => x [e _].
  exists (f x)%:E; split; first exact/real_total_integrand_graph.
  by rewrite real_total_integrand_graph e.
have hDA : is_measure_density H
    (real_total_integrand (fun x => (a x)%:R)) G.
  rewrite hEq.
  exact (@measure_density_almost_equal R X H rho hH _ _ hRho hAF).
exists B,a; split; first exact hBR.2.
split; first exact hBU.
split; first exact hAOff.
split.
- apply: funext; exact: measure_density_unique hDA
    (measure_with_density_laws H _).
by apply: (measure_almost_everywhere_mono hH _ hAGood) => x [_ hAt].
Qed.

(** Source for [nu_representative_metric_density_iff]:
    the equivalent almost-everywhere bound stated in Federer
    4.2.26, p. 430, in positive degree. The displayed value is
    the partial metric density of the actual ambient variation. *)
Theorem nu_representative_metric_density_iff (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu : nat) (hnu : (0 < nu)%N) (hm : (0 < m)%N)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) m in
  let G := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
  @is_rectifiable_current R h2 n U hU m T ->
  (@nu_representative R h2 n U hU nu m T <->
   measure_almost_everywhere_on H U [set x | exists t : \bar R,
     partial_function_graph (@metric_density R XT m G) x t /\
     (t <= ((nu%:R / 2)%R)%:E)%E]).
Proof.
move=> XT H G hRect.
pose X := R_n R n.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose c := (nu%:R / 2 : R).
have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n.
have hH := @hausdorff_measure_is_measure R IT m.
have hRegularH := borel_regular_is_regular hH
  (@hausdorff_measure_borel_regular R IT m).
have [B [a [hFinite [hBU [hOff [hEq hActual]]]]]] :=
  @nu_rectifiable_positive_integer_amplitude R h2 n m U hU hm T hT hRect.
pose f x := ((a x)%:R : R).
pose rho := measure_with_density H (real_total_integrand f).
have hRho : G = rho := hEq.
have hF0 x : 0 <= f x by rewrite /f ler0n.
split.
- move=> hRep.
  have hBound A : (rho A <= c%:E * H A)%E.
    rewrite -hRho.
    exact: (@nu_representative_bound R h2 n U hU nu m T hRep hT A).
  have hFOff x (hx : ~ B x) : f x = 0 by rewrite /f (@hOff x hx).
  have hF := @nu_density_bound_from_measure R X H hH f c B hFinite
    hFOff (ltW hc) hF0 hBound.
  apply/(measure_almost_everywhere_on_implication H U _).
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH hActual hF)) => x [hDAt hFx].
  move=> _.
  exists (f x)%:E; split; first exact hDAt.
  by rewrite lee_fin.
move=> hBound.
have hBoundI := (measure_almost_everywhere_on_implication H U _).1 hBound.
have hF : measure_almost_everywhere H [set x | f x <= c].
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH hActual hBoundI)) => x [hDAt hAt].
  have [hx|hx] := pselect (U x).
  - have [t [ht hLe]] := hAt hx.
    by move: hLe; rewrite -(partial_function_single_valued hDAt ht) lee_fin.
  have hOffB : ~ B x by move=> hIn; exact: hx (hBU x hIn).
  change (is_true (f x <= c)).
  by rewrite /f (@hOff x hOffB); exact: ltW hc.
split; first exact hRect.
exists hT => A; change (G A <= c%:E * H A)%E; rewrite hRho.
exact: (@nu_density_bound_from_ae R X H hH f c hRegularH hc hF A).
Qed.
