(** Federer (1969), 4.2.2, p. 397: mass estimates for the images
    f#(T restricted to U_r) and h#([0,1] x (T restricted to U_r)) used to
    define f_{#u}T and H_u(f,g)T.  A flat current P of finite mass with
    spt P in {u > 0} is restricted to the open domain {u > 0} and pushed
    forward by the locally Lipschitzian map f; the majorant ||Df|| <= 1/u
    and 4.1.14 give M(f#P) <= ||P||(u^-p) and
    M(h#([0,1] x P)) <= ||P||(|g-f| u^-p). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic NormOpenDomainLaws
  NormClassOneUP NormScalarClassZeroTopology CurrentAffineWeightContinuity
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassRepresentation
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentOpenRestriction CurrentOpenRestrictionMass
  CurrentOpenRestrictionVariation
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzMajorantVariation CurrentCompactMajorantApproximationUP
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainMass
  MeasureUP MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeIntegral MeasureDensity MeasureDensityUP MeasureRestriction
  MeasurePushforward MeasureSubsetIntegral RestrictedUpperIntegral
  PartialFunctionUP PartialFunctionExtensionality PartialZeroExtensionLaws
  PartialExtendedOrderLoci MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP ContinuousRealIntegrandMeasurable
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity
  CurrentProperSupportDomain NormClassZeroTopology OpenLocalLipschitzCompact
  MeasurableFunctionUP PartialZeroExtension ExtendedRealOrderTopology
  AdmissibleDeformationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory
  numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationImageMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  norm_full_domain_interior NY y).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun m => @current_space R h2 n Full hFull m).
Local Notation D := (fun m => @current_space R h2 k FullY hFullY m).
Local Notation M := (fun m => @CurrentMass.value R h2 n m Full hFull).
Local Notation MY := (fun m => @CurrentMass.value R h2 k m FullY hFullY).

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation WT := (current_domain R n W).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Local Notation sigma := (fun x : X => ((u x)^-1 : R^o)).

(** Source for [admissible_inverse_class_zero]: 1/u is continuous on
    {u > 0}; it is the continuous majorant of ||Df|| in Federer 4.2.2,
    p. 397. *)
Lemma admissible_inverse_class_zero :
  norm_class_zero NX (fun t : R^o => `|t|) W sigma.
Proof.
move=> a ha; split; first exact: hW ha.
move=> e he.
have [L [hL [_ hLip]]] := hu.2.
pose c := u a.
have hc : 0 < c := ha.
pose d := Num.min (c / (2 * L)) (e * c ^+ 2 / (2 * L)).
have hd : 0 < d by rewrite /d lt_min !divr_gt0 ?mulr_gt0 ?exprn_gt0.
exists d; split=> // h _ hh.
have hDist := hLip (a + h) a I I.
rewrite real_line_metric_distanceE real_norm_metric_distanceE in hDist.
have hAH : a + h - a = h by rewrite addrC addKr.
rewrite hAH in hDist.
have hd1 : d <= c / (2 * L) by rewrite /d ge_min lexx.
have hd2 : d <= e * c ^+ 2 / (2 * L) by rewrite /d ge_min lexx orbT.
have h2L : 0 < 2 * L by rewrite mulr_gt0.
have hN1 : NX h * (2 * L) < c by rewrite -ltr_pdivlMr // (lt_le_trans hh).
have hN2 : NX h * (2 * L) < e * c ^+ 2 by rewrite -ltr_pdivlMr //
  (lt_le_trans hh).
pose p := u (a + h).
have hDist' : `|c - p| <= L * NX h by rewrite /c /p distrC.
have hp : c / 2 < p.
  move: hDist'; rewrite ler_distlC; case/andP=> h1 _.
  have hNX0 : 0 <= NX h := real_seminorm_nonnegative hNX.1 h.
  nra.
have hpPos : 0 < p by lra.
have hpc : 0 < p * c by rewrite mulr_gt0.
change (`|p^-1 - c^-1| < e).
have -> : p^-1 - c^-1 = (c - p) / (p * c).
  by field; apply/andP; split; rewrite gt_eqF.
rewrite normrM normfV (gtr0_norm hpc) ltr_pdivrMr //.
have hEc : e * c ^+ 2 / 2 < e * (p * c).
  have hpc2 : 0 < p - c / 2 by rewrite subr_gt0.
  have := mulr_gt0 (mulr_gt0 he hc) hpc2; rewrite expr2; nra.
have hNX0 : 0 <= NX h := real_seminorm_nonnegative hNX.1 h.
nra.
Qed.

(** Source for [admissible_power_continuous]: u^-p is continuous on the
    domain {u > 0}, Federer 4.2.2, p. 397. *)
Lemma admissible_power_continuous p :
  continuous (fun x : WT => (admissible_weight_power u p (set_val x) : R^o)).
Proof.
have hSigma := @norm_class_zero_scalar_restriction_continuous R X NX hNX W
  sigma admissible_inverse_class_zero.
elim: p=> [|p ih] x.
- have hExp : (fun y : WT => (admissible_weight_power u 0 (set_val y) : R^o))
    = (fun _ : WT => (1 : R^o)).
    by apply: funext=> y; rewrite /admissible_weight_power expr0.
  rewrite hExp; exact: cst_continuous.
- have hExp : (fun y : WT => (admissible_weight_power u p.+1 (set_val y) : R^o))
    = (fun y : WT =>
        sigma (set_val y) * admissible_weight_power u p (set_val y)).
    by apply: funext=> y; rewrite /admissible_weight_power exprS.
  rewrite hExp.
  exact: (@cvgM R WT (nbhs x) (@nbhs_filter WT x) _ _ _ _ (hSigma x) (ih x)).
Qed.

(** Source for [admissible_neighbourhood_weight_integral]: for a
    nonnegative weight F continuous on {u > 0} and a current P with
    spt P in {u > 0}, the integral of F against the variation of the
    restriction of P to {u > 0} equals the upper integral of F against
    ||P||; 2.4.18 through the support neighbourhood of 4.1.13, used in
    Federer 4.2.2, p. 397. *)
Lemma admissible_neighbourhood_weight_integral p (P : C p)
    (hPr : @is_integration_representable_current R h2 n p Full hFull P)
    (hS : @current_support R h2 n Full hFull p P `<=` W)
    (hSrep : @is_integration_representable_current R h2 n p W hW
      (@current_open_restriction R h2 n p W Full hW hFull hWFull P))
    (F : X -> R) :
  continuous (fun x : WT => (F (set_val x) : R^o)) -> (forall x, 0 <= F x) ->
  let nu := @NormalisedCurrent.measure R h2 n p W hW
    (@current_open_restriction R h2 n p W Full hW hFull hWFull P) hSrep in
  measure_lower_integral nu (real_total_integrand (fun x : WT => F (set_val x)))
    = measure_upper_integral
        (@NormalisedCurrent.measure R h2 n p Full hFull P hPr)
      (real_total_integrand (fun z : UT => F (set_val z))) /\
  measure_upper_integral nu (real_total_integrand (fun x : WT => F (set_val x)))
    = measure_upper_integral
        (@NormalisedCurrent.measure R h2 n p Full hFull P hPr)
      (real_total_integrand (fun z : UT => F (set_val z))).
Proof.
move=> hF hFpos nu.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n p W hW
    (@current_open_restriction R h2 n p W Full hW hFull hWFull P) hSrep).
have hm : is_measure nu := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
have hbr := radon_borel_regular hm hr.
pose h := real_total_integrand (fun x : WT => F (set_val x)).
have hMeas : is_measure_measurable_function nu h.
  exact: (@continuous_real_integrand_measurable R WT nu
    (fun x : WT => F (set_val x)) hm hbr hF).
have hPos : measure_almost_everywhere nu (partial_extended_nonnegative_locus h).
  apply: (@measure_almost_everywhere_mono R WT nu hm setT _ _
    (measure_almost_everywhere_true hm))=> x _.
  exists (F (set_val x))%:E; split; first exact/real_total_integrand_graph.
  by rewrite lee_fin.
have [hInt _] := nonnegative_measurable_function_integral hm hMeas hPos.
have hTransfer := (@current_neighbourhood_variation_total_integral_iff
  R h2 n p W Full hW hFull hWFull P hPr hS hSrep (fun z : UT => F (set_val z))
  (measure_lower_integral nu h)).1 hInt.
have hUpper := measure_upper_integral_unique hTransfer.2.1
  (measure_upper_integral_specification _ _).
have hUpperNu := measure_upper_integral_unique hInt.2.1
  (measure_upper_integral_specification _ _).
by split; [exact: hUpper|rewrite -hUpperNu].
Qed.

Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.

(** Source for [admissible_function_local]: the local Lipschitz clause
    of Federer 4.2.2, p. 397. *)
Lemma admissible_function_local :
  @is_locally_metric_lipschitz R XT YT W f.
Proof. by case: hf. Qed.

(** Source for [admissible_function_bounded]: the boundedness clause of
    Federer 4.2.2, p. 397. *)
Lemma admissible_function_bounded (c : R) :
  exists d : R, forall x, W x -> NX x <= c -> NY (f x) <= d.
Proof. by case: hf=> _ hb _; exact: hb. Qed.

(** Source for [admissible_function_majorant]: the clause
    ||Df(x)|| <= 1/u(x) for L^n almost all x, Federer 4.2.2, p. 397. *)
Lemma admissible_function_majorant :
  @is_current_ae_differential_majorant R n k W f sigma.
Proof. by case: hf. Qed.

Local Notation hImage := (fun (x : X) (_ : W x) => (I : FullY (f x))).
Local Notation hLocal := admissible_function_local.

(** Source for [admissible_image_mass_bound]: for flat P of finite mass
    with spt P in {u > 0}, M(f#P) <= ||P||(u^-p), by the majorant
    estimate of 4.1.14, p. 371, with ||Df|| <= 1/u; Federer 4.2.2,
    p. 397. *)
Lemma admissible_image_mass_bound p (P : C p)
    (hPr : @is_integration_representable_current R h2 n p Full hFull P)
    (hMass : (M p P < +oo)%E)
    (hS : @current_support R h2 n Full hFull p P `<=` W)
    (hSflat : @is_flat_current R h2 n p W hW
      (@current_open_restriction R h2 n p W Full hW hFull hWFull P)) :
  (MY p (@CurrentFlatLipschitzPushforward.value R h2 n k p W FullY hW hFullY
    f hImage hLocal
    (@current_open_restriction R h2 n p W Full hW hFull hWFull P) hSflat)
    <= admissible_weight_integral u hPr p)%E.
Proof.
pose S := @current_open_restriction R h2 n p W Full hW hFull hWFull P.
have hSfin : (@CurrentMass.value R h2 n p W hW S < +oo)%E.
  exact: le_lt_trans (@current_open_restriction_mass_bound R h2 n p W Full
    hW hFull hWFull P) hMass.
have [_ [hQ hB]] := @current_flat_lipschitz_majorant_variation R h2 n k p
  W FullY hW hFullY f hImage hLocal S hSflat hSfin sigma
  admissible_inverse_class_zero admissible_function_majorant.
have hSrep := @current_neighbourhood_restriction_representable R h2 n p W Full
  hW hFull hWFull P hPr hS.
have hBound := hB hSrep hQ setT.
rewrite -(@current_represented_mass_total R h2 k p FullY hFullY _ hQ) in hBound.
apply: le_trans hBound _.
rewrite /measure_pushforward preimage_setT (measure_with_density_laws _ _ setT).
rewrite /measure_subset_upper_integral.
set h := real_total_integrand _.
have hExtension : partial_function_zero_extension (0 : extended_real_line R)
    setT h = h.
  apply: partial_function_graph_extensionality=> x z.
  exact: partial_zero_extension_whole_graph.
rewrite hExtension.
have hPowerPos x : 0 <= admissible_weight_power u p x.
  by rewrite /admissible_weight_power exprn_ge0 // invr_ge0 hu.1.
have [_ hUpper] := @admissible_neighbourhood_weight_integral p P hPr hS hSrep
  (admissible_weight_power u p) (@admissible_power_continuous p)
  hPowerPos.
by rewrite /h /admissible_weight_integral -hUpper.
Qed.
End AdmissibleDeformationImageMass.
