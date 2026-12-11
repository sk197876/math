(** Federer (1969), 4.2.26, p. 430. The variation of a
    rectifiable current with M^nu(T) = M(T) agrees with its
    ordinary variation as a Radon measure on the open domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates SmoothCompactSet SmoothCompactNeighbourhoods CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentVariationSubadditive
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP RectifiableCurrentApproximationUP
  RectifiableCurrentBasic IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions IntegralCurrentMonotone
  MeasureUP MeasureBasic MeasurePushforward RadonMeasureUP
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuWeakVariation
  FlatChainsModNuVariationMeasure FlatChainsModNuVariationClosed
  FlatChainsModNuSplit NuRepresentativeVariationApprox.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuRepresentativeVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation varnu := (@nu_variation R h2 n U hU nu m).
Local Notation repr := (@is_integration_representable_current R h2 n m U hU).
Local Notation mu S hS := (@NormalisedCurrent.measure R h2 n m U hU S hS).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation rectK K :=
  (@is_rectifiable_current_supported_in R h2 n m U hU K).

(** Source for [nu_representative_variation_mass_error]:
    supporting estimate for Federer 4.2.26, p. 430. By the
    variation triangle inequality, a mass error in the current
    bounds the excess in its ordinary variation on every set. *)
Lemma nu_representative_variation_mass_error (P T : C)
    (hP : repr P) (hT : repr T) (A : set UT) :
  (M (P - T)%R < +oo)%E ->
  (mu P hP A <= mu T hT A + M (P - T)%R)%E.
Proof.
move=> hFinite.
pose D := (P - T)%R.
have hD : repr D := @current_finite_mass_representation R h2 n m U hU D hFinite.
have hSum : (T + D)%R = P by rewrite /D addrC subrK.
have hS : repr (T + D)%R by rewrite hSum.
have eMeasure : mu (T + D)%R hS = mu P hP.
  move: hS; rewrite hSum => hS.
  by rewrite (Prop_irrelevance hS hP).
have hBound := @current_variation_subadditive R h2 n m U hU
  T D hT hD hS A.
rewrite eMeasure in hBound.
apply: le_trans hBound (leeD (lexx _) _).
rewrite (@current_represented_mass_total R h2 n m U hU D hD).
have hMD := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU D hD)).
exact: (measure_mono hMD (subsetT A)).
Qed.

(** Source for [federer_4_2_26_representative_variation_eq]:
    the consequence ||T||^nu = ||T|| of the mass equality for
    rectifiable representatives in Federer 4.2.26, p. 430.
    Use the compact-index mass approximants in the unique
    Daniell limit of p. 427 and its open-set lower bound.
    Outer regularity gives domination on every set. Equality
    of the finite totals then gives equality on open sets by
    splitting at each open set, and hence on all subsets. *)
Theorem federer_4_2_26_representative_variation_eq (T : C) (hT : repr T) :
  rect T -> Mnu T = M T -> varnu T = mu T hT.
Proof.
move=> [K0 hK0] eMass.
have hFinite := rectifiable_current_finite_mass hK0.
have hNuFinite : (Mnu T < +oo)%E by rewrite eMass.
have hIF : @is_integral_flat_current R h2 n U hU m T.
  exists K0; exact: rectifiable_current_is_integral_flat_supported.
have [K hK] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K0.
have hInside x : spt T x -> norm_domain_interior NX
    (smooth_compact_carrier K) x.
  move=> hx; apply: hK.
  exact: (@rectifiable_current_support R h2 n m U hU K0 T hK0 x hx).
have hSub : smooth_compact_carrier K0 `<=` smooth_compact_carrier K.
  move=> x hx.
  exact: (@norm_domain_interior_member R X NX hNX _ x (hK x hx)).
have hTR : rectK K T :=
  @rectifiable_current_compact_monotone R h2 n U hU K0 K hSub m T hK0.
have [Ps [hApprox hErr]] :=
  nu_representative_variation_approximating_sequence hTR eMass.
have hP i : repr (Ps i) := (integral_current_normal_supported
  (hApprox.1 i)).1.1.1.
have eVariation := @nu_variationE R h2 n U hU nu K m T Ps
  hP hIF hNuFinite hInside hApprox.
have [hMV [hRV [_ hTV]]] :=
  @federer_4_2_26_variation_measure_total R h2 n U hU nu K m T Ps
    hP hIF hInside hApprox hNuFinite.
rewrite -eVariation in hMV hRV hTV.
have hLaws := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hMM := distribution_representation_measure hLaws.
have hRM := distribution_representation_radon hLaws.
have hTM := @current_represented_mass_total R h2 n m U hU T hT.
have hPB i A : (mu (Ps i) (hP i) A <=
    mu T hT A + (((2^-1 : R) ^+ i)%:E))%E.
  have hPF := le_lt_trans (hErr i) (ltry _).
  exact: (le_trans (nu_representative_variation_mass_error (hP i) hT A hPF)
    (leeD (lexx _) (hErr i))).
have hOpenUpper (W : set UT) : open W -> (varnu T W <= mu T hT W)%E.
  move=> hW; apply/lee_addgt0Pr => e he.
  have he2 : 0 < e / 2 by rewrite divr_gt0 //; lra.
  have [N1 hN1] := @nu_variation_open_eventual R h2 n U hU nu K m T Ps
    hP W (e / 2) hIF hInside hApprox hNuFinite hW he2.
  have [N2 hN2] := nu_mass_geometric_small he2.
  pose i := maxn N1 N2.
  have hi := hN1 i (leq_maxl N1 N2).
  have hq := hN2 i (leq_maxr N1 N2).
  rewrite eVariation.
  apply: le_trans hi _.
  apply: le_trans (leeD (hPB i W) (lexx _)) _.
  rewrite -addeA -EFinD; apply: leeD (lexx _) _.
  by rewrite lee_fin; lra.
have hUpper (A : set UT) : (varnu T A <= mu T hT A)%E.
  apply: (@radon_outer_greatest R UT (mu T hT) hRM A (varnu T A))
    => W hW hAW.
  exact: le_trans (measure_mono hMV hAW) (hOpenUpper W hW).
have hOpen (W : set UT) : open W -> varnu T W = mu T hT W.
  move=> hW; apply/eqP; rewrite eq_le hUpper /=.
  have hC : varnu T (~` W) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hMV _)).
    apply: le_lt_trans (measure_mono hMV (subsetT (~` W))) _.
    by rewrite hTV.
  have hSplitV := radon_open_measurable hRV hW setT.
  have hSplitM := radon_open_measurable hRM hW setT.
  rewrite setTI setTD in hSplitV hSplitM.
  rewrite -(leeD2rE (mu T hT W) (varnu T W) hC).
  rewrite -hSplitV hTV eMass hTM hSplitM.
  exact: leeD (lexx _) (hUpper (~` W)).
apply: funext => A; apply/eqP; rewrite eq_le hUpper /=.
apply: (@radon_outer_greatest R UT (varnu T) hRV A (mu T hT A))
  => W hW hAW.
rewrite (hOpen W hW).
exact: (@measure_mono R UT (mu T hT) hMM A W hAW).
Qed.

(** Source for [federer_4_2_26_representative_ambient_variation_eq]:
    the ambient form of ||T||^nu = ||T|| in Federer 4.2.26, p. 430.
    The variation on subsets of U is carried to the Euclidean
    ambient space by the inclusion of U, as in 4.1.28(5). *)
Corollary federer_4_2_26_representative_ambient_variation_eq
    (T : C) (hT : repr T) :
  rect T -> Mnu T = M T ->
  measure_pushforward (@set_val XT U) (varnu T) =
  @CurrentOpenAmbientVariation.value R h2 n m U hU T hT.
Proof.
move=> hTR hMass.
by rewrite (@federer_4_2_26_representative_variation_eq T hT hTR hMass)
  current_open_ambient_variation_actual.
Qed.
End NuRepresentativeVariation.
