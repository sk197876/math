(** Federer (1969), 4.2.26, p. 431. Compare ordinary variations
    of the currents in S = T + nu Q on the actual ambient sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentFiniteMassRepresentation
  CurrentFiniteMassHomogeneity CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  CurrentVariationSubadditive FlatBoxRigidityScaledVariation
  FlatChainsModNuVariationNegate
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasurePushforward BorelRegularMeasureUP
  RadonBorelRegularity TopologicalBorel BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuHausdorffOrdinaryVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation rep :=
  (@is_integration_representable_current R h2 n m U hU).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation mu T hT :=
  (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation inc := (@set_val XT U).

(** Source for [nu_hausdorff_ambient_variation_positive_scale]:
    the positive scaling of the actual variation used in Federer
    4.2.26, p. 431, from the finite Borel hull and the
    measurable-set scaling law of 4.1.7, pp. 356–358. *)
Local Lemma nu_hausdorff_ambient_variation_positive_scale
    (Q : CT) (hQ : rep Q) (c : R) (hc : 0 < c)
    (hCQ : rep (c *: Q)) (A : set XT) :
  (M Q < +oo)%E -> gamma (c *: Q) hCQ A = (c%:E * gamma Q hQ A)%E.
Proof.
move=> hFinite.
rewrite !current_open_ambient_variation_actual.
pose E := inc @^-1` A.
change (mu (c *: Q) hCQ E = (c%:E * mu Q hQ E)%E).
pose a := mu Q hQ.
pose b := mu (c *: Q) hCQ.
have ha := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU Q hQ).
have hb := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU (c *: Q) hCQ).
have haM : is_measure a := distribution_representation_measure ha.
have hbM : is_measure b := distribution_representation_measure hb.
have haR : is_borel_regular_measure a :=
  radon_borel_regular haM (distribution_representation_radon ha).
have hbR : is_borel_regular_measure b :=
  radon_borel_regular hbM (distribution_representation_radon hb).
have [F [hEF [hF haF]]] := borel_regular_cover haR E.
have [G [hEG [hG hbG]]] := borel_regular_cover hbR E.
pose H := F `&` G.
have hH : borel_set H :=
  borel_family_binary_intersection (borel_sets_family UT) hF hG.
have hEH : E `<=` H by move=> x hx; split; [exact: hEF|exact: hEG].
have haE : a E = a H.
  apply/eqP; rewrite eq_le (measure_mono haM hEH) /=.
  rewrite haF; exact: (@measure_mono R UT a haM H F (fun y hy => hy.1)).
have hbE : b E = b H.
  apply/eqP; rewrite eq_le (measure_mono hbM hEH) /=.
  rewrite hbG; exact: (@measure_mono R UT b hbM H G (fun y hy => hy.2)).
have hFinH : (a H < +oo)%E.
  apply: le_lt_trans (measure_mono haM (subsetT H)) _.
  rewrite /a -(current_represented_mass_total hQ); exact hFinite.
have hNum : a H \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative haM H)).
have hVal : a H = (fine (a H))%:E by rewrite fineK.
have hMeas := borel_regular_borel_measurable haM haR hH.
have hScale := @flat_box_scaled_variation R h2 n m U hU Q hQ c
  (lt0r_neq0 hc) hCQ H (fine (a H)) hMeas hVal.
change (b H = (`|c| * fine (a H))%:E) in hScale.
rewrite /a /b in haE hbE hVal hScale.
by rewrite haE hbE hScale (ger0_norm (ltW hc)) EFinM -hVal.
Qed.

(** Source for [nu_hausdorff_ambient_variation_add]:
    variation subadditivity on the original ambient sets in
    Federer 4.1.5, p. 349, used in 4.2.26, p. 431. *)
Local Lemma nu_hausdorff_ambient_variation_add
    (T Q S : CT) (hT : rep T) (hQ : rep Q) (hS : rep S) (A : set XT) :
  S = T + Q -> (gamma S hS A <= gamma T hT A + gamma Q hQ A)%E.
Proof.
move=> e; subst S.
rewrite !current_open_ambient_variation_actual.
exact: (@current_variation_subadditive R h2 n m U hU T Q hT hQ hS
  (inc @^-1` A)).
Qed.

(** Source for [nu_hausdorff_decomposition_variation]:
    if the representative has no variation on A, the variations
    of S and nu Q agree there, as used in Federer 4.2.26, p. 431. *)
Lemma nu_hausdorff_decomposition_variation (S T Q : CT)
    (hS : rep S) (hT : rep T) (hQ : rep Q) (c : R) :
  (M T < +oo)%E -> (M Q < +oo)%E -> 0 < c ->
  S = T + c *: Q ->
  forall A : set XT,
    gamma T hT A = 0%E -> gamma S hS A = (c%:E * gamma Q hQ A)%E.
Proof.
move=> hMT hMQ hc hSum A hA.
have hMNegT : (M (-T) < +oo)%E.
  by rewrite (current_finite_mass_negate hMT).
have eQ := @current_finite_mass_homogeneous R h2 n m U hU Q c hMQ.
have hMQc : (M (c *: Q) < +oo)%E.
  have hFin : M Q \is a fin_num.
    by rewrite ge0_fin_numE ?current_mass_nonnegative.
  by rewrite eQ -{1}(fineK hFin) -EFinM ltry.
have hNegT := current_finite_mass_representation hMNegT.
have hCQ := current_finite_mass_representation hMQc.
have hScale := @nu_hausdorff_ambient_variation_positive_scale
  Q hQ c hc hCQ A hMQ.
have hNeg : gamma (-T) hNegT A = gamma T hT A.
  rewrite !current_open_ambient_variation_actual.
  by rewrite (@nu_current_variation_negate R h2 n U hU m T hT hNegT).
have eBack : c *: Q = S + (-T) by rewrite hSum addrAC addrN add0r.
have h1 := @nu_hausdorff_ambient_variation_add T (c *: Q) S
  hT hCQ hS A hSum.
have h2' := @nu_hausdorff_ambient_variation_add S (-T) (c *: Q)
  hS hNegT hCQ A eBack.
rewrite hA add0e hScale in h1.
rewrite hScale hNeg hA adde0 in h2'.
by apply/eqP; rewrite eq_le h1 h2'.
Qed.
End NuHausdorffOrdinaryVariation.
