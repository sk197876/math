(** Federer (1969), 4.2.13, p. 410. The lower-degree cubical
    inverse-power integral controls the clipped degree weight in the
    conjugated chart and on the exterior of the projection-null set. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  LipschitzUP CubicalRetraction CubicalRetractionIntegralWeight
  AdmissibleDeformationUP IntegralGeometricDeformationMap
  IntegralGeometricDeformationChoice MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP
  MeasurePushforward CubicalRetractionSymmetry DeformationTheoremWeight
  MeasureDensity MeasureRestriction MeasureSubsetIntegral
  RestrictedUpperIntegral
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  MeasureIntegralBounds MeasureUpperIntegralMonotone MeasureUpperIntegralScale
  SummableRealFunctionUP NuDeformationTranslationIntegral
  NuDeformationIntegralGeometricWeightedClosed
  NuDeformationIntegralGeometricTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricWeightComparison.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation U l x := (@cubical_retraction_weight R n l (a + Phi x)).
Local Notation V m := (integral_geometric_weight g eps a m).
Local Notation w r m p :=
  (@nu_deformation_integral_geometric_clipped_weight R n (V m) r p).
Local Notation W := (@nu_deformation_weighted_integral R n).

(** Source for [nu_deformation_integral_geometric_clipped_weight_bound]:
    the 4.2.13 estimate v^-l <= n^l u_l^-l in Federer, p. 410, also
    controls the clipped weight needed for the cutoff mass comparison
    in the modular extension of 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_clipped_weight_bound m l
    (rho : set ET -> \bar R) (r : R) :
  (0 < n)%N -> (l <= m)%N -> 0 < r ->
  is_measure rho -> is_radon_measure rho ->
  (measure_upper_integral rho (real_total_integrand (w r m l)) <=
    (n%:R ^+ l)%:E * W (measure_pushforward Phi rho) l a)%E.
Proof.
move=> hn hlm hr hm hR.
pose c : R := n%:R ^+ l.
have hc : 0 < c by rewrite /c exprn_gt0 // ltr0n.
pose total := partial_function_total (fun x : ET =>
  @cubical_weight_power R n l (a + Phi x)).
have hI := @nu_deformation_integral_geometric_chart_integral R n g gi
  hg hgi hgK hgiK eps heps rho l a hm hR.
have eI := measure_upper_integral_unique
  (measure_upper_integral_specification rho total) hI.2.1.
rewrite -eI -(measure_upper_integral_positive_scale hm _ hc).
apply: (measure_upper_integral_monotone hm).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=> x _.
pose w0 := @cubical_weight_power R n l (a + Phi x).
exists (w r m l x)%:E, (c%:E * w0)%E.
split; first exact/real_total_integrand_graph.
split; first by exists w0.
have /andP [hu0 _] := federer_4_2_6_weight_bounds l (a + Phi x).
case: (ltP 0 (U l x))=> [hu|hU0].
- have hV : 0 < V m x.
    rewrite /integral_geometric_weight; apply: divr_gt0.
    - exact: lt_le_trans hu (cubical_retraction_weight_le _ hlm).
    by rewrite ltr0n.
  have hMax : V m x <= Order.max r (V m x) by rewrite le_max lexx orbT.
  have hw : w r m l x <= admissible_weight_power (V m) l x.
    rewrite /nu_deformation_integral_geometric_clipped_weight
      /admissible_weight_power.
    apply: lerXn2r.
    + by rewrite nnegrE invr_ge0; exact: (ltW (lt_le_trans hV hMax)).
    + by rewrite nnegrE invr_ge0; exact: ltW hV.
    by rewrite lef_pV2 ?posrE //; exact: lt_le_trans hV hMax.
  have hw' := @integral_geometric_weight_power_le R n g eps l m a l x hlm hu.
  have e : w0 = (admissible_weight_power (fun y => U l y) l x)%:E.
    rewrite /w0 /cubical_weight_power /admissible_weight_power.
    by rewrite gt_eqF // exprVn.
  rewrite e -EFinM lee_fin.
  exact: le_trans hw hw'.
have e0 : U l x = 0 by apply/eqP; rewrite eq_le hU0 hu0.
rewrite /w0 /cubical_weight_power e0 eqxx gt0_muley; last first.
  by rewrite lte_fin.
exact: leey.
Qed.
(** Source for [nu_deformation_integral_geometric_clipped_exterior_bound]:
    use the preceding normalized bound on the actual exterior
    variation measure selected in Federer 4.2.13, p. 410. *)
Lemma nu_deformation_integral_geometric_clipped_exterior_bound m l
    (rho : set ET -> \bar R) (K : set ET) (r : R) :
  (0 < n)%N -> (l <= m)%N -> 0 < r ->
  is_measure rho -> is_radon_measure rho -> (rho setT < +oo)%E -> closed K ->
  (measure_with_density rho (real_total_integrand (w r m l)) (~` K) <=
    (n%:R ^+ l)%:E * W (measure_pushforward Phi (measure_restrict rho (~` K)))
      l a)%E.
Proof.
move=> hn hlm hr hm hR hFin hK.
have [hmO [hRO _]] := @nu_deformation_integral_geometric_exterior_radon R n
  rho K (conj hm (conj hR hFin)) hK.
have hmK : measure_measurable rho (~` K) :=
  radon_open_measurable hR (closed_openC hK).
rewrite measure_with_density_laws /measure_subset_upper_integral.
rewrite -(restricted_upper_integral_zero_extension hm _ hmK).
exact: nu_deformation_integral_geometric_clipped_weight_bound
  hn hlm hr hmO hRO.
Qed.
End NuGeometricWeightComparison.
